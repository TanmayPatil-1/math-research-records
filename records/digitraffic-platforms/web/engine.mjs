// SPDX-License-Identifier: MIT
// Exact ID membership only. See railcheck.py for the service-date join.
import {unzipSync} from 'fflate';
import Papa from 'papaparse';
import {PbfReader} from 'pbf';
const MiB = 1024 * 1024;
const utf8 = new TextDecoder('utf-8', {fatal:true, ignoreBOM:true});
function check(ok, explanation = 'Unreadable GTFS Realtime message. Use a full TripUpdates protobuf.') {
  if (!ok) throw new Error(explanation);
}

export function readStops(input) {
  check(input.length <= 128 * MiB, 'Use a ZIP under 128 MiB or select stops.txt directly.');
  if (input[0] === 80 && input[1] === 75) {
    let count = 0;
    const files = unzipSync(input, {filter(f) {
      if (f.name !== 'stops.txt') return false;
      check(++count === 1, 'The archive contains more than one stops.txt.');
      check(f.originalSize <= 32 * MiB, 'Use a stops.txt under 32 MiB.');
      return true;
    }});
    check(count === 1, 'The ZIP needs a stops.txt file at the root.');
    input = files['stops.txt'];
  }
  check(input.length <= 32 * MiB, 'Use a stops.txt under 32 MiB.');
  const ids = new Set();
  let columns, index;
  Papa.parse(utf8.decode(input).replace(/^\uFEFF/, ''), {
    delimiter:',', skipEmptyLines:false,
    step({errors, data}) {
      check(!errors.length, 'CSV error in stops.txt. Check the quotation marks.');
      if (data.length === 1 && data[0] === '') return;
      if (!columns) {
        columns = data.length;
        index = data.indexOf('stop_id');
        check(index >= 0 && new Set(data).size === columns, 'Expected a stop_id column and unique headers in stops.txt.');
        return;
      }
      check(data.length === columns, 'Uneven column count in stops.txt.');
      const key = data[index];
      check(key && !ids.has(key), 'A stop_id is empty or duplicated in stops.txt.');
      ids.add(key);
      check(ids.size <= 500000, 'Use a smaller file with at most 500,000 stops.');
    }
  });
  check(ids.size, 'No stop IDs found in stops.txt.');
  return ids;
}

// Read each bounded submessage separately. Unknown extensions are skipped.
// Field numbers follow gtfs-realtime.proto. Null = absent, "" = present empty.
function fields(bytes, schema) {
  const reader = new PbfReader(bytes);
  const result = {};
  while (reader.pos < reader.length) {
    const key = reader.readVarint();
    check(key >= 8 && key <= 0xffffffff);
    const type = key & 7, entry = schema[key >>> 3];
    if (!entry) {
      reader.skip(type);
    } else {
      const [name, decode, many] = entry;
      check(type === (decode === Number ? 0 : 2));
      let value;
      if (decode === Number) {
        value = reader.readVarint();
        check(Number.isSafeInteger(value) && value >= 0);
      } else {
        const payload = reader.readBytes();
        check(reader.pos <= reader.length);
        value = decode === String ? utf8.decode(payload) : decode(payload);
      }
      if (many) (result[name] ??= []).push(value);
      else {
        check(!Object.hasOwn(result, name), 'Repeated singular protobuf field. Use a standard full bulletin.');
        result[name] = value;
      }
    }
    check(reader.pos <= reader.length);
  }
  return result;
}

export function parseBulletin(data, limit = 200000) {
  let count = 0, entities = 0;
  const properties = x => fields(x, {1:['assigned', String]});
  const update = x => {
    check(++count <= limit, 'Limit reached. Use fewer than 200,000 updates across all files.');
    return fields(x, {1:['sequence',Number], 4:['direct',String], 5:['stopStatus',Number], 6:['properties',properties]});
  };
  const trip = x => fields(x, {1:['trip',String], 3:['date',String], 4:['tripStatus',Number], 5:['route',String]});
  const tu = x => fields(x, {1:['descriptor',trip], 2:['updates',update,true]});
  const entity = x => {
    check(++entities <= 200000, 'Too many feed entities. Use a smaller bulletin.');
    return fields(x, {1:['id',String], 2:['deleted',Number], 3:['tu',tu]});
  };
  const header = x => fields(x, {1:['version',String], 2:['incrementality',Number], 3:['timestamp',Number]});
  const feed = fields(data, {1:['header',header], 2:['entities',entity,true]});
  check(feed.header?.version, 'No feed version. Select a GTFS Realtime protobuf file.');
  check(!feed.header.incrementality, 'A differential feed needs prior state. Select a full bulletin.');
  const seen = new Set(), rows = [];
  for (const e of feed.entities ?? []) {
    check(e.id && !e.deleted && !seen.has(e.id), 'Empty, deleted or repeated entity in a full bulletin.');
    seen.add(e.id);
    if (!e.tu) continue;
    const t = e.tu.descriptor;
    check(t, 'Trip descriptor missing from a TripUpdate.');
    for (const u of e.tu.updates ?? []) {
      rows.push({entity:e.id, trip:t.trip ?? null, date:t.date ?? null, route:t.route ?? null,
        tripStatus:t.tripStatus ?? 0, sequence:u.sequence ?? null, stopStatus:u.stopStatus ?? 0,
        direct:u.direct ?? null, assigned:u.properties?.assigned ?? null});
    }
  }
  check(rows.length, 'No TripUpdate stop rows. Select a TripUpdates file.');
  return {timestamp:feed.header.timestamp ?? null, entities, rows};
}

export function analyze(schedule, bulletins) {
  check(bulletins.length >= 1 && bulletins.length <= 8, 'Select one to eight TripUpdates files.');
  check(bulletins.reduce((n,f)=>n+f.data.length,0) <= 64 * MiB, 'Use at most 64 MiB of bulletin data.');
  const stops = readStops(schedule.data), missing = new Set();
  const rows = [], sources = [];
  let blanks = 0, assignments = 0, unresolved = 0, conflicts = 0;
  for (const [index, file] of bulletins.entries()) {
    const b = parseBulletin(file.data, 200000 - rows.length);
    sources.push({file:file.name, timestamp:b.timestamp, entities:b.entities, updates:b.rows.length});
    for (const row of b.rows) {
      const refs = [row.direct, row.assigned];
      const absent = [...new Set(refs.filter(id => id && !stops.has(id)))];
      for (const id of absent) missing.add(id);
      const blank = refs.includes('');
      const conflict = Boolean(row.direct && row.assigned && row.direct !== row.assigned);
      if (absent.length) unresolved++;
      if (blank) blanks++;
      if (conflict) conflicts++;
      if (row.assigned) assignments++;
      rows.push({source:index, ...row, missing:absent, blank, conflict});
    }
  }
  return {scope:'ID membership in stops.txt only', schedule:schedule.name, stops:stops.size,
    sources, updates:rows.length, unresolved, missing_ids:[...missing].sort(), blanks, assignments, conflicts, rows};
}
