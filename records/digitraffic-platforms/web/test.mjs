import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {zipSync} from 'fflate';
import {PbfWriter} from 'pbf';
import {analyze, readStops, parseBulletin} from './engine.mjs';

const input = name => ({name, data:readFileSync(new URL('../evidence/'+name,import.meta.url))});
const json = name => JSON.parse(input(name).data);
const files = Object.keys(json('sources.json').updates).sort().map(input);
const stopCsv = Buffer.from('\uFEFFstop_name,stop_id\r\n"Quay, lower",009\r\nStop,Abc\r\n');
const synthetic = {name:'stops.txt',data:stopCsv};
function bulletin(rows, {incrementality=0,duplicate=false,deleted=false}={}) {
  const w = new PbfWriter();
  w.writeMessage(1,(_,w)=>{w.writeStringField(1,'2.0'); w.writeVarintField(2,incrementality);});
  for(let i=0; i<(duplicate?2:1); i++) w.writeMessage(2,(_,w)=>{
    w.writeStringField(1,'train');
    if(deleted) w.writeVarintField(2,1);
    w.writeMessage(3,(_,w)=>{
      w.writeMessage(1,(_,w)=>w.writeStringField(1,'X'));
      for(const row of rows) w.writeMessage(2,(_,w)=>{
        if(row.sequence!==undefined) w.writeVarintField(1,row.sequence);
        if(row.direct!==undefined) w.writeStringField(4,row.direct);
        if(row.assigned!==undefined) w.writeMessage(6,(_,w)=>w.writeStringField(1,row.assigned));
        if(row.stopStatus!==undefined) w.writeVarintField(5,row.stopStatus);
      });
    });
  });
  return {name:'trip.pb',data:w.finish()};
}

test('Three frozen Protobuf messages reproduce every flagged SQLite row',()=>{
  const r=analyze(input('schedule.zip'),files);
  assert.deepEqual([r.stops,r.updates,r.unresolved,r.blanks,r.assignments,r.conflicts],[758,1225,23,7,116,0]);
  assert.deepEqual(r.sources.map(b=>[b.entities,b.updates]),[[40,393],[42,398],[48,434]]);
  assert.deepEqual(r.missing_ids,['KEA_3','KEA_4','KIL_3','KIL_4','KVH_3','KVH_4']);
  const actual = r.rows.filter(x=>x.blank || x.missing.length).map(x=>JSON.stringify(
    [r.sources[x.source].file,x.entity,x.trip,x.date,x.route,x.sequence,x.direct,x.assigned,x.blank?'blank-field':'missing-id']));
  const expected = json('observations.json').map(x=>JSON.stringify([x.bulletin,x.eid,x.trip,x.day,x.route,x.seq,x.sid,x.aid,x.result]));
  assert.deepEqual(actual.sort(),expected.sort());
});
test('Exact stop IDs preserve leading zeros, commas, BOM and case',()=>{
  assert.deepEqual([...readStops(stopCsv)],['009','Abc']);
  const archive=zipSync({'stops.txt':stopCsv,'ignored.txt':Buffer.from('ignore')});
  assert.deepEqual([...readStops(archive)],['009','Abc']);
  const r=analyze(synthetic,[bulletin([{direct:'009'},{direct:'9'},{assigned:'abc'}])]);
  assert.deepEqual(r.missing_ids,['9','abc']);
});
test('Empty versus omitted IDs, zero sequence and skipped stops',()=>{
  const r=analyze(synthetic,[bulletin([{sequence:0},{direct:''},{assigned:''},{direct:'Abc',stopStatus:1}])]);
  assert.deepEqual([r.unresolved,r.blanks,r.assignments],[0,2,0]);
  assert.equal(r.rows[0].sequence,0);
  assert.equal(r.rows[0].direct,null);
  assert.equal(r.rows[1].direct,'');
  assert.equal(r.rows[2].assigned,'');
  assert.equal(r.rows[3].stopStatus,1);
});
test('Conflicts, duplicate references, repeated updates and lookup flags can overlap',()=>{
  const p=bulletin([{direct:'X',assigned:'X'},{direct:'Y',assigned:'X'},{direct:'',assigned:'Y'},{assigned:'009'}]);
  const r=analyze(synthetic,[p,p]);
  assert.deepEqual([r.unresolved,r.assignments,r.blanks,r.conflicts],[6,8,2,2]);
  assert.deepEqual(r.missing_ids,['X','Y']);
  assert.deepEqual(r.rows[0].missing,['X']);
  assert.deepEqual(r.rows[1].missing,['Y','X']);
});
test('Invalid schedules are rejected',()=>{
  for(const text of ['stop_id\n','name\nA\n','stop_id,stop_id\nb,b','stop_id\na\na','stop_id,name\n1','stop_id,name\n,def','stop_id,name\n"A,B']){
    assert.throws(()=>readStops(Buffer.from(text)));
  }
  assert.throws(()=>readStops(zipSync({'nested/stops.txt':stopCsv})));
});
test('Unsupported and incomplete bulletins are rejected',()=>{
  for(const opt of [{incrementality:1},{deleted:true},{duplicate:true}])
    assert.throws(()=>parseBulletin(bulletin([{direct:'Abc'}],opt).data));
  for(const data of [new Uint8Array(),new Uint8Array([0]),files[0].data.subarray(0,-1),bulletin([]).data])
    assert.throws(()=>parseBulletin(data));
  assert.throws(()=>parseBulletin(files[0].data,392));
  assert.throws(()=>analyze(synthetic,[]));
  assert.throws(()=>analyze(synthetic,Array(9).fill(files[0])));
});
