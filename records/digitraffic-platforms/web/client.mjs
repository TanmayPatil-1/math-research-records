// SPDX-License-Identifier: MIT
import {analyze} from './engine.mjs';
const $ = id => document.getElementById(id);
const put = (id, value) => { $(id).textContent = value; };
const fmt = n => n.toLocaleString('en-US');
const tabButtons = [...document.querySelectorAll('.filters button')];
const size = 10;
let report, mode, page, visible, running = false;
function element(tag, value, className) {
  const e = document.createElement(tag);
  e.textContent = value;
  if (className) e.className = className;
  return e;
}

function time(source) {
  if (source.timestamp === null) return source.file;
  const date = new Date(source.timestamp*1000);
  if (isNaN(+date)) return source.file;
  return date.toISOString().slice(0,19).replace('T',' ');
}

function showPage(num) {
  page = num;
  const start = page*size, stop = Math.min(visible.length, start+size);
  const tbody = $('rows');
  tbody.replaceChildren();
  for (const row of visible.slice(start, stop)) {
    const tr = document.createElement('tr');
    tr.setAttribute('role','row');
    const src = report.sources[row.source];
    for (const key of ['direct','assigned','trip','sequence']) {
      const v = row[key];
      tr.append(element('td', v === '' ? 'Blank' : v ?? '—', v == null ? 'dim' : 'id'));
    }
    const when = element('td', time(src));
    when.title = src.file;
    tr.append(when);
    let label = 'Found', status = 'good';
    if (row.missing.length) {label = 'Missing ID'; status = 'warn';}
    else if (row.conflict) {label = 'IDs differ'; status = 'warn';}
    else if (row.blank) {label = 'Blank'; status = '';}
    else if (!row.direct && !row.assigned) {label = row.sequence === null ? 'No key' : 'Sequence only'; status = '';}
    const result = element('td','');
    result.append(element('span',label,'badge '+status));
    tr.append(result);
    [...tr.children].forEach((td,i)=>{
      td.setAttribute('role','cell');
      td.dataset.label = ['Stop ID','Assigned ID','Trip ID','Seq.','Bulletin · UTC','Lookup'][i];
    });
    tbody.append(tr);
  }
  if (!visible.length) {
    const empty = tbody.insertRow().insertCell();
    empty.colSpan = 6;
    empty.textContent = $('query').value ? 'No results. Clear the search or change the filter.' : 'No rows in this category.';
  }
  put('range', (visible.length ? fmt(start+1)+'–'+fmt(stop)+' of ' : '') + fmt(visible.length) + ' rows');
  $('prev').disabled = page === 0;
  $('next').disabled = stop >= visible.length;
}

function filter(nextMode) {
  mode = nextMode;
  const q = $('query').value.toLowerCase().trim();
  tabButtons.forEach(b => b.setAttribute('aria-pressed',String(b.value === mode)));
  visible = report.rows.filter(r => {
    if (mode === 'missing' && !r.missing.length || mode === 'blank' && !r.blank ||
        mode === 'assigned' && !r.assigned) return false;
    return !q || [r.direct, r.assigned, r.trip, r.entity, r.route, r.date, report.sources[r.source].file]
      .some(x => x?.toLowerCase().includes(q));
  });
  showPage(0);
}

function display(result, example) {
  report = result;
  const n = report.sources.length;
  $('demo').hidden = example;
  $('save').disabled = false;
  put('kind', example ? 'Saved example · Finland' : 'Local files · ID lookup');
  put('heading', example ? 'Fintraffic passenger rail' : report.schedule);
  put('source', (example ? '29 Dec 2026 · ' : '') + fmt(report.stops)+' scheduled stop IDs · '+
     fmt(n)+(n === 1 ? ' bulletin' : ' bulletins'));
  put('missing',fmt(report.missing_ids.length));
  $('missing').parentElement.classList.toggle('clear',!report.missing_ids.length);
  put('affected',fmt(report.unresolved)+(report.unresolved === 1 ? ' affected row' : ' affected rows'));
  put('updates',fmt(report.updates));
  put('nfiles',n === 1 ? 'In this bulletin' : 'Across all bulletins');
  put('assignments',fmt(report.assignments));
  put('blanks',fmt(report.blanks));
  const note = $('notice');
  note.replaceChildren();
  if (report.missing_ids.length) {
    note.append('Absent from stops.txt ');
    for (const id of report.missing_ids.slice(0,10)) note.append(element('code',id),' ');
    if (report.missing_ids.length>10) note.append(' + '+fmt(report.missing_ids.length-10)+' more in the export.');
  } else note.append('All nonempty IDs were found in stops.txt. Check the trip and service date separately.');
  if (report.conflicts) note.append(' Two different IDs appear in '+fmt(report.conflicts)+' rows.');
  $('filelist').replaceChildren(...report.sources.map(src => element('li',src.file+' · '+fmt(src.updates)+' updates')));
  $('query').value = '';
  filter(report.unresolved ? 'missing' : report.blanks ? 'blank' : 'all');
}

function example() {
  const decode = ([name,b64]) => ({name,data:Uint8Array.from(atob(b64),c=>c.charCodeAt(0))});
  const [schedule,...sources] = EXAMPLE_DATA.map(decode);
  const result = analyze(schedule,sources);
  result.example_credit = 'Source: Fintraffic / digitraffic.fi, license CC BY 4.0. Selected stop list and archived bulletins, 2026-12-29. https://www.digitraffic.fi/en/railway-traffic/#gtfs https://creativecommons.org/licenses/by/4.0/';
  display(result,true);
  $('schedule').value = '';
  $('feeds').value = '';
  $('warning').hidden = true;
  openForm(false);
}

function openForm(open) {
  $('form').hidden = !open;
  $('pick').setAttribute('aria-expanded',String(open));
  $('pick').textContent = open ? 'Hide file picker' : 'Check your files';
}

async function run() {
  if (running) return;
  running = true;
  $('run').disabled = $('demo').disabled = $('pick').disabled = true;
  $('warning').hidden = true;
  put('run','Reading files…');
  try {
    const schedule = $('schedule').files[0], bulletins = [...$('feeds').files];
    if (!schedule || !bulletins.length || bulletins.length > 8) throw Error('Choose one schedule and one to eight TripUpdates files.');
    if (schedule.size > 128*1024*1024 || bulletins.reduce((sum,f)=>sum+f.size,0) > 64*1024*1024)
      throw Error('The selection exceeds the file limits above.');
    const load = async file => ({name:file.name,data:new Uint8Array(await file.arrayBuffer())});
    const parsed = analyze(await load(schedule),await Promise.all(bulletins.map(load)));
    display(parsed,false);
    openForm(false);
    $('report').scrollIntoView({block:'start'});
  } catch (err) {
    $('warning').hidden = false;
    put('warning','Check failed. '+err.message+' The previous report is still shown.');
  } finally {
    running = false;
    $('run').disabled = $('demo').disabled = $('pick').disabled = false;
    put('run','Compare files');
  }
}

$('prev').onclick = () => showPage(page-1);
$('next').onclick = () => showPage(page+1);
$('query').oninput = () => filter(mode);
tabButtons.forEach(b => b.onclick = () => filter(b.value));
$('pick').onclick = () => openForm($('form').hidden);
$('run').onclick = run;
$('demo').onclick = example;
$('save').onclick = () => {
  const href = URL.createObjectURL(new Blob([JSON.stringify(report,null,2)+'\n'],{type:'application/json'}));
  const download = document.createElement('a');
  download.href = href;
  download.download = report.example_credit ? 'railcheck-fintraffic-example.json' : 'railcheck-results.json';
  download.click();
  setTimeout(()=>URL.revokeObjectURL(href),60000);
};
example();
