/* Optional local browser checks. Supply CHROMIUM and AXE_PATH, or install their packages. */
const { chromium } = require('playwright');
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const pageFile = path.join(__dirname,'Check-coverage.html');
const get = (f) => fs.readFileSync(path.join(__dirname,'evidence',f),'utf8');
const example = JSON.parse(get('candidate-1.json'));
const axe = fs.readFileSync(process.env.AXE_PATH||require.resolve('axe-core/axe.min.js'),'utf8');
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.CHROMIUM,headless:true,args:["--disable-dev-shm-usage"]});
 try{
 const context=await browser.newContext({offline:true,acceptDownloads:true});
 const p=await context.newPage(),network=[],errors=[];
 p.on('request',r=>network.push(r.url()));p.on('pageerror',e=>errors.push(e.message));
 p.setDefaultTimeout(4500);
 await p.setContent(fs.readFileSync(pageFile,'utf8'));
 const text=id=>p.locator('#'+id).textContent();
 const click=id=>p.locator('#'+id).click();
 const shown=async (...v)=>assert.deepEqual(await Promise.all(['reported','partial','blocked'].map(text)),v.map(String));
 const load=async(name,s)=>{await p.setInputFiles('#file',{name,mimeType:"text/plain",buffer:Buffer.from(s)});await p.waitForFunction(n=>document.getElementById('headline').textContent===n||!document.getElementById("alert").hidden,name)};
 const audit=async label=>{
  const violations=await p.evaluate(async()=>{const a=await axe.run(document);return a.violations.map(v=>[v.id,v.nodes.map(n=>n.target.join()).slice(0,4)])});
  assert.deepEqual(violations,[],label+" "+JSON.stringify(violations));
 };
 await shown(4,3,12);
 await p.evaluate(axe);
 for(const width of [1440,1024,820,768,600,390,320]){
  await p.setViewportSize({width,height:950});
  const overflow=await p.evaluate(()=>document.documentElement.scrollWidth-innerWidth);
  if(process.env.SHOTS&&[1440,390].includes(width))await p.screenshot({path:path.join(process.env.SHOTS,width+'.png')});
  assert.equal(overflow,0,"overflow at "+width);
  if([1440,320].includes(width))await audit('examples '+width);
 }
 await click("after");await shown(6,0,0);
 await p.fill("#search","route_color_contrast");assert.match(await text("count"),/^1 of 4/);
 await click("before");assert.match(await text("count"),/^2 of 19/);
 await p.selectOption("#kind","partial");assert.match(await text("count"),/^1 of 19/);
 const [download]=await Promise.all([p.waitForEvent("download"),click("save")]);
 const csv=fs.readFileSync(await download.path(),"utf8").trim().split(/\r?\n/);
 assert.equal(csv.length,2);assert.equal(csv[1],'"partial","RouteColorContrastValidator","","","","route_color_contrast"');
 await p.fill("#search","no such code");assert.equal(await p.isDisabled("#save"),true);
 const names=[["visible_bad","visible_fixed"],["url_bad","url_fixed"],["probe_endpoint_stops_error","probe_endpoint"],["parse_error","baseline"],...["broken_ring","typo_wrapped","mixed_bad_stop","spdx_bad_stop"].map(a=>[a,a])];
 const orig=JSON.parse(get('original.json'));
 for(const [i,pair] of names.entries()){
  await p.selectOption("#case",String(i));await p.fill("#search","");await p.selectOption("#kind","");
  for(const j of [0,1]){
   await click(j?"after":"before");
   const raw=i>=4&&j===0,obs=(raw?orig:example)[pair[j]+'.zip'];
   const n=obs.notices.reduce((a,r)=>a+r.totalNotices,0);
   const k=Object.keys(obs.skipped).filter(g=>g.endsWith('_WITH_ERROR')).reduce((a,g)=>a+obs.skipped[g].length,0);
   await shown(n,raw?'—':obs.partial.length,raw?'—':k);
   assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth-innerWidth),0);
  }
 }
 const report={summary:{validatorVersion:"9.0.1"},notices:[{code:'route_color_contrast',severity:'WARNING',totalNotices:1,sampleNotices:[{text:'<b>Literal & text</b>'}]}]};
 await load("old.json",JSON.stringify(report));await shown(1,"—","—");await p.locator("#rows summary").click();
 assert.match(await p.locator("#rows pre").textContent(),/<b>Literal/);assert.equal(await p.locator("#rows b").count(),0);
 await audit("local file");
 const mixed={...report,partiallyCheckedNoticeCodesByValidator:{RouteColorContrastValidator:["route_color_contrast"]},skippedNoticeCodesByValidator:{ExampleValidator:[]}};
 await load("mixed.json",JSON.stringify(mixed));await shown(1,1,1);
 await load("bad.json",JSON.stringify({...mixed,skippedNoticeCodesByValidator:{RouteColorContrastValidator:[]}}));
 assert.equal(await p.isVisible("#alert"),true);assert.equal(await text("headline"),"mixed.json");
 const invalid=async(name,data)=>{await p.setInputFiles('#file',{name,mimeType:'text/plain',buffer:Buffer.from(data)});await p.waitForFunction(()=>!document.getElementById("alert").hidden);await shown(1,1,1)};
 for (const s of ["{","",JSON.stringify({notices:[]}),JSON.stringify({...report,notices:[{...report.notices[0],totalNotices:-1}]})]){
  await p.evaluate(()=>document.getElementById("alert").hidden=true);await invalid("bad.json",s)
 }
 await p.selectOption("#case","0");await shown(4,3,12);
 if(process.env.RUNS){
  for(const filename of Object.keys(example)){
   const feed=filename.slice(0,-4);
   for(const arm of ["baseline","candidate"]){
    const root=path.join(process.env.RUNS,arm,feed);
    const r=JSON.parse(fs.readFileSync(path.join(root,'report.json'),'utf8'));
    const n=r.notices.reduce((a,x)=>a+x.totalNotices,0);
    const len=o=>o?Object.keys(o).length:'—';
    for(const file of ["report.json","stdout.out","file.err"]){
     await load(arm+"-"+feed+"-"+file,fs.readFileSync(path.join(root,file)));
     assert.equal(await p.isVisible("#alert"),false,arm+" "+feed+" "+file+" "+await text("alert"));
     if(file==="file.err"){
      const ob=(arm==="baseline"?orig:example)[filename];
      const expected=Object.keys(ob.skipped).filter(g=>g.endsWith("_WITH_ERROR")).reduce((a,g)=>a+ob.skipped[g].length,0);
      await shown('—',ob.partial?.length||"—",expected||"—");
     }else await shown(n,len(r.partiallyCheckedNoticeCodesByValidator),len(r.skippedNoticeCodesByValidator));
    }
   }
  }
  console.log("Imported 186 recorded CLI outputs, 62 each of report JSON, stdout JSON and file-mode logs.");
 }
 assert.deepEqual(network,[]);assert.deepEqual(errors,[]);
 console.log("Passed 16 example states, 7 viewport widths, local imports, filters, CSV and invalid-input controls. Zero network requests or page errors. No axe violations in the three tested states.");
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});

