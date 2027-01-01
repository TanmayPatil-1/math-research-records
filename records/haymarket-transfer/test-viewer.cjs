/* Offline QA. Run with Playwright and axe-core. */
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {chromium}=require('playwright');
const read=name=>fs.readFileSync(path.join(__dirname,name),'utf8');
(async()=>{
 const b=await chromium.launch({executablePath:process.env.CHROMIUM,headless:true,args:['--disable-dev-shm-usage']});
 try{
  const p=await b.newPage({offline:true,acceptDownloads:true});
  const errors=[],requests=[];
  p.on("request",r=>requests.push(r.url()));p.on("pageerror",e=>errors.push(e.message));
  p.setDefaultTimeout(5000);
  await p.setContent(read("Haymarket.html"));
  assert.equal(await p.textContent("#outcome"),"50 seconds short");
  await p.evaluate(fs.readFileSync(process.env.AXE_PATH||require.resolve("axe-core/axe.min.js"),"utf8"));
  async function audit(){
    let v=await p.evaluate(async()=>(await axe.run(document)).violations.map(r=>[r.id,r.nodes.map(x=>x.target.join()).slice(0,3)]));
    assert.deepEqual(v,[]);
  }
  for(let width of [1320,980,830,750,650,390,320]){
    await p.setViewportSize({width,height:980});
    assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth-innerWidth),0,"overflow at "+width);
    if(process.env.SHOTS&&[1320,390].includes(width))await p.screenshot({path:path.join(process.env.SHOTS,width+'.png')});
    if([1320,320].includes(width))await audit();
  }
  await p.click("#reset");assert.equal(await p.textContent("#outcome"),"70 seconds left");await audit();
  await p.click("#lift906");assert.equal(await p.textContent("#outcome"),"No modeled path");await audit();
  await p.click("#example");await p.click("#steps summary");assert.equal(await p.locator("#walk li").count(),11);
  assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth-innerWidth),0);
  const table=read("expected.csv");
  const cases=table.trimEnd().split("\n").slice(1).map(line=>line.split(","));
  const problems=await p.evaluate(rows=>{
   const failures=[];
   for(const [closures,u,v,expected] of rows){
    const off=closures.split(" ");
    const p=document.querySelector("#pair");
    p.selectedIndex=[...p.options].findIndex(o=>o.textContent.includes(u+" →")&&o.textContent.endsWith(" "+v));
    p.dispatchEvent(new Event("change"));
    const buttons=document.querySelectorAll('#buttons button');
    for(const btn of buttons)if((btn.getAttribute("aria-pressed")==="true")!==off.includes(btn.id.slice(4)))btn.click();
    const price=document.querySelector("#cost").textContent;
    const steps=[...document.querySelectorAll("#line .point")].map(e=>e.textContent);
    const target=expected==="NO_PATH"?"No path":expected+" s";
    const via=steps.some(t=>t.startsWith("70025"));
    if(p.selectedIndex<0||price!==target||via!==(expected==="230")||document.documentElement.scrollWidth>innerWidth||
      document.querySelector("#gapRow").hidden===(u==="70203"&&v==="70024")||
      (expected==="NO_PATH")!==(steps.length===0))failures.push([closures,u,v,price,target]);
   }
   return failures;
  },cases);
  assert.equal(cases.length,256);assert.deepEqual(problems.slice(0,3),[]);
  const [dl]=await Promise.all([p.waitForEvent("download"),p.click("#save")]);
  assert.equal(fs.readFileSync(await dl.path(),"utf8"),table);
  assert.deepEqual(requests,[]);assert.deepEqual(errors,[]);
  console.log('256 states match the CSV. All 7 widths and 4 axe checks passed. Download matches exactly. No network requests or browser errors.');
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
