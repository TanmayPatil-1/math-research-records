/* Optional, offline checks of the single-file viewer. */
const path=require("node:path");
const fs=require("node:fs");
const assert=require("node:assert/strict");
const {execFileSync}=require("node:child_process");
const {chromium}=require("playwright");
const py=String.raw`
import json,runpy
s=runpy.run_path("sweep.py")
a,d=s["records"]()
times=[r[0] for r in d]
sql=s["enumerate_sql"](a,times)
print(json.dumps([[[i,p,q] for *_,i in a for p,q in (sql[b,i],)] for b in range(121)],separators=(",",":")))
`;
(async()=>{
 const reference=JSON.parse(execFileSync("python3",["-IB","-c",py],{cwd:__dirname,encoding:"utf-8",maxBuffer:4*1024*1024}));
 const browser=await chromium.launch({executablePath:process.env.CHROMIUM,headless:true,args:["--disable-dev-shm-usage"]});
 try{
  const page=await browser.newPage({offline:true});
  page.setDefaultTimeout(4000);
  const problems=[];
  page.on("pageerror",e=>problems.push(e.message));
  page.on("request",r=>problems.push(r.url()));
  await page.setContent(fs.readFileSync(path.join(__dirname,"Departures.html"),"utf8"));
  await page.evaluate(fs.readFileSync(process.env.AXE_PATH||require.resolve("axe-core/axe.min.js"),"utf8"));
  async function audit(){
    const result=await page.evaluate(async()=> (await axe.run()).violations.map(v=>[v.id,v.nodes.map(r=>r.target.join()).slice(0,4)]));
    assert.deepEqual(result,[]);
  }
  async function text(sel,expected){assert.equal(await page.textContent("#"+sel),expected)}
  await text("before","06:56");await text("after","07:01");
  await text("overall","109 of 549 eligible arrivals move to a later train");
  for(const width of [1320,980,851,830,650,390,320]){
    await page.setViewportSize({width,height:1000});
    assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth),0,"width "+width);
    if(process.env.SHOTS&&[1320,390].includes(width)){
      await page.screenshot({path:path.join(process.env.SHOTS,"choices-"+width+".png"),fullPage:true});
    }
    if([1320,320].includes(width))await audit();
  }
  await page.click("#edge");await text("before","07:10");await text("after","07:10");
  await page.locator("#buffer").press("ArrowRight");
  await text("seconds","11 s"); await text("before","07:10");
  await text("after","07:14");assert.match(await page.textContent("#why"),/1 second short/);await audit();
  await page.selectOption("#call","80072597");await text("after","None");
  await page.click("details summary");await audit();
  await page.click("#reset");await page.click('[data-b="90"]');
  await text("before","07:01");await text("after","07:01");
  await text("overall","113 of 548 eligible arrivals move to a later train");
  const checked=await page.evaluate(reference=>{
    let n=0;
    for(let b=0;b<=120;b++){
      const list=pairs(b);
      if(list.length!==552)throw Error("wrong number");
      let count=0,total=0;
      for(let i=0;i<list.length;i++){
        const [u,v]=list[i];
        const [rec,before,after]=reference[b][i];
        if(arrivals[i][4]!==rec||(u?u[0]:null)!==before||(v?v[0]:null)!==after)throw Error("choice mismatch "+[b,i]);
        if(before!==null)total++;
        if(after!==null&&before!==after)count++;
        n++;
      }
      $("buffer").value=b;
      $("buffer").dispatchEvent(new Event("input"));
      if($("overall").textContent!==count+" of "+total+" eligible arrivals move to a later train")throw Error("count "+b);
      if(document.documentElement.scrollWidth>innerWidth)throw Error("overflow "+b);
    }
    return n;
  },reference);
  assert.equal(checked,66792);assert.deepEqual(problems,[]);
  console.log("66,792 browser choices and all 121 visible totals agree with SQL. Seven widths, four axe checks, keyboard control and offline operation passed.");
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
