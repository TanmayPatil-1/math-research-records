"use strict";
const fs=require("node:fs"), path=require("node:path"), vm=require("node:vm");
const assert=require("node:assert/strict");
const read=f=>fs.readFileSync(path.join(__dirname,f),"utf8");
const page=read("audit.html");
function script(id){
  const chunks=page.split('<script id="'+id+'">');
  assert.equal(chunks.length,2);
  return chunks[1].split('</script>')[0];
}
class Element{
  constructor(){this.style={};this.dataset={};this.handlers={};this.children=[];this.value="";}
  append(...q){this.children.push(...q);}
  replaceChildren(...q){this.children=[...q];}
  setAttribute(k,v){this[k]=v;}
  addEventListener(k,f){this.handlers[k]=f;}
  focus(){}
  remove(){}
  click(){if(this.handlers.click)this.handlers.click();else this.activated=true;}
}
const nodes={};
for(const hit of page.matchAll(/ id="([^"]+)"/g)){
  assert(!Object.hasOwn(nodes,hit[1]),"duplicate ID");
  nodes[hit[1]]=new Element();
}
const document={getElementById:id=>nodes[id],body:new Element(),createElement:()=>new Element()};
nodes.sample.value="published";
let blob=null,released=false;
const url={createObjectURL:b=>{blob=b;return "blob:local";},revokeObjectURL:u=>{assert.equal(u,"blob:local");released=true;}};
const engine=vm.compileFunction(script("engine")+"\n"+script("interface")+
 '\nreturn {audit,cost,parse,samples,alignmentCost,survivors,largest};',
 ["document","URL","setTimeout","Blob"])(document,url,f=>f(),Blob);
function checkReport(r){
  assert.equal(r.pairs,r.size*(r.size-1)/2);
  assert.equal(r.pairTable.length,r.pairs);
  for(const [i,j,d] of r.pairTable){
    const a=r.words[i],b=r.words[j];
    const rows=engine.cost(a,b,true);
    assert.equal(rows.map(p=>p[0]||"").join(""),a);
    assert.equal(rows.map(p=>p[1]||"").join(""),b);
    assert.equal(rows.filter(([x,y])=>x!==y).length,d);
    assert(rows.every(([x,y])=>x!==null||y!==null));
  }
}
async function main(){
  assert.deepEqual(engine.samples.published,JSON.parse(read("published.json")));
  assert.deepEqual(engine.samples.second,JSON.parse(read("second.json")));
  for(const [name,valid,minimum] of [["published",true,5],["second",true,5],["inserted",true,5],["shift",false,2],["damaged",false,1]]){
    nodes.sample.value=name;nodes.sample.handlers.change();
    const report=engine.audit(nodes.words.value,nodes.alphabet.value);
    checkReport(report);
    assert.equal(report.valid,valid);assert.equal(report.minimum,minimum);assert.equal(report.meets_21_target,false);
    if(name==="published")assert.deepEqual(report.histogram,{5:144,6:26,7:20});
    if(name==="second")assert.deepEqual(report.histogram,{5:144,6:40,7:6});
    assert.equal(nodes.panel.dataset.state,valid?"pass":"fail");
    assert.equal(nodes.warning.hidden,true);
    assert.equal(Number(nodes.minimum.textContent),minimum);
    assert.equal(nodes.pair.children.length,report.pairs);
    nodes.pair.value=String(report.pairs-1);nodes.pair.handlers.change();
    assert.equal(nodes.alignment.children.length,2);
    nodes.export.click();
    assert.equal(blob.type,"application/json");assert.deepEqual(JSON.parse(await blob.text()),report);
    if(process.argv[2]==="--export"){
      assert(process.argv[3]);
      fs.writeFileSync(path.join(process.argv[3],name+".report.json"),await blob.text(),{flag:"wx"});
    }
    assert.equal(released,true);released=false;
    const link=document.body.children.at(-1);
    assert.equal(link.download,"codebook-audit.json");assert.equal(link.activated,true);
    assert.equal(nodes.repairPanel.hidden,valid);
    if(!valid){
      nodes.repair.click();
      assert.equal(nodes.repairDetail.hidden,false);assert.equal(nodes.files.hidden,false);
      const exported={};
      for(const [id,file] of [["saveList","kept"],["saveProof","repair"],["saveSource","original"]]){
        nodes[id].click();
        const a=document.body.children.at(-1);
        assert.equal(a.download,file+".json");assert.equal(a.activated,true);
        const data=await blob.text();
        exported[file]=JSON.parse(data);
        if(process.argv[2]==="--export")fs.writeFileSync(path.join(process.argv[3],name+"."+file+".json"),data,{flag:"wx"});
      }
      assert.deepEqual(exported.original,report.words);
      assert.deepEqual(exported.kept,exported.repair.kept_indices.map(i=>report.words[i]));
      assert.equal(exported.kept.length,name==="shift"?1:20);
      assert.equal(exported.repair.minimum_removals,name==="shift"?1:8);
      if(name==="damaged"){
        assert.deepEqual(exported.original,JSON.parse(read("damaged.json")));
        assert.deepEqual(exported.kept,JSON.parse(read("published.json")));
        assert(nodes.reason.textContent.includes("8 disjoint"));
      }
      released=false;
    }
    nodes.words.handlers.input();assert.equal(nodes.export.disabled,true);assert.equal(nodes.results.hidden,true);
    assert.equal(nodes.repairPanel.hidden,true);
    const old=document.body.children.length;nodes.saveList.click();nodes.saveProof.click();nodes.saveSource.click();
    assert.equal(document.body.children.length,old);
  }
  const str=JSON.stringify(engine.samples.published);
  assert.deepEqual(engine.audit(str,"0123"),engine.audit(engine.samples.published.join(" \n"),"0123"));
  for(const raw of ["","0000000","0000000 0000000","0000000 0000004","0000000 123",
                    "0000000 <input>","[1,2]","[oops","{}","0123012 1230123\n0003332!"]){
    nodes.words.value=raw;nodes.check.click();
    assert.equal(nodes.warning.hidden,false);assert.equal(nodes.results.hidden,true);assert.equal(nodes.export.disabled,true);
  }
  nodes.clear.click();assert.equal(nodes.words.value,"");
  for(const alpha of ["012","0123 ","01234","0121","QØRT"])assert.throws(()=>engine.audit(str,alpha));
  nodes.alphabet.value="abcd";nodes.alphabet.handlers.input();nodes.words.value="abcdabc bcdabcd";nodes.check.click();
  assert.equal(nodes.panel.dataset.state,"fail");assert.equal(nodes.minimum.textContent,"2");
  const book=Array.from({length:128},(_,j)=>j.toString(4).padStart(7,"0"));
  const r=engine.audit(book.join("\n"),"0123");checkReport(r);assert.equal(r.valid,false);
  assert(r.conflicts.length>0);assert.throws(()=>engine.audit(book.concat(["3333333"]).join("\n"),"0123"));
  console.log("PASS audit examples, pair alignments, invalid input, custom alphabet, 128-token list and JSON export");
  let seed=2468284;
  for(let n of [24,48,96,128]){
    const chosen=new Set();
    while(chosen.size<n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;chosen.add((seed>>>18).toString(4).padStart(7,"0"));}
    const words=[...chosen],r=engine.audit(JSON.stringify(words),"0123");
    const proof=engine.largest(r);
    if(n===128){assert(proof.nodes>1);assert.throws(()=>engine.largest(r,1),/limit/);}
    const kept=proof.kept_indices.map(i=>words[i]);
    assert.equal(engine.audit(JSON.stringify(kept),"0123").valid,true);
    if(process.argv[2]==="--export"){
      for(const [tag,obj] of [["original",words],["repair",proof],["kept",kept]])
        fs.writeFileSync(path.join(process.argv[3],"test"+n+"."+tag+".json"),JSON.stringify(obj),{flag:"wx"});
    }
  }
  console.log("PASS repair actions, downloads, limit, reset and four additional lists through size 128");
  const f=path.join(__dirname,"../insert/sets17.txt");
  if(fs.existsSync(f)){
    const examples=read("../insert/sets16.txt").trim().split("\n").map(s=>s.split("+")[0].trim())
       .concat(read("../insert/sets17.txt").trim().split("\n"));
    assert.equal(examples.length,202);
    for(let s of examples){
      const r=engine.audit(s,"0123");checkReport(r);assert.equal(r.valid,true);
    }
    console.log("PASS all 158 insertion optima and 44 unrestricted completions of size 17");
  }
}
main().catch(e=>{console.error(e);process.exitCode=1;});
