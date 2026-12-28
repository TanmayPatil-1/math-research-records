// Feed every possible single extra token to the two reference lists.
// Emit actual page certificates for a separate Python verifier.
"use strict";
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const assert=require("node:assert/strict");
const read=f=>fs.readFileSync(path.join(__dirname,"../toolkit",f),"utf8");
const src=read("audit.html").split('<script id="engine">')[1].split("</script>")[0];
const {audit,largest}=vm.compileFunction(src+"\nreturn {audit,largest};",[])();

async function main(){
  for(const name of ["published","second"]){
    const words=JSON.parse(read(name+".json"));
    let count=0;
    for(let i=0;i<16384;i++){
      const extra=i.toString(4).padStart(7,"0");
      if(words.includes(extra))continue;
      const input=words.slice();
      const pos=count%21;
      input.splice(pos,0,extra);
      const report=audit(JSON.stringify(input),"0123");
      assert.equal(report.valid,false);
      assert.equal(report.size,21);
      assert.equal(report.pairs,210);
      assert(report.conflicts.every(([a,b])=>a===pos||b===pos));
      const cert=largest(report);
      assert.deepEqual(cert.removed_indices,[pos]);
      assert.deepEqual(cert.kept_indices.map(j=>input[j]),words);
      const line=JSON.stringify([report.conflicts.length,cert])+"\n";
      if(!process.stdout.write(line))await new Promise(resolve=>process.stdout.once("drain",resolve));
      count++;
      if(count%4096===0)console.error(name,count,"lists processed");
    }
    assert.equal(count,16364);
  }
}
main().catch(e=>{console.error(e);process.exitCode=1;});
