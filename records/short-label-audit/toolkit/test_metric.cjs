// Cover every length-seven ordered pair up to a common relabeling of the
// left argument. The right argument ranges over the entire alphabet product.
"use strict";
const fs=require("node:fs"),vm=require("node:vm"),path=require("node:path"),assert=require("node:assert/strict");
const src=fs.readFileSync(path.join(__dirname,"audit.html"),"utf8").split('<script id="engine">')[1].split('</script>')[0];
const {cost,survivors,alignmentCost}=vm.compileFunction(src+"\nreturn {cost,survivors,alignmentCost};",[])();
const all=Array.from({length:16384},(_,i)=>i.toString(4).padStart(7,"0"));
const sets=all.map(w=>survivors(w,"0123"));
const trial=process.argv[2]==="trial";
let rows=0,covered=0,hist=Array(8).fill(0);
for(let i=0;i<all.length;i++){
  let w=all[i],k=0,representative=true;
  for(let z of w){if(+z>k){representative=false;break;}if(+z===k)k++;}
  if(!representative)continue;
  if(trial&&rows===32)break;
  const multiplicity=[1,4,12,24,24][k];
  rows++;covered+=multiplicity;
  for(let j=0;j<all.length;j++){
    const d=alignmentCost(sets[i],sets[j]);
    if(d!==cost(w,all[j]))throw Error("Disagreement on "+w+" and "+all[j]);
    hist[d]+=multiplicity;
  }
  if(rows%200===0)console.log("rows",rows,"ordered pairs represented",covered*16384);
}
console.log("ordered histogram",JSON.stringify(hist));
if(!trial){
  assert.equal(rows,715);assert.equal(covered,16384);assert.equal(hist[0],16384);
  assert.equal(hist.reduce((a,b)=>a+b),268435456);
  assert.equal(hist[5]+hist[6]+hist[7],166266744);
  console.log("PASS",rows*16384,"direct comparisons covering",covered*16384,"ordered pairs");
}
