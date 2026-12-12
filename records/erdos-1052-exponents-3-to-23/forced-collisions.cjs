"use strict";
const assert = require("node:assert/strict");
const P=25893760589n;
const hubs=new Set([2n,3n,5n,P]);
const factor=n=>{
  const out=[];
  for(let p=2n;p*p<=n;p+=p===2n?1n:2n){
    if(n%p)continue;
    let e=0;
    while(n%p===0n){n/=p;e++}
    out.push([p,e]);
  }
  if(n>1n)out.push([n,1]);
  return out;
};
assert.equal(factor(P).length,1);
assert.equal((P**128n+1n)%257n,0n);
const survivors=[];
for(let b=3;b<=23;b++){
  const todo=[["3^"+b,3n**BigInt(b)+1n],["5^4",626n],["P^128",257n]];
  const source=new Map();
  let obstruction=null;
  while(todo.length&&!obstruction){
    const [tag,k]=todo.shift();
    for(const [p,e] of factor(k)){
      if(hubs.has(p))continue;
      if(e!==1||source.has(p)){obstruction=[p.toString(),source.get(p)??tag,tag,e];break;}
      source.set(p,tag);
      todo.push([p.toString(),p+1n]);
    }
  }
  if(!obstruction)survivors.push(b);
  console.log(b,obstruction??"no collision");
}
assert.deepEqual(survivors,[3,4,5,6,7,11,13]);
