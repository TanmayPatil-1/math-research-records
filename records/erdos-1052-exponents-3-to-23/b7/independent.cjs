"use strict";
const assert = require("node:assert/strict");
const B=2500, P=25893760589n;
const fact=n=>{let f=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0;while(n%p===0){n/=p;e++}f.push([p,e])}if(n>1)f.push([n,1]);return f};
const U=new Set([11,23,43,79,137,157,257,313,547]), c=new Map();
for(let p=7;p<B;p+=2){
 if(fact(p).length!==1||fact(p)[0][1]!==1||U.has(p))continue;
 let mask=1n<<BigInt(p), a=0,b=0,n=BigInt(p+1),d=BigInt(p),good=true;
 for(const [q,e] of fact(p+1)){
  if(q===2)continue;
  if(q===3){a+=e;continue}
  if(q===5){b+=e;continue}
  const ch=c.get(q);
  if(e!==1||!ch||(ch.mask&mask)){good=false;break}
  a+=ch.a;b+=ch.b;mask|=ch.mask;n*=ch.n;d*=ch.d;
 }
 if(good&&a<=2&&b<=3)c.set(p,{p,mask,a,b,n,d});
}
let best=[1n,1n,[]], seen=0, items=[...c.values()];
function visit(i,m,a,b,n,d,ts){
 seen++;
 if(n*best[1]>d*best[0])best=[n,d,ts];
 for(let j=i;j<items.length;j++){
  const x=items[j];
  if((m&x.mask)===0n&&a+x.a<=2&&b+x.b<=3) visit(j+1,m|x.mask,a+x.a,b+x.b,n*x.n,d*x.d,[...ts,x.p]);
 }
}
visit(0,0n,0,0,1n,1n,[]);
const g=(a,b)=>b?g(b,a%b):a;
const F=(n,d=1n)=>{const z=g(n,d); return [n/z,d/z]};
const mul=([a,b],[c,d])=>F(a*c,b*d);
const add=([a,b],[c,d])=>F(a*d+c*b,b*d);
const div=([a,b],[c,d])=>F(a*d,b*c);
const neg=([a,b])=>[-a,b];
const leaves=items.filter(x=>x.mask===(1n<<BigInt(x.p))).length;
let s=add(F(128n,2n*P-1n),F(BigInt(leaves),BigInt(B)));
for(let i=0n;i<=3n;i++)for(let j=0n;j<=3n;j++){let v=2n*3n**i*5n**j;while(v-1n<BigInt(B))v*=2n;s=add(s,F(2n,v-1n))}
s=mul(s,F(2n*BigInt(B)-1n,BigInt(B)-1n));
const upper=div(best.slice(0,2),add(F(1n),neg(s)));
const need=div(F(2n),[F(2n**20n+1n,2n**20n),F(P**128n+1n,P**128n),F(256n,243n),F(128n,125n),F(288n,257n)].reduce(mul));
const gap=add(need,neg(upper));
const scaledFloor=([n,d])=>String(10n**12n*n/d);
const scaledCeil=([n,d])=>String((10n**12n*n+d-1n)/d);
const isPrime = p => { for (let d=2n; d*d<=p; d++) if (p%d===0n) return false; return p>=2n; };
assert(isPrime(P) && [...U].every(p => isPrime(BigInt(p))));
assert.equal(3n**7n+1n,4n*547n);
assert.equal(547n+1n,4n*137n);
assert.equal(137n+1n,2n*3n*23n);
assert.equal(23n+1n,8n*3n);
assert.equal(5n**4n+1n,2n*313n);
assert.equal(313n+1n,2n*157n);
assert.equal(157n+1n,2n*79n);
assert.equal(79n+1n,16n*5n);
assert.equal(257n+1n,6n*43n);
assert.equal(43n+1n,4n*11n);
assert.equal(11n+1n,4n*3n);
const root = P**128n+1n;
assert.equal(root%514n,0n);
const D=root/514n;
assert.equal(D%3n,2n);
assert.equal(D%2n,1n);
const successors=[root,2188n,548n,138n,24n,626n,314n,158n,80n,258n,44n,12n];
function valuation(x,p) {
 let e=0;
 while(x%p===0n) { x/=p; e++; }
 return e;
}
assert.deepEqual([2n,3n,5n].map(p=>successors.reduce((a,x)=>a+valuation(x,p),0)),[21,4,1]);
assert(s[0]<s[1]);
for(let r=257;r<=B;r+=256)if(D%BigInt(r)===0n)throw Error('small D root');
if(gap[0]<=0n)throw Error('not excluded');
console.log(JSON.stringify({closures:items.length,leaves,seen,top:best[2],pack:F(best[0],best[1]).map(String),s:scaledCeil(s),upper:scaledCeil(upper),need:scaledFloor(need),gap:scaledFloor(gap)}, null, 2));
