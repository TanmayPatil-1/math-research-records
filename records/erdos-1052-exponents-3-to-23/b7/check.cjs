"use strict";
const assert=require("node:assert/strict");
const B=10000, P=25893760589n;
const fixed=new Set([547,137,23,313,157,79,257,43,11]);
const prime=n=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>=2};
const val=(n,p)=>{let e=0;while(n%p===0n){n/=p;e++}return e};
assert([...fixed,Number(P)].every(prime));
assert.deepEqual([3n**7n+1n,548n,138n,24n,5n**4n+1n,314n,158n,80n,258n,44n,12n],
 [4n*547n,4n*137n,6n*23n,8n*3n,2n*313n,2n*157n,2n*79n,16n*5n,6n*43n,4n*11n,4n*3n]);
const PP=P**128n, D=(PP+1n)/514n;
assert(D*514n===PP+1n && D%2n===1n && D%3n===2n && D%5n!==0n && D%P!==0n);
for(let r=257;r<=B;r+=256)assert(D%BigInt(r)!==0n);
const factors=[PP+1n,3n**7n+1n,5n**4n+1n,...[...fixed].map(p=>BigInt(p+1))];
const imports=[2n,3n,5n,P].map(p=>factors.reduce((s,n)=>s+val(n,p),0));
assert.deepEqual(imports,[21,4,1,0]);
const gcd=(a,b)=>b?gcd(b,a%b):a;
function Q(a,b=1n){const g=gcd(a,b);return [a/g,b/g]}
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>Q(a*d-b*c,b*d);
const div=([a,b],[c,d])=>Q(a*d,b*c);
const lt=([a,b],[c,d])=>a*d<b*c;
const cost=ps=>[3n,5n].map(h=>ps.reduce((v,p)=>v+val(BigInt(p+1),h),0));
const ratio=p=>Q(BigInt(p+1),BigInt(p));
const product=ps=>ps.map(ratio).reduce(mul,Q(1n));
const C=new Map(), tags=new Map(), choices=new Map();
for(let p=7;p<B;p+=2){
 if(fixed.has(p)||!prime(p))continue;
 let x=p+1;
 for(const h of [2,3,5])while(x%h===0)x/=h;
 const S=new Set([p]);
 for(let q=7;q<=x;q+=2){
  if(x%q!==0)continue;
  const child=C.get(q);
  if(!child||[...child].some(r=>S.has(r)))break;
  x/=q;
  if(x%q===0)break;
  for(const r of child)S.add(r);
 }
 if(x!==1)continue;
 const nodes=[...S], [a,b]=cost(nodes);
 if(a>2||b>3)continue;
 C.set(p,S);
 if(S.size===1)choices.set(p,new Map([[0,Q(1n)]]));
 const t=S.size===1?p:Math.min(...nodes.slice(1).map(r=>tags.get(r)));
 tags.set(p,t);
 const part=nodes.filter(r=>tags.get(r)===t), [i,j]=cost(part), key=4*i+j;
 const table=choices.get(t), w=product(part);
 if(!table.has(key)||lt(table.get(key),w))table.set(key,w);
}
let dp=new Map([[0,Q(1n)]]);
for(const opt of choices.values()){
 const next=new Map();
 for(const [a,x] of dp)for(const [b,y] of opt){
  if((a>>2)+(b>>2)>2||(a%4)+(b%4)>3)continue;
  const w=mul(x,y), k=a+b;
  if(!next.has(k)||lt(next.get(k),w))next.set(k,w);
 }
 dp=next;
}
const small=[...dp.values()].reduce((a,b)=>lt(a,b)?b:a);
const S=mul(Q(19999n,9999n),add(Q(128n,2n*P-1n),Q(BigInt(choices.size+32),10000n)));
assert(lt(S,Q(1n)));
const upper=div(small,sub(Q(1n),S));
const fixedRatio=[Q(3n**7n+1n,3n**7n),Q(5n**4n+1n,5n**4n),product([...fixed])].reduce(mul);
const expectedRatio=[Q(256n,243n),Q(128n,125n),Q(288n,257n)].reduce(mul);
assert.deepEqual(fixedRatio,expectedRatio);
const lower=div(Q(2n),[Q(2n**20n+1n,2n**20n),Q(PP+1n,PP),fixedRatio].reduce(mul));
assert(lt(upper,lower));
const floor=([a,b])=>String(a*10n**12n/b);
const ceil=([a,b])=>String((a*10n**12n+b-1n)/b);
console.log(JSON.stringify({imports,closures:C.size,terminals:choices.size,small:small.map(String),tail:S.map(String),upper_ceil12:ceil(upper),lower_floor12:floor(lower),gap_floor12:floor(sub(lower,upper))},null,2));
