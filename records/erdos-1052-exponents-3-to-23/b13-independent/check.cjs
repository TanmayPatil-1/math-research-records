"use strict";
const assert = require("node:assert/strict");
const B=8000, P=25893760589n;
const fact=n=>{
 const f=[];
 for(let p=2;p*p<=n;p++)if(n%p===0){let e=0;while(n%p===0){n/=p;e++}f.push([p,e]);}
 if(n>1)f.push([n,1]);
 return f;
};
const prime=n=>n>=2&&fact(n).length===1&&fact(n)[0][1]===1;
const fixed=new Set([398581,17,19,617,103,13,7,313,157,79,257,43,11]);
assert(prime(Number(P))&&[...fixed].every(prime));
assert.deepEqual([3**13+1,398582,18,20,618,104,14,8,626,314,158,80,258,44,12],
 [4*398581,2*17*19*617,2*3**2,4*5,2*3*103,8*13,2*7,8,2*313,2*157,2*79,16*5,6*43,4*11,4*3]);
const simpleImports = [3**13+1,626,514,...[...fixed].map(p=>p+1)]
 .flatMap(n=>fact(n).filter(([p])=>p>5));
assert(simpleImports.length===fixed.size);
assert(simpleImports.every(([p,e])=>fixed.has(p)&&e===1));
assert(new Set(simpleImports.map(([p])=>p)).size===fixed.size);
const PP=P**128n,D=(PP+1n)/514n;
assert(D*514n===PP+1n&&D%2n===1n&&D%3n===2n&&D%5n!==0n&&D%P!==0n);
for(let r=257;r<=B;r+=256)assert(D%BigInt(r)!==0n);
const v=(n,p)=>{let e=0;while(n%p===0n){e++;n/=p;}return e;};
const receipts=[PP+1n,BigInt(3**13+1),626n,...[...fixed].map(p=>BigInt(p+1))];
assert.deepEqual([2n,3n,5n,P].map(p=>receipts.reduce((a,n)=>a+v(n,p),0)),[27,5,2,0]);
const items=[], known=new Map();
for(let p=7;p<B;p+=2){
 if(!prime(p)||fixed.has(p))continue;
 const mask=1n<<BigInt(items.length);
 let nodes=mask,a=0,b=0,n=BigInt(p+1),d=BigInt(p),ok=true;
 for(const [q,e] of fact(p+1)){
  if(q===2)continue;
  if(q===3){a+=e;continue;}
  if(q===5){b+=e;continue;}
  const ch=known.get(q);
  if(e!==1||!ch||(nodes&ch.nodes)!==0n){ok=false;break;}
  nodes|=ch.nodes;a+=ch.a;b+=ch.b;n*=ch.n;d*=ch.d;
 }
 if(ok&&a<=7&&b<=2){const c={p,mask,nodes,a,b,n,d};items.push(c);known.set(p,c);}
}
const g=(a,b)=>b?g(b,a%b):a;
const Q=(n,d=1n)=>{const z=g(n,d);return [n/z,d/z];};
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>Q(a*d-b*c,b*d);
const div=([a,b],[c,d])=>Q(a*d,b*c);
const gt=([a,b],[c,d])=>a*d>b*c;
const z=items.filter(x=>x.a===0&&x.b===0);
const positive=items.filter(x=>x.a!==0||x.b!==0);


const zeroPacks=[];
function enumerateZero(i,mask,value) {
 zeroPacks.push({mask,value});
 for(let j=i;j<z.length;j++){
  const x=z[j];
  if((x.nodes&mask)===0n)enumerateZero(j+1,mask|x.nodes,[value[0]*x.n,value[1]*x.d]);
 }
}
enumerateZero(0,0n,Q(1n));
zeroPacks.sort((x,y)=>gt(x.value,y.value)?-1:gt(y.value,x.value)?1:0);
positive.sort((x,y)=>x.n*y.d>y.n*x.d?-1:x.n*y.d<y.n*x.d?1:0);
const freeMax=zeroPacks[0].value;
// Suffix bound deliberately drops overlap constraints.
const suffix=[...Array(positive.length+1)].map(()=>Array(24).fill(Q(1n)));
for(let i=positive.length-1;i>=0;i--){
 const x=positive[i];
 for(let a=0;a<=7;a++)for(let b=0;b<=2;b++){
  const k=3*a+b;
  let w=suffix[i+1][k];
  if(x.a<=a&&x.b<=b){
   const take=mul(Q(x.n,x.d),suffix[i+1][3*(a-x.a)+b-x.b]);
   if(gt(take,w))w=take;
  }
  suffix[i][k]=w;
 }
}
const cap=Q(1232n,1000n);
let visits=0, checked=0;
function exceeds(value,suffixBound,freeBound) {
 return value[0]*suffixBound[0]*freeBound[0]*cap[1] >
        value[1]*suffixBound[1]*freeBound[1]*cap[0];
}
function search(i,mask,a,b,value) {
 visits++;
 if(!exceeds(value,suffix[i][3*a+b],freeMax))return;
 const free=zeroPacks.find(x=>(x.mask&mask)===0n);
 checked++;
 assert(!exceeds(value,Q(1n),free.value),'small cap exceeded');
 for(let j=i;j<positive.length;j++){
  if(!exceeds(value,suffix[j][3*a+b],freeMax))break;
  const x=positive[j];
  if(x.a<=a&&x.b<=b&&(mask&x.nodes)===0n){
   search(j+1,mask|x.nodes,a-x.a,b-x.b,mul(value,Q(x.n,x.d)));
  }
 }
}
search(0,0n,7,2,Q(1n));
const leaves=items.filter(x=>x.nodes===x.mask).length;
let endpoints=add(Q(128n,2n*P-1n),Q(BigInt(leaves),BigInt(B)));
for(let i=0n;i<=8n;i++)for(let j=0n;j<=2n;j++){
 let base=2n*3n**i*5n**j;
 while(base-1n<BigInt(B))base*=2n;
 endpoints=add(endpoints,Q(2n,base-1n));
}
const tail=mul(Q(BigInt(2*B-1),BigInt(B-1)),endpoints);
assert(gt(Q(1n),tail));
const upper=div(cap,sub(Q(1n),tail));
const fixedRatio=[...fixed].reduce((f,p)=>mul(f,Q(BigInt(p+1),BigInt(p))),
 [Q(2n**26n+1n,2n**26n),Q(3n**13n+1n,3n**13n),Q(626n,625n),Q(PP+1n,PP)].reduce(mul));
const lower=div(Q(2n),fixedRatio);
assert(gt(lower,upper));
const scaled=([n,d],up=false)=>String((n*10n**12n+(up?d-1n:0n))/d);
console.log(JSON.stringify({cutoff:B,fixedImports:[27,5,2,0],smallBudget:[7,2],closures:items.length,leaves,zeroPacks:zeroPacks.length,visits,checked,smallCap:cap.map(String),
 tailCeil12:scaled(tail,true),
 upperCeil12:scaled(upper,true),lowerFloor12:scaled(lower),gapFloor12:scaled(sub(lower,upper))},null,2));

