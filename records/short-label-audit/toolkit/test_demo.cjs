// Check the standalone page's engine, every alignment returned and example controls.
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const vm = require("node:vm");
const crypto = require("node:crypto");
const read = p => fs.readFileSync(path.join(__dirname,p),"utf8");
const page = read("demo.html");
const script = id => {
  const src = page.split('<script id="'+id+'">');
  assert.equal(src.length,2);
  return src[1].split('</script>')[0];
};
const test = String.raw`
"use strict";
for(let n=0;n<=1;n++){
  const book=books[n];
  const ref=expected[n];
  if (JSON.stringify(book)!==raw[n])throw Error("example changed");
  const d=hasher();
  let total=0,corrected=0;
  for(let k=5;k<=9;k++){
    for(let x=0;x<4**k;x++){
      const s=x.toString(4).padStart(k,"0");
      const v=solve(s,book);
      total++;
      if(v.index>=0){
        const rows=trace(s,book[v.index]);
        const decodeSide=i=>rows.map(row=>row[i]).filter(z=>z!=="–").join("");
        if(decodeSide(0)!==s||decodeSide(1)!==book[v.index]||
           rows.filter(([a,b])=>a!==b).length!==v.best||v.best>2||
           v.distances.filter(u=>u<=2).length!==1)
          throw Error("bad alignment for "+s);
        d.update(s+" "+v.index+" "+v.best+"\n");
        corrected++;
      }else d.update(s+" None None\n");
    }
  }
  if(total!==349184||total!==ref.checked||corrected!==ref.matched||
     d.digest("hex")!==ref.sha256)throw Error("decoder mismatch");
  report("PASS HTML engine",ref.file,total,"inputs",corrected,"matches");
}
`;
class Element {
  constructor(){this.children=[];this.style={};this.dataset={};this.handlers={};this.textContent="";}
  append(...x){this.children.push(...x);}
  replaceChildren(...x){this.children=x;}
  setAttribute(a,b){this[a]=b;}
  addEventListener(evt,handler){this.handlers[evt]=handler;}
  focus(){}
}
const nodes = Object.fromEntries(Array.from(page.matchAll(/ id="([^"]+)"/g),m=>[m[1],new Element()]));
nodes.received.value=page.match(/id="received".+?value="([^"]+)"/)[1];
const examples = Object.fromEntries(Array.from(page.matchAll(/data-example="([^"]+)"/g),
  m=>[m[1],Object.assign(new Element(),{dataset:{example:m[1]}})]));
const document={getElementById:key=>nodes[key],createElement:()=>new Element(),
  querySelectorAll:()=>Object.values(examples)};
const context=vm.createContext({
  hasher:()=>crypto.createHash("sha256"),report:console.log,document,
  raw:["published.json","second.json"].map(f=>JSON.stringify(JSON.parse(read(f)))),
  expected:read("verification.txt").split("\n").slice(0,2).map(s=>JSON.parse(s))
});
vm.runInContext(script("engine"),context);
vm.runInContext(script("interface"),context);
assert.equal(nodes.word.textContent,"0003332");
for(const n of [0,1]){
  nodes.book.selectedIndex=n;
  nodes.book.handlers.change();
  assert.equal(nodes.choices.children.length,20);
  const word=nodes.word.textContent;
  examples.one.handlers.click();
  assert.equal(nodes.word.textContent,word);
  examples.two.handlers.click();
  assert.equal(nodes.word.textContent,word);
  examples.far.handlers.click();
  assert.equal(nodes.word.textContent,"No match");
  examples.limit.handlers.click();
  assert.equal(nodes.warning.style.display,"block");
  assert.notEqual(nodes.word.textContent,word);
  nodes.choices.children[0].handlers.click();
  assert.equal(nodes.word.textContent,word);
  nodes.received.value="0003332 ";
  nodes.received.handlers.input();
  assert.equal(nodes.state.textContent,"Invalid symbol");
  assert.equal(nodes.word.textContent,"");
}
console.log("PASS both codebooks, actions, alignments, invalid input and three-edit warnings");
// Run the same local engine with lexical built-ins in the calculation loop.
const verify = vm.compileFunction(script("engine")+"\n"+test,
                                  ["expected", "raw", "hasher", "report"]);
verify(context.expected,context.raw,context.hasher,context.report);
