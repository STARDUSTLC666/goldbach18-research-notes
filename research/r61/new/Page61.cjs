// Exercise the in-page simulator and mobile controls without a network.
const fs=require("fs"),vm=require("vm"),assert=require("assert"),path=require("path");
const page=fs.readFileSync(path.join(__dirname,"../Masks61.html"),"utf8");
const proofs=fs.readFileSync(path.join(__dirname,"Patterns61.lean"),"utf8");
const table=[...proofs.matchAll(/\(\[([0-9,]+)\],([0-9]+)\)/g)].map(m=>[m[1].split(",").map(Number),Number(m[2])]);
const script=id=>page.split('<script id="'+id+'">')[1].split("</script>")[0];
const node=()=>({style:{},children:[],append(el){this.children.push(el)},replaceChildren(){this.children=[]}});
const el=new Map([...page.matchAll(/ id="(\w+)"/g)].map(m=>[m[1],node()]));
const get=id=>{assert(el.has(id));return el.get(id)};
let api=vm.runInNewContext(script("core")+"\n"+script("ui")+"\n;({data,trace})",{document:{getElementById:get,createElement:node}});
assert.equal(JSON.stringify(api.data),JSON.stringify(table));
assert.equal(table.length,89);
assert.equal(get("select").value,"25");
let steps=0;
for(let i=0;i<table.length;i++){
 const [r,n]=table[i];
 const path=api.trace(i), used=new Set();
 for(const {s,b,c} of path.slice(0,n)){
   assert(c>0);used.add(2*s+b);
 }
 assert.equal(used.size,r.filter(Boolean).length);
 assert.equal(path.length,n+1);steps+=n;
 get("select").value=String(i);get("select").onchange();
 assert.equal(get("rules").children.length,18);
 assert(get("back").disabled);
 get("next").onclick();assert.equal(get("slide").value,"1");
 get("end").onclick();assert(get("status").textContent.includes("C(27,2)"));assert(get("next").disabled);
 get("back").onclick();assert.equal(get("slide").value,String(n-1));
 get("slide").value="17";get("slide").oninput();assert(get("steps").textContent.includes("17 / "));
 get("home").onclick();assert.equal(get("slide").value,"0");
}
console.log(table.length,"certificates",steps,"transitions, first and last positions, slider and step controls checked");
