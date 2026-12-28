// Exercise the offline display's actual transition and counter code.
const fs=require("fs"), path=require("path"), vm=require("vm"), assert=require("assert");
const page=fs.readFileSync(path.join(__dirname,"../Cell59.html"),"utf8");
const script=id=>page.split('<script id="'+id+'">')[1].split("</script>")[0];
new vm.Script(script("ui"));
const {trace,rules}=vm.runInNewContext(script("core")+"\n;({trace,rules})");
console.log(rules.join(" "));
for(let x=0;x<=16;x++){
 const {bits,end,count,log,latest}=trace(x);
 const reset=log[latest][0];
 assert(reset>0&&end>reset);
 assert.equal(Array.from(bits.slice(reset-5,reset+1)).join(""),"111110");
 const digest=require("crypto").createHash("sha256").update(bits).digest("hex");
 console.log(x,end,reset,count,log.length,digest);
}

// A small DOM substitute checks the event handlers without a browser.
const items=new Map();
function node(){
 return {children:[],classList:{toggle(){}},
 append(b){this.children.push(b)},replaceChildren(){this.children=[]}};
}
for(const m of page.matchAll(/ id="([^"]+)"/g))items.set(m[1],node());
const get=id=>{assert(items.has(id),id);return items.get(id)};
const ui={document:{getElementById:get,createElement:node}};
vm.runInNewContext(script("core")+"\n"+script("ui"),ui);
assert.equal(get("count").textContent,"5 / 14");
assert.equal(get("tag").textContent,"清零");
get("back").onclick();get("forward").onclick();
assert.equal(get("t").textContent,"t = 68,915");
for(const x of [0,3,16,1,12]){
 get("cell").onchange({target:{value:String(x)}});
 assert.equal(get("prev").disabled,x===0);
 assert.equal(get("next").disabled,x===16);
 const b=get("pulses").children;
 for(const elt of b)elt.onclick();
 assert.equal(get("tag").textContent,"规定读出");
 assert(get("forward").disabled);
 get("selectEvent").onchange({target:{value:String(b[0].value)}});
 assert.equal(get("tag").textContent,"清零");
}
get("prev").onclick();assert.equal(get("x").textContent,"x = 11");
get("next").onclick();assert.equal(get("x").textContent,"x = 12");
