'use strict'
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const html=fs.readFileSync(path.join(__dirname,'../三种结局.html'),'utf8')
const code=html.split('<script>')[1].split('</script>')[0]
const ids=Object.fromEntries(Array.from(html.matchAll(/id="([A-Za-z]+)"/g),r=>[r[1],{}]))
const document={getElementById:key=>{assert.ok(ids[key],key);return ids[key]}}
ids.id.value="1"
let cb=null
const api=new Function("document","setInterval","clearInterval",code+
'\nreturn {layout,simulate,read:()=>({mode,group,cursor,run,wires}),pick}')(
 document,f=>{cb=f;return 1},()=>{cb=null})
assert.equal(api.read().cursor,326)
assert.equal(ids.hit.textContent,"C(10,2)")
ids.cont.onclick();cb();assert.equal(api.read().cursor,327);ids.cont.onclick();assert.equal(cb,null)
ids.range.oninput({target:{value:"12"}})
ids.next.onclick();assert.equal(api.read().cursor,13);ids.prev.onclick();assert.equal(api.read().cursor,12)
for(const i of [1,2,77,2017,5760]){
 ids.id.value=i;ids.id.onchange()
 for(let k=0;k<3;k++){
  ids.options.onclick({target:{closest:()=>({dataset:{mode:k}})}})
  const r=api.read();assert.equal(r.group,i);assert.equal(r.mode,k)
  ids.jumps.onclick({target:{closest:()=>({dataset:{time:32}})}})
  assert.equal(ids.hit.textContent,"C(2,2)")
  ids.last.onclick();assert.equal(api.read().cursor,[1160,2000,1520][k])
  assert.equal(ids.hit.textContent==="H(16)",k!==1)
  ids.reset.onclick();assert.equal(api.read().cursor,0)
 }
 ids.change.onclick();assert.notEqual(api.read().group,i)
}
const tables=new Set(), counts=[0,0,0], steps=[0,0,0]
for(let i=1;i<=5760;i++){
 let first
 for(let k=0;k<3;k++){
  const {w,v}=api.layout(i,k)
  if(!first)first=w
  else assert.deepEqual(w.flatMap((a,j)=>a!==first[j]?[j]:[]),[2*(v[6].charCodeAt(0)-65)+1])
  tables.add(w.join(''))
  const r=api.simulate(w,2000,false)
  assert.deepEqual(r.found[0],[32,'C(2,2)'])
  assert.equal(r.out,k!==1);assert.equal(r.stop,k!==1)
  assert.equal(r.t,[1160,2000,1520][k])
  counts[k]++;steps[k]+=r.t
 }
}
assert.equal(tables.size,17280)
console.log('Mobile controls OK. Unique labeled tables',tables.size)
console.log('t=1160 halt, 2000-step prefix, t=1520 halt',counts.join(' / '))
console.log('Steps simulated across all three classes',steps.reduce((a,b)=>a+b))
console.log('Finite checks only. The infinite case is proved in Split56 and TailRun56.')
