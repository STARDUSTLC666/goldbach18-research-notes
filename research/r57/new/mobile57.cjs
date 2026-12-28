'use strict'
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const html=fs.readFileSync(path.join(__dirname,'../空带轨迹.html'),'utf8')
const code=html.split('<script>')[1].split('</script>')[0]
const ids=Object.fromEntries(Array.from(html.matchAll(/id="([a-zA-Z]+)"/g),r=>[r[1],{}]))
const document={getElementById:key=>{assert.ok(ids[key],key);return ids[key]}}
let callback=null
const sim=new Function('document','setInterval','clearInterval',code+
 '\nreturn {ranges,history57,pairAt,step:()=>t}')(document,f=>{callback=f;return 1},()=>{callback=null})
assert.equal(sim.step(),2510)
assert.equal(sim.history57.length,9201)
assert.equal(sim.history57[0].state,'F')
assert.equal(sim.history57[0].ones.size,0)
ids.rate.value='12'
for(const [i,[a,b,p,q]] of sim.ranges.entries()){
 ids.pick.value=String(i);ids.pick.onchange()
 assert.equal(sim.step(),a)
 ids.next.onclick();assert.equal(sim.step(),a+1)
 ids.prev.onclick();assert.equal(sim.step(),a)
 ids.end.onclick();assert.equal(sim.step(),b)
 ids.start.onclick();assert.equal(sim.step(),a)
 if(p){
  assert.ok(sim.pairAt(a,p,q));assert.ok(sim.pairAt(b,p+q,2))
  ids.mark.onclick();assert.equal(sim.step(),a+3)
  assert.equal(sim.history57[a+3].move,'0RH')
  ids.play.onclick();callback();assert.equal(sim.step(),a+4)
  ids.play.onclick();assert.equal(callback,null)
  ids.slide.oninput({target:{value:b-1}});ids.play.onclick();callback()
  assert.equal(sim.step(),b);assert.equal(callback,null)
  console.log(a,p,q,b,p+q,2)
 }
}
console.log('PASS: finite simulation and control logic, 0..9200')
