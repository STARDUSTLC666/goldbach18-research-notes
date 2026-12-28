const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const html=fs.readFileSync('Returns62.html','utf8');
const ids=Object.fromEntries([...html.matchAll(/id="(\w+)"/g)].map(x=>[x[1],{items:[],add(q){this.items.push(q)}}]));
const ctx={document:{getElementById:id=>ids[id]},Option:class{constructor(x,i){this.name=x;this.val=i}},clearInterval:()=>{},setInterval:(fn,t)=>fn,console,assert};
const js=html.split('<script>')[1].split('</script>')[0];
vm.runInNewContext(js+`
assert.equal(pick.items.length,15);
let visited=0;
for(let i=0;i<15;i++){
 pick.value=i;pick.onchange();
 assert.equal(t,marks[0]);
 const f=frames[t];
 $('start').onclick();assert.equal(t,0);assert.equal(frames[0].ones.size,9);
 $('step').onclick();assert.equal(t,1);$('back').onclick();assert.equal(t,0);
 $('go').onclick();timer();assert.equal(t,1);$('go').onclick();assert.equal(timer,null);
 for(let n=0;n<=12;n++){
   $('later').onclick();assert.equal(t,marks[n]);
   const g=frames[t];
   assert.equal(f.s,g.s);
   if(i<2){
     assert.equal(g.h,-8-2*n);assert.equal(g.ones.size,f.ones.size+2*n);
     assert.equal(g.s,'O');
     for(let j=0;j<2*n+5;j++)assert(g.ones.has(g.h+3+j));
     assert(!g.ones.has(g.h+8+2*n));
   }else{
     assert.equal(g.h-f.h,i===12?n:0-n);
     assert.equal(g.ones.size,f.ones.size);
   }
   assert.equal(($('tape').innerHTML.match(/class="cell/g)||[]).length,17);
   visited++;
 }
 $('prev').onclick();assert.equal(t,marks[11]);
 $('line').oninput({target:{value:0}});assert.equal(t,0);
}
console.log('page controls and return identities OK',visited)
`,ctx);
