// Optional offline smoke test for the finite demonstration. Node 18+.
// No JavaScript output or checks are used as premises in Lean.
const fs = require('node:fs'), vm = require('node:vm');
const assert = require('node:assert/strict');
const html = fs.readFileSync('compare.html','utf8');
const program = html.split('<script>')[1].split('</script>')[0];
const elements = {round:{value:1}};
const buttons = [0,2,7862,104625].map(n => ({
  dataset:{n:String(n)}, setAttribute(k,v){this[k]=v;}
}));
const document = {
  getElementById:id=>elements[id]??={},
  querySelectorAll:()=>buttons
};
const {table,compare,update} = vm.runInNewContext(program+'\n;({table,compare,update})',{document});
assert.equal(fs.readFileSync('label.txt','utf8').trim(),table);
for (let n=0;n<3;n++) {
  elements.round.value=n;
  for (const [d,q] of [[0,1],[2,6],[7862,4],[104625,1],[193525,null],[149575,null],[193470,null],[7733,1]]) {
    update(d);
    const [a,b]=compare(n,d);
    assert.equal(b.time-a.time,193526);
    assert.equal(b.weight-a.weight,56);
    assert.equal(b.head-a.head,58);
    if (q!==null) assert.equal(a.state,q);
    assert.equal(a.state,b.state);
    if (d===0) {
      assert.equal(a.weight,4+56*n);
      assert.equal(a.head,4+58*n);
      assert.equal(a.cells.indexOf(1)-256,-6-58*n);
    }
    if (n>0) assert.equal(a.local,b.local);
    assert.ok(elements.first.innerHTML.includes('状态 '+a.state));
    assert.ok(elements.next.innerHTML.includes('状态 '+b.state));
  }
}
for (const b of buttons) {
  b.onclick();
  assert.equal(b['aria-pressed'],'true');
  assert.equal(+elements.offset.value,+b.dataset.n);
}
console.log('Gap-J demo: 24 phase pairs and four preset controls passed.');

