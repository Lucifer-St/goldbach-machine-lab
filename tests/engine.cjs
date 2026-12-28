// All exhibit segments, including the span boundaries used for random access.
const assert = require("node:assert/strict");
const e=require("../exhibit/engine.js"), raw=require("../data/machines.json");
const warm=require("../data/warm.json"), small=e.decode(raw.warm17);
let total=0, p=3, q=3;
for(const [start,x,y,end,k] of warm.spans){
  assert.deepEqual([total,p,q],[start,x,y]);
  const r=e.segment(small,p,q,{warm:true});
  total+=r.length;
  assert.equal(total,end);
  const u=r.at(r.length);
  if(k==="RC"){
    assert.equal(r.reason,"halt");
    assert.deepEqual([e.key(u),u.x,total],["M0",101,11508491]);
  } else {
    assert.equal(r.reason,"pair");
    [p,q]=r.target;
    assert.equal(u.x,0);
    assert.deepEqual(u.ones,e.seed(p,q,true).ones);
  }
}
assert.equal(total,warm.steps);
const m=e.decode(raw.asc19);
const z=e.segment(m,0,0);
assert.equal(z.length,43);
assert.equal(z.reason,"pair");
assert.equal(e.segment(m,7,3).length,301);
assert.equal(e.segment(m,43,47).length,106917);
for(let i=1;i<=25;i++) for(let j=2;j<=25;j++){
  const r=e.segment(m,i,j);
  assert.equal(r.reason,i===1?"halt":"pair");
  if(i===1)assert.equal(r.length,2);
  assert.equal(r.at(r.length).t,r.length);
}
assert.throws(()=>z.at(-1));
assert.throws(()=>z.at(44));
assert.throws(()=>e.decode("0RA0RB"));
console.log("Browser engine OK, 600 pairs, two extra checks, boot and all 115 spans.");
