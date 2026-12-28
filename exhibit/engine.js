/* Standalone two-symbol interpreter. No compiled runtime or network required. */
"use strict";
const Engine = (() => {
  const label = s => String.fromCharCode(65 + s);
  function decode(raw) {
    const rows = raw.split("_");
    if (!rows.length || rows.length > 26 || rows.some(r => r.length !== 6))
      throw Error("Malformed table");
    return rows.flatMap(r => [r.slice(0,3),r.slice(3)]).map(t => {
      if (t === "---") return null;
      if (!/^[01][LR][A-Z]$/.test(t) || t.charCodeAt(2) - 65 >= rows.length)
        throw Error("Malformed action");
      return {text:t, write:Number(t[0]), dir:t[1]==="R"?1:-1, state:t.charCodeAt(2)-65};
    });
  }
  function seed(p,q,warm=false) {
    const ones = new Set();
    if (p) for(let i=0;i<p+q+3-Number(warm);i++) if(i!==p+1) ones.add(i);
    return {s:p?11:0, x:0, ones, t:0};
  }
  const copy = u => ({...u,ones:new Set(u.ones)});
  const slot = u => u.s*2+Number(u.ones.has(u.x));
  const key = u => label(u.s)+Number(u.ones.has(u.x));
  const prime = n => {
    for(let d=2;d*d<=n;d++) if(n%d===0) return false;
    return n>=2;
  };
  function next(p,q,warm) {
    if (!p) return [2,2];
    if (p===1) return null;
    return prime(p)&&prime(q) ? (warm?[p+q-1,3]:[p+q,2]) : [p-1,q+1];
  }
  function tick(u,m) {
    const a=m[slot(u)];
    if (!a) return false;
    if (a.write) u.ones.add(u.x); else u.ones.delete(u.x);
    u.x+=a.dir;u.s=a.state;u.t++;
    return true;
  }
  function matches(u,goal) {
    if(u.s!==11 || u.ones.size!==goal.size) return false;
    for (const v of goal) if (!u.ones.has(v+u.x)) return false;
    return true;
  }
  // For random access keep one full snapshot per 1024 steps, then replay locally.
  function segment(m,p,q,{warm=false,limit=800000}={}) {
    const a=seed(p,q,warm), target=next(p,q,warm);
    const goal=target && seed(...target,warm).ones;
    const snapshots=[copy(a)];
    let reason="limit";
    for(;;) {
      if(a.t && target && (!warm || a.x===0) && matches(a,goal)) { reason="pair"; break; }
      if(!m[slot(a)]) { reason="halt";break; }
      if(a.t>=limit) break;
      tick(a,m);
      if(!(a.t%1024)) snapshots.push(copy(a));
    }
    function at(t) {
      if(!Number.isInteger(t)||t<0||t>a.t) throw Error("Frame out of range");
      const r=copy(snapshots[Math.floor(t/1024)]);
      while(r.t<t) if(!tick(r,m)) throw Error("Invalid snapshot");
      return r;
    }
    return {p,q,target,reason,length:a.t,at};
  }
  return {label,decode,key,slot,prime,next,segment,seed,tick};
})();
if (typeof module!=="undefined") module.exports=Engine;
