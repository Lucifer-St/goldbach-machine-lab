"use strict";
const el = id => document.getElementById(id);
const {decode,label,prime,key,slot,segment} = Engine;
const {machines,warm} = DATA;
const query = new URLSearchParams(location.search);
let en=query.get("lang")==="en"||(!query.has("lang")&&location.protocol!=="file:"), mode="asc", choice=[7,3], trace, machine, t=0, offset=0;
let playing=false, last=0, credit=0, raf=0, patch=23;
const canonical=decode(machines.asc19), small=decode(machines.warm17);
const tr=(zh,eng)=>en?eng:zh;
const fmt=n=>n.toLocaleString("en-US");
const words={
  short:["试一试 2k 定理","Try the 2k theorem"],
  proof:["证明与边界","Proofs & limits"],report:["技术报告 ↗","Report ↗"],
  title:["一台寻找哥德巴赫反例的机器","A machine looking for a Goldbach counterexample"],
  intro:["每个大于 2 的偶数，都能写成两个素数之和吗？","Can every even number above 2 be written as the sum of two primes?"],
  asc:["19 态机","19 states"],warm:["17 态失败现场","17-state failure"],edit:["改一条规则","Edit a rule"],
  right:["跳到 89 + 9","Jump to 89 + 9"],end:["跳到误停","Jump to halt"],
  slot:["读入","On"],undo:["还原原表","Restore"],next:["下一数对","Next pair"],reset:["↺ 重置","↺ Reset"],
  table:["查看转移表 ↗","Transition table ↗"],guide:["怎么看纸带？","Reading the tape"],
  seek:["拖动查看任一步","Seek to a step"],back:["上一步","Step back"],fwd:["单步前进","Step forward"],
  speed:["速度，1× 为每秒 6 步","Speed, 1× is 6 steps per second"],
  sample:["选择起点","Starting point"],new:["替换动作","New action"],close:["关闭","Close"]
};
const say=k=>tr(...words[k]);
const txt=(id,s)=>{el(id).textContent=s};
const btn=(id,fn)=>el(id).addEventListener("click",fn);
function options(node,items) {
  node.replaceChildren(...items.map(([value,text]) => new Option(text,value)));
}
function inputs() {
  let cases=[[7,3],[0,0],[2,2],[4,2],[3,3],[7,9],[5,7],[1,9],[43,47]];
  if(!cases.find(a=>String(a)===String(choice))) cases.push(choice);
  if(mode==="warm") cases=warm.spans.map(v=>v.slice(1,3));
  options(el("sample"),cases.map(([p,q])=>[[p,q],p?p+" + "+q+" = "+(p+q):tr("A · 空带启动","A · Blank tape")]));
  el("sample").value=String(choice);
}
function language(){
  document.documentElement.lang=en?"en":"zh-CN";
  document.title=say("title")+" · Goldbach Machine Lab";
  document.querySelectorAll("[data-i]").forEach(e=>e.textContent=say(e.dataset.i));
  for(const id of ["seek","back","fwd","sample","new","speed","close"]) {
    el(id).title=say(id);el(id).setAttribute("aria-label",say(id));
  }
  txt("lang",en?"中文":"EN");
  document.querySelector("nav a").href=en?"report/Goldbach-Machine-Lab.pdf":"report/Goldbach-Machine-Lab-ZH.pdf";inputs();
}
function updatePatch() {
  patch=Number(el("slot").value);
  const a=canonical[patch]?.text??"---";
  txt("old",a);
  el("new").value=a;
}
function reload(){
  machine=mode==="warm"?small:canonical.slice();
  if(mode==="edit") {
    const v=el("new").value;
    machine[patch]=v==="---"?null:{text:v,write:+v[0],dir:v[1]==="R"?1:-1,state:v.charCodeAt(2)-65};
  }
  trace=segment(machine,...choice,{warm:mode==="warm",limit:mode==="edit"?16000:800000});
  if(mode==="warm") {
    const r=warm.spans.find(x=>x[0]===offset);
    if(!r || trace.length!==r[3]-r[0] || trace.reason!==(r[4]==="RC"?"halt":"pair"))
      throw Error("Trace does not match the verified regression");
  }
}
const maxStep=()=>mode==="warm"?warm.steps:trace.length;
function go(n){
  t=Math.min(maxStep(),Math.max(0,n));
  if(mode==="warm"){
    const v=warm.spans.find(r=>r[3]>t)||warm.spans.at(-1);
    if(offset!==v[0]) {
      offset=v[0];choice=v.slice(1,3);
      el("sample").value=String(choice);reload();
    }
  }
  render();
}
function start(){
  stop(); offset=t=0;
  el("patch").hidden=mode!=="edit";el("jumps").hidden=mode!=="warm";
  for(const id of ["asc","warm","edit"]) el(id).setAttribute("aria-pressed",id===mode);
  inputs();reload();render();
}
function draw(u,pair){
  const width=el("tape").clientWidth;
  const n=width>=820?19:width>=295?15:13;
  const span=pair?pair[0]+pair[1]+3-Number(mode==="warm"):0;
  const start=span && span<=n ? u.x-Math.floor((n-span)/2):u.x-Math.floor(n/2);
  let out='<div class="tapeGrid" style="grid-template-columns:repeat('+n+',1fr)">';
  const bits=[];
  for(let i=0;i<n;i++){
    const x=start+i, active=x===u.x;
    const bit=Number(u.ones.has(x));bits.push(bit);
    out+='<div class="cell'+(active?' active':'')+(i===n-1?' last':'')+'"><span class="coord">'+x+'</span>'+bit+
       (active?'<span class="head">'+label(u.s)+'</span>':'')+'</div>';
  }
  if(span){
    const left=u.x-start;
    for(const [i,k,name] of [[left,pair[0]+1,'p = '+pair[0]],[left+pair[0]+2,span-pair[0]-2,'q = '+pair[1]]]){
      const a=Math.max(0,i),b=Math.min(n,i+k);
      if(b-a<2)continue;
      out+='<span class="bracket" style="left:'+100*a/n+'%;width:'+100*(b-a)/n+'%">'+name+(b<i+k?' …':'')+'</span>';
    }
  }
  el("tape").innerHTML=out+'</div>';
  el("tape").setAttribute("aria-label",tr("读头","Head")+" "+key(u)+" @ "+u.x+" · "+bits.join(""));
}
function explain(done) {
  const [p,q]=choice, target=trace.target;
  const pair=p?p+" + "+q:tr("空带","Blank");
  let question,answer,detail,dest=target?target.join(" + "):tr("输出","Output");
  if(mode==="warm"){
    const final=offset===warm.spans.at(-1)[0];
    question=final?tr("停在 98，猜想错了吗？","Does a halt at 98 disprove Goldbach?"):
                   tr("为什么短测试会漏掉错误？","Why does a short test miss the fault?");
    answer=final?tr("98 = 79 + 19。机器在检查 89 + 9 时误停，9 是这条轨迹上首次需要处理的右侧合数。","98 = 79 + 19. The machine stops on 89 + 9. Here 9 is the first composite on the right after a prime on the left."):
      tr("从预写的 3 + 3 出发，机器通过了 46 次双素和 68 次左合数检查。第 115 段才会暴露错误。","Starting at a prewritten 3 + 3, it passes 46 prime pairs and 68 composite-left cases. The first failure occurs in segment 115.");
    detail=tr("这张表的右块有 q 个 1。总步数从预写带起算，误停在第 11,508,491 步。","The right block uses q ones. The 11,508,491 steps start on a preloaded tape.");
    if(final) dest=tr("误停","False halt");
  } else if(mode==="edit"){
    const changed=(machine[patch]?.text??"---")!==(canonical[patch]?.text??"---");
    question=changed?tr("改动会破坏这次运行吗？","What changes on this input?"):tr("选择一个新动作","Choose a replacement");
    const outcome=trace.reason==="limit"?tr("16,000 步内未到目标，结论未知","Undecided at 16,000 steps"):
       trace.reason==="halt"?tr("在第 "+fmt(trace.length)+" 步停机","Halts after "+fmt(trace.length)+" steps"):
       tr("在第 "+fmt(trace.length)+" 步抵达目标","Reaches the target in "+fmt(trace.length)+" steps");
    answer=outcome+tr("。这只说明当前输入的表现。",". This is one input only.");
    detail=tr("尝试把 L1 改为 ---，它会在读到第一个 1 时停机。改表后原证明不再适用。","Try L1 → --- to halt on the first 1. Changing the table invalidates the original proof.");
    if(trace.reason!=="pair")dest=trace.reason==="halt"?tr("停机","Halt"):tr("未知","Unknown");
  } else if(!p){
    question=tr("一张全白的纸带能做什么？","How does the search start?");
    answer=tr("从状态 A 起步，43 步后写好第一组数 2 + 2。接下来它会检验 4、6、8……","State A sets up 2 + 2 in 43 steps. The search tests 4, 6, 8 and so on.");
    detail=tr("这个起点才对应空带停机定理。其他选项允许直接观察一个数对。","This start matches the blank-tape theorem. Other options isolate one pair.");
  } else if(p===1) {
    question=tr("左边减到 1 会怎样？","What if the left side reaches 1?");
    answer=tr("这张带是手动预写的。机器用两步到达 B0 并停机，不能由此推断 "+(q+1)+" 是反例。","This is a deliberately preloaded tape. B0 halts after two steps. The run says nothing about a counterexample at "+(q+1)+".");
    detail=tr("只有从空带完整运行，输出才有反例的含义。","Only the full run from blank carries the counterexample guarantee.");
  } else {
    question=tr("为什么检查 "+pair+"？","Why check "+pair+"?");
    const both=prime(p)&&prime(q), bad=prime(p)?q:p;
    answer=both?tr(p+" 和 "+q+" 都是素数，已经为 "+(p+q)+" 找到分解。机器转去检查下一个偶数 "+(p+q+2)+"。",
      "Both terms are prime, so "+(p+q)+" is settled. The machine moves to the next even number, "+(p+q+2)+"."):
      tr(bad+" 是合数。左边减 1，右边加 1，继续为 "+(p+q)+" 寻找两个素数。",
         bad+" is composite. Move one unit from left to right to keep testing "+(p+q)+".");
    detail=tr("每块比它表示的数多一个 1。红色读头每步改写一格，再向左或向右移动。","Each block has one extra 1. The red head writes one cell and moves left or right.");
  }
  if(trace.reason==="limit" && mode==="asc")detail=tr("展示已到模拟步数上限。","Exhibit step cap reached.");
  txt("question",question);txt("answer",answer);txt("detail",detail);
  el("formula").innerHTML=pair+" → <em>"+dest+"</em>";
  const status=mode==="edit"?tr("改表实验 · 有限模拟","Rule experiment · bounded"):
               mode==="warm"?tr("预写带 · 逐步回放","Preloaded · replay"):
               tr("原表 · Lean 4 证明见「证明与边界」","Original table · see Lean 4 proofs");
  txt("status",status+(done?tr(" · 本段结束"," · End of segment"):""));
}
function render(){
  const local=t-offset, u=trace.at(local), m=maxStep(), done=t===m;
  const atPair=local===0&&choice[0]?choice:done&&trace.reason==="pair"?trace.target:null;
  draw(u,atPair);
  txt("counter",en?"Step "+fmt(t):"第 "+fmt(t)+" 步");
  txt("action",key(u)+" → "+(machine[slot(u)]?.text??tr("停机","HALT")));
  txt("run",playing?tr("Ⅱ 暂停","Ⅱ Pause"):done?tr("↺ 重播","↺ Replay"):tr("▶ 运行","▶ Run"));
  el("seek").max=m;el("seek").value=t;el("seek").disabled=m===0;
  el("seek").style.setProperty("--pos",(m?t/m*100:0)+"%");
  el("fwd").disabled=done;el("back").disabled=!t;el("run").disabled=!m;
  el("pair").disabled=mode==="warm"?done:done&&(trace.reason!=="pair"||trace.target[0]+trace.target[1]>100);
  txt("pair",mode!=="warm"&&trace.reason!=="pair"?tr("到末步","To end"):say("next"));
  explain(done);
}
function stop(){playing=false;cancelAnimationFrame(raf)}
function play(now){
  credit+=(now-last)*Number(el("speed").value)/1000;last=now;
  if(credit>=1){
    const n=t+Math.floor(credit); credit%=1;
    if(n>=maxStep()) stop();
    go(n);
  }
  if(playing)raf=requestAnimationFrame(play);
}
btn("run",()=>{
  if(playing){stop();render();return}
  if(t===maxStep())go(0);
  playing=true;last=performance.now();credit=0;render();raf=requestAnimationFrame(play);
});
function seek(n){stop();go(n)}
btn("fwd",()=>seek(t+1));btn("back",()=>seek(t-1));btn("reset",()=>seek(0));
btn("right",()=>seek(warm.spans.at(-1)[0]));btn("end",()=>seek(warm.steps));
el("seek").oninput=e=>seek(+e.target.value);
btn("pair",()=>{
  if(t<maxStep()){seek(offset+trace.length);return}
  if(trace.reason==="pair"){choice=trace.target; start()}
});
for(const id of ["asc","warm","edit"])btn(id,()=>{
  mode=id; choice=mode==="warm"?[3,3]:[7,3];
  if(mode==="edit"){el("slot").value=23;updatePatch();el("new").value="1RC"}
  start();
});
el("sample").onchange=e=>{
  if(mode==="warm")seek(warm.spans[e.target.selectedIndex][0]);
  else {choice=e.target.value.split(",").map(Number);start()}
};
options(el("slot"),canonical.map((a,i)=>[i,label(i>>1)+(i&1)]));
const actions=["---"];
for(let i=0;i<19;i++)for(const d of ["L","R"])for(const b of [0,1])actions.push(b+d+label(i));
options(el("new"),actions.map(a=>[a,a]));
el("slot").onchange=()=>{updatePatch();start()};
el("new").onchange=start;btn("undo",()=>{updatePatch();start()});
btn("lang",()=>{en=!en;language();render()});
window.addEventListener("resize",render);
function modal(title,html){
  stop();render();txt("dialogTitle",title);
  el("body").innerHTML=html;el("modal").showModal();el("modal").scrollTop=0;
}
btn("close",()=>el("modal").close());
btn("guide",()=>modal(say("guide"),tr(
  "<p>机器只能看见读头下的一格。L1 → 0RC 表示在状态 L 读到 1，写下 0，向右移动一格，变成状态 C。--- 代表没有动作，机器就此停下。</p><p>19 态机用 8 个 1 表示 7，用 4 个 1 表示 3，中间空一格。蓝括号只在数对边界出现。长纸带会跟随读头移动，坐标在每段起点以读头为 0。</p><p>先点单步观察第一格变化。点「下一数对」跳到本段终点，再点一次进入下一段。滑杆可回看本段。17 态页可拖动整条轨迹。速度 1× 为每秒 6 步。</p>",
  "<p>The machine sees one cell at a time. L1 → 0RC means read 1 in state L, write 0, move right and enter state C. A dash triple means halt without a move.</p><p>Eight ones encode 7 and four encode 3, with one gap. Brackets appear only at pair boundaries. Each segment uses its starting head as coordinate zero. Long tapes scroll.</p><p>Step once to see the first write. Next pair skips to the end of a segment. Press it again to begin the next one. Scrub a segment or the entire 17-state replay. Speed 1× is six steps per second.</p>")));
btn("proof",()=>modal(say("proof"),tr(
  "<p><b>19 态 · 空带定理</b></p><p>从状态 A 的空带出发，机器停机当且仅当存在哥德巴赫反例。若它在第 t 步停机，输出的是最小反例 n，且 t ≥ 6n + 25。我们仍然不知道它会不会停机。</p><p><b>18 态 · 局部排除</b></p><p>另一张表固定入口 L 和 33 格后，改 Q0、C0、L0 的全部 389,017 种办法都无法满足数对规则。换其他格或换算法仍可能成功。</p><p><b>17 态 · 两个不同实验</b></p><p>这里展示的机器从预写带误停。另一个实验要求逐步复刻公开 18 态机的写入和移动，同时预留停机格。17 态能复刻前 1,025 步，不能复刻前 1,026 步。后者用独立程序检查，没有排除其他轨迹。</p>",
  "<p><b>19 states · Blank tape</b></p><p>From A on a blank tape, the machine halts exactly if there is a Goldbach counterexample. A halt at time t prints the least one n, with t ≥ 6n + 25. Whether it halts remains open.</p><p><b>18 states · Local obstruction</b></p><p>On a different table with L and 33 entries fixed, none of the 389,017 settings of Q0, C0 and L0 realizes the pair rules. Other tables remain possible.</p><p><b>17 states · Distinct experiments</b></p><p>This exhibit shows a false halt from a preloaded tape. Separately, 17 states with a reserved halt can copy the first 1,025 write/move events of a published 18-state run but cannot copy 1,026. The latter is checked by a program and leaves all other traces open.</p>")+
  '<p><a href="formal/Goldbach19.lean">Goldbach19.lean</a> · <a href="formal/LC18PivotSeal.lean">LC18PivotSeal.lean</a> · <a href="transfer/README.md">Trace checker</a></p>'));
btn("table",()=>{
  const current=slot(trace.at(t-offset));
  const cell=i=>'<td class="'+(i===current?'active':'')+'">'+(machine[i]?.text??"---")+'</td>';
  let rows="";
  for(let i=0;i<machine.length;i+=2)rows+="<tr><th>"+label(i/2)+"</th>"+cell(i)+cell(i+1)+"</tr>";
  modal(tr("转移表","Transition table"),"<p>"+tr("高亮格是读头将执行的动作。--- 表示停机。","The highlighted entry is next. --- denotes halt.")+"</p><table><thead><tr><th>"+tr("状态","State")+"</th><th>0</th><th>1</th></tr></thead><tbody>"+rows+"</tbody></table>");
});
btn("short",()=>{
  modal(say("short"),'<p>'+tr("一台 k 态机器有 2k 格。试着把滑杆拖到最后一步，观察还能不能留下一格用来停机。","A k-state machine has 2k cells. Drag to the last move to see whether a halt cell can be reserved.")+
   '</p><div class="bound"><label>k = <select id="rows"></select></label><input id="moves" type="range" min="0" aria-label="'+tr("已执行步数","Moves executed")+'"><output id="used"></output></div>'+
   '<div id="boxes"></div><p id="conclusion" aria-live="polite"></p><p>'+
   tr("这张表循环使用所有状态。前 k 步读 0，后 k 步读 1。每段的最后一个动作在该段内只出现一次，所以任何复现都不能在同一段重复使用状态。","This table cycles through all states. It reads k zeros and then k ones. Each block ends with an action unique in that block, so no realization can repeat a state within the block.")+'</p><a href="formal/Sharp.lean">Sharp.earliest ↗</a>');
  options(el("rows"),Array.from({length:8},(_,i)=>[i+2,i+2]));
  el("rows").value=4;
  function show(){
    const k=Number(el("rows").value), n=Number(el("moves").value);
    const step=(b,i)=> (b?(i===k-1?"0R":i===k-2?"1R":"1L"):(i===k-1?"1L":"1R"))+label((i+1)%k);
    let r="";
    for(let i=0;i<k;i++) {
      const x=b=>'<td class="'+(i+b*k<n?"filled":"unused")+'">'+(i+b*k<n?step(b,i):"·")+'</td>';
      r+="<tr><th>"+label(i)+"</th>"+x(0)+x(1)+"</tr>";
    }
    el("boxes").innerHTML='<table><tr><th>'+tr("状态","State")+'</th><th>0</th><th>1</th></tr>'+r+'</table>';
    txt("used",n+" / "+(2*k));
    txt("conclusion",n<2*k?tr("本例还有 "+(2*k-n)+" 格没用。任选一格停机，都能保留已走的这段。",(2*k-n)+" cells are still unused. Any one can be a halt without changing the prefix."):
        tr("两列都已用满。复刻这 "+n+" 步并保留停机格，最少需要 "+(k+1)+" 个状态。","Both columns are full. Matching "+n+" moves with a halt cell requires at least "+(k+1)+" states."));
  }
  el("rows").onchange=()=>{el("moves").max=2*Number(el("rows").value);el("moves").value=+el("moves").max-1;show()};
  el("moves").oninput=show;el("rows").onchange();
});
language();start();
if(query.get("case")==="halt"){
  mode="warm";choice=[3,3];start();seek(warm.steps);
}
if(location.protocol==="https:"){
  const home=document.createElement("a");
  home.href="https://github.com/Lucifer-St/goldbach-machine-lab";
  home.textContent="GitHub ↗";
  el("lang").before(home);
}
