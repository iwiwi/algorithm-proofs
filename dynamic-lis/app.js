'use strict'
const $=id=>document.getElementById(id)
const graph=$('graph'),chain=$('chain'),reduce=matchMedia('(prefers-reduced-motion: reduce)')
let states=LIS.timeline(), pos=0, shown=0, live=states[0], manual=false
let playing=false, motion=null, raf=0, stamp=0, wait=0, detail=false, half=0
let hover=-1, selected=0, drag=null, layout, last=null
const alphabet='ABC'
function surface(c){
  const {width:w,height:h}=c.getBoundingClientRect(),d=Math.max(1,Math.min(3,devicePixelRatio))
  const x=Math.round(w*d),y=Math.round(h*d)
  if(c.width!==x||c.height!==y){c.width=x;c.height=y}
  const g=c.getContext('2d')
  g.setTransform(x/w,0,0,y/h,0,0)
  g.clearRect(0,0,w,h)
  return {g,w,h}
}
function numberList(a){return a.map(x=>x.v).join(', ')}
function announce(s){$('status').textContent=s}
function wordFor(e){
  if(!e)return ''
  return e.type==='insert'?'Insert '+e.v:e.type==='delete'?'Delete '+e.old:e.old+' → '+e.v
}
function draw(){
  const f=drag?.preview?Scene.frame(drag.preview,drag.preview):
    motion?Scene.frame(states[pos-1],states[pos],motion.u):Scene.frame(states[pos],states[pos])
  const s=f.s
  if(last!==s){
    last=live=s
    shown=motion&&!f.after?pos-1:pos
    half=0;selected=Math.min(selected,Math.max(0,s.a.length-1))
    $('length').textContent=s.len
    const statement=s.path.map(x=>x.v).join(' < ')||'Empty'
    chain.setAttribute('aria-label','One longest path. '+statement)
    graph.setAttribute('aria-description','Values in order. '+numberList(s.a)+'. Length '+s.len+'.')
    const msg=['Skip points to keep climbing.','The longer path takes a different route.',
      'The two 5s cannot both count.','Same length, different path.',
      'Now 5 fits between 4 and 6.','One edit changes the length by at most 1.']
    const e=s.edit
    const result=!e?'Move from left to right.':manual||drag?.preview?
      'Position '+(e.i+1)+' · Length '+(drag?.preview?states[pos].len:states[shown-1]?.len)+' → '+s.len:msg[shown]
    $('event').innerHTML=e?'<b>'+wordFor(e)+'</b>'+result:
      manual?'<b>Your sequence</b>Replay your edits or reset the example.':'<b>Play the example</b>Watch one insertion reroute the path.'
    if(!drag)announce((e?wordFor(e)+'. ':'')+'Length '+s.len+'. '+statement)
    controls()
    if(detail)repair()
  }
  if(detail){
    const pass=s.passes[half]
    const k=pass&&f.after&&f.wave<1 ? pass.k+Math.floor(f.wave*(3-pass.k)) : -1
    for(const row of $('rows').rows)row.classList.toggle('passing',row.sectionRowIndex===k)
  }
  const main=surface(graph)
  layout=Scene.plot(main.g,f,{w:main.w,h:main.h,blocks:detail,echo:true,
    focus:drag?drag.i:hover!==-1?hover:graph.matches(':focus-visible')?selected:-1})
  const row=surface(chain)
  Scene.chain(row.g,s,row.w,row.h,f.after&&f.wave<1?f.wave:null)
}
function controls(){
  const end=states.length-1
  $('prev').disabled=pos===0
  $('next').disabled=pos===end&&!motion
  $('playIcon').hidden=playing;$('pauseIcon').hidden=!playing
  const action=playing?'Pause':shown===end?'Replay':'Play'
  $('play').setAttribute('aria-label',action)
  $('play').title=action+' (Space)'
  $('step').textContent='Edit '+shown+' / '+end
  $('seek').max=end;$('seek').value=shown
  $('ticks').style.setProperty('--pct',shown/end*100+'%')
  $('ticks').innerHTML=end>30?'':Array.from({length:end+1},(_,i)=>
    '<i style="left:'+i/end*100+'%" class="'+(i<=shown?'past':'')+'"></i>').join('')
}
function repair(){
  const s=live,p=s.passes[half]
  $('halves').hidden=s.passes.length!==2
  $('delPass').setAttribute('aria-pressed',half===0)
  $('insPass').setAttribute('aria-pressed',half===1)
  const names=p?['Before','Bridge','After']:['Block values','Frontier','Size']
  $('columns').innerHTML='<tr><th><span class="long">Block</span></th>'+names.map(x=>'<th>'+x+'</th>').join('')+'</tr>'
  const set=(a,common,style)=>a.length?a.map(v=>'<i class="'+
    (common&&!common.includes(v)?style:'')+'">'+v+'</i>').join(''):'∅'
  const change=(key,k)=>p[key][k].find(x=>!p.bridge[k].includes(x))
  $('rows').innerHTML=s.blocks.map((b,k)=>{
    let cells=p?[set(p.before[k],p.bridge[k],'minus'),set(p.bridge[k]),set(p.after[k],p.bridge[k],'plus')]:
      [set(b.map(x=>x.v)),set(s.f[k]),s.f[k].length]
    return '<tr><td>'+alphabet[k]+(p?.k===k?'<span class="long"> · rebuilt</span>':'')+
      '</td>'+cells.map(x=>'<td>'+x+'</td>').join('')+'</tr>'
  }).join('')
  $('why').textContent=p?'Why a bridge?':'How it works'
  if(!p){
    $('explain').textContent='Each block passes on the smallest possible last value for each length. The final size gives the LIS length.'
    $('desc').innerHTML='Step forward to see a change pass through all three blocks. <b>Frontiers can combine different paths.</b>'
    return
  }
  const flow=(key,prefix,style)=>{
    const extras=p.blocks.slice(p.k).map((_,i)=>change(key,i+p.k))
    if(extras[0]==null)return ''
    const i=extras.indexOf(undefined)
    const values=i<0?extras:extras.slice(0,i).concat('∅')
    return '<b class="'+style+'">'+prefix+' '+values.join(' → ')+'</b>'
  }
  const flows=[flow('before','Remove','removed'),flow('after','Add','')].filter(Boolean)
  const op=s.passes.length===2?(p.add?'Insert ':'Delete ')+p.x.v+'. ':''
  $('explain').textContent=op+'Rebuild '+alphabet[p.k]+'. Each pass changes at most one tail per unchanged block.'
  const note=s.passes.length===2&&half===0?'Intermediate state after deletion.':
    !manual&&s===states[1]?'The frontier lists 9 before 11. The input has 11 first.':
    'The final frontier has '+s.len+' '+(s.len===1?'entry.':'entries.')
  $('desc').innerHTML=(flows.length?flows.join(' &nbsp; · &nbsp; ')+'. ':'No frontier changes. ')+note
}
function mode(on){
  detail=on
  document.body.classList.toggle('detail',on)
  $('repair').hidden=!on
  $('hint').textContent=on?'Simulation · Three blocks, rescanned for clarity.':'Drag a point up or down, or tap to edit.'
  $('path').setAttribute('aria-pressed',!on);$('blocks').setAttribute('aria-pressed',on)
  if(on)repair()
  draw()
}
function stop(){
  playing=false;cancelAnimationFrame(raf);raf=0;stamp=0;controls()
}
function schedule(){
  if(!raf){stamp=performance.now();raf=requestAnimationFrame(tick)}
}
function tick(now){
  raf=0
  const dt=Math.min(70,Math.max(0,now-stamp));stamp=now
  if(motion){
    motion.u=reduce.matches?1:Math.min(1,motion.u+dt/motion.ms)
    if(motion.u===1){motion=null;wait=detail?2850:1550}
    draw()
    if(!motion)controls()
  }else if(playing){
    const was=wait
    wait-=dt
    if(detail&&was>1425&&wait<=1425&&live.passes.length===2&&half===0){half=1;repair()}
    if(wait<=0){
      if(pos===states.length-1){stop();return}
      pos++;motion={u:0,ms:detail?1900:1540};controls()
    }
  }
  if(playing||motion)raf=requestAnimationFrame(tick)
}
function jump(n){
  stop();motion=null;wait=0;pos=Math.max(0,Math.min(n,states.length-1));hover=-1
  draw();controls()
}
function step(d){
  if(d<0){jump(shown-1);return}
  if(motion&&shown<pos){jump(pos);return}
  if(motion)jump(shown)
  if(pos>=states.length-1)return
  stop();pos++;hover=-1
  if(reduce.matches){draw();controls();return}
  motion={u:0,ms:835};controls();schedule()
}
function toggle(){
  if(playing){stop();return}
  if(!motion&&pos===states.length-1)jump(0)
  playing=true;hover=-1;controls();schedule()
}
function replay(){jump(0);toggle()}
function commit(e,animate=true){
  jump(shown)
  const state=LIS.apply(states[pos],e)
  states.length=pos+1;states.push(state);manual=true
  if(animate)step(1);else jump(pos+1)
}
function focusPoint(i){
  selected=Math.max(0,Math.min(live.a.length-1,i))
  hover=-1;draw()
  if(live.a.length)announce('Position '+(selected+1)+'. Value '+live.a[selected].v+'. Length '+live.len+'.')
}
$('play').onclick=toggle;$('replay').onclick=replay
$('prev').onclick=()=>step(-1);$('next').onclick=()=>step(1)
$('seek').oninput=()=>jump(+$('seek').value)
$('reset').onclick=()=>{states=LIS.timeline();manual=false;selected=0;jump(0)}
$('blocks').onclick=()=>mode(true);$('path').onclick=()=>mode(false)
$('delPass').onclick=()=>{stop();half=0;repair()}
$('insPass').onclick=()=>{stop();half=1;repair()}
function info(){
  stop();$('basics').hidden=detail;$('inside').hidden=!detail
  $('guideTitle').textContent=detail?'Why use a bridge?':'How it works'
  $('guide').showModal();$('guide').scrollTop=0
}
$('info').onclick=info;$('why').onclick=info
for(const btn of document.querySelectorAll('.close'))btn.onclick=()=>btn.closest('dialog').close()
const action=$('type'),place=$('position'),key=$('value')
function options(n){return Array.from({length:n},(_,i)=>'<option>'+(i+1)+'</option>').join('')}
key.innerHTML=options(LIS.maxKey)
function editHelp(){
  const ins=action.value==='insert',del=action.value==='delete',i=+place.value-1,v=+key.value
  const current=live.a[i]?.v
  key.disabled=del
  $('apply').disabled=!ins&&!del&&current===v
  const values=live.a.map(x=>x.v)
  if(ins)values.splice(i,0,'+')
  $('word').innerHTML=values.map((x,j)=>'<span class="'+(j===i?'current':'')+'">'+x+'</span>').join('')
  $('editHelp').textContent=ins?(current===undefined?'Append '+v+' at the end.':'Insert '+v+' before '+current+' at position '+(i+1)+'.'):
    del?'Remove '+current+' at position '+(i+1)+'.':current===v?'Choose a new value.':'Change '+current+' to '+v+' at position '+(i+1)+'.'
}
function editOptions(i){
  const ins=action.value==='insert',n=live.a.length+Number(ins)
  place.innerHTML=options(n)
  place.value=Math.max(1,Math.min(n,i+1))
  if(!ins)key.value=live.a[+place.value-1].v
  editHelp()
}
function edit(i=selected,type='replace'){
  jump(shown)
  const n=live.a.length
  action.options[0].disabled=action.options[2].disabled=!n
  action.options[1].disabled=n>=LIS.capacity
  action.value=!n?'insert':type==='insert'&&n===LIS.capacity?'replace':type
  key.value=live.a[i]?.v||6
  editOptions(i)
  $('editor').showModal()
}
$('edit').onclick=()=>edit()
action.onchange=()=>editOptions(+place.value-1)
place.onchange=()=>{if(action.value!=='insert')key.value=live.a[+place.value-1].v;editHelp()}
key.onchange=editHelp
$('change').onsubmit=e=>{
  e.preventDefault()
  const i=+place.value-1
  const change={type:action.value,i}
  if(action.value!=='delete')change.v=+key.value
  $('editor').close();commit(change);selected=i
}
function local(e){
  const b=graph.getBoundingClientRect()
  return {x:e.clientX-b.x,y:e.clientY-b.y}
}
function hit(e){
  const q=local(e)
  let i=-1,d=Math.max(22,layout.r*1.5)
  layout.pts.forEach((p,j)=>{
    const dist=Math.hypot(p.x-q.x,p.y-q.y)
    if(dist<d){d=dist;i=j}
  })
  return i
}
graph.onpointerdown=e=>{
  if(e.button!==0||drag)return
  const i=hit(e)
  if(i===-1)return
  jump(shown);selected=i
  graph.setPointerCapture(e.pointerId)
  drag={id:e.pointerId,i,y:local(e).y,v:live.a[i].v,moved:false}
  draw()
}
graph.onpointermove=e=>{
  if(!drag){
    if(e.pointerType!=='mouse')return
    const i=hit(e)
    graph.style.cursor=i<0?'default':'ns-resize'
    if(i!==hover){hover=i;draw()}
    return
  }
  if(e.pointerId!==drag.id)return
  const dy=drag.y-local(e).y
  if(Math.abs(dy)>5)drag.moved=true
  const v=Math.min(12,Math.max(1,drag.v+Math.round(11*dy/(layout.low-layout.high))))
  if(v===drag.preview?.edit.v)return
  drag.preview=v===drag.v?null:LIS.apply(states[pos],{type:'replace',i:drag.i,v})
  draw()
}
graph.onpointerleave=()=>{if(!drag){hover=-1;draw()}}
graph.onpointerup=e=>{
  if(!drag||drag.id!==e.pointerId)return
  const {moved,i,preview}=drag
  drag=null;hover=-1
  if(!moved)edit(i)
  else if(preview){draw();commit({type:'replace',i,v:preview.edit.v},false)}
  else draw()
}
graph.onlostpointercapture=()=>{if(drag){drag=null;draw()}}
graph.onfocus=()=>focusPoint(selected)
graph.onblur=()=>{hover=-1;draw()}
document.addEventListener('keydown',e=>{
  if(e.metaKey||e.altKey||e.ctrlKey||document.querySelector('dialog[open]')||drag)return
  const k=e.key
  if(e.target===graph&&['ArrowLeft','ArrowRight','ArrowUp','ArrowDown','Enter','Delete','Backspace','i','I'].includes(k)){
    e.preventDefault();jump(shown)
    if(k==='Enter'||k.toLowerCase()==='i')edit(selected,k==='Enter'?'replace':'insert')
    else if(live.a.length){
      if(k==='ArrowLeft'||k==='ArrowRight')focusPoint(selected+(k==='ArrowLeft'?-1:1))
      else if(k==='Delete'||k==='Backspace')commit({type:'delete',i:selected},false)
      else{
        const v=live.a[selected].v+(k==='ArrowUp'?1:-1)
        if(v>=1&&v<=LIS.maxKey)commit({type:'replace',i:selected,v},false)
      }
    }
    return
  }
  if(e.target.tagName==='INPUT'||e.target.closest('.switch'))return
  if(k===' '&&!e.target.closest('button')){e.preventDefault();toggle()}
  if(k==='ArrowRight'||k==='ArrowLeft'){e.preventDefault();step(k==='ArrowRight'?1:-1)}
  if(k.toLowerCase()==='r')replay()
})
reduce.addEventListener('change',()=>{if(reduce.matches&&motion)jump(pos)})
document.addEventListener('visibilitychange',()=>{if(document.hidden&&playing)stop()})
const observer=new ResizeObserver(draw)
observer.observe(graph);observer.observe(chain)
draw()
