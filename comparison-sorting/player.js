(()=>{
const $=id=>document.getElementById(id),canvas=$('flat'),renderer=stageRenderer(canvas)
const reduced=matchMedia('(prefers-reduced-motion: reduce)').matches
let seed=37,grouped=true,keys,clip,pinned=null,step=-1,pos=0,speed=1,playing=false,raf=0,last=0,hold=false
let audio=null,sound=false
function feedback(v){
 if(!audio||!sound)return
 const osc=audio.createOscillator(),gain=audio.createGain(),now=audio.currentTime
 osc.frequency.value=220*2**(v/19)
 gain.gain.setValueAtTime(.0001,now);gain.gain.exponentialRampToValueAtTime(.05,now+.008)
 gain.gain.exponentialRampToValueAtTime(.0001,now+.3)
 osc.connect(gain);gain.connect(audio.destination);osc.start(now);osc.stop(now+.31)
}
function icon(id,name){$(id).querySelector('use').setAttribute('href','#'+name)}
let lesson=-1,transition=0
function walkthrough(j){
 if(j>2){play(true);return}
 const frames=[clip.first-2,clip.first,clip.trick]
 const lastStep=lesson
 go(frames[j])
 lesson=j
 $('hook').setAttribute('aria-pressed','true')
 $('group').setAttribute('aria-pressed','false')
 $('lesson').hidden=false
 $('back').disabled=j===0
 $('lessonStep').textContent=(j+1)+' / 3'
 $('advance').textContent=j===2?'Resume ▶':'Next →'
 if(!reduced&&j===2&&lastStep===1){
  const began=performance.now()
  function reveal(now){
   if(lesson!==2||playing)return
   const u=Math.min(1,(now-began)/650)
   renderer.draw(clip,step,u,keys,pinned)
   if(u<1)transition=requestAnimationFrame(reveal)
  }
  transition=requestAnimationFrame(reveal)
 }
}
function leave(){
 cancelAnimationFrame(transition)
 lesson=-1;$('lesson').hidden=true
 $('hook').setAttribute('aria-pressed','false')
 $('group').setAttribute('aria-pressed',grouped)
}
function explain(i){
 const f=clip.frames[i],old=clip.frames[i-1],a=f.pair.map(id=>keys[id]+1)
 const n=f.order.length,p=f.pending
 const fmt=v=>'<b style="color:'+renderer.color(v-1)+'">'+v+'</b>'
 const pair=a.map(fmt).join(' <span>&lt;</span> ')
 let title,why,detail
 const gapCount=q=>q.hi-q.lo+1
 if(f.event==='start'){
  title='Small <span>→</span> Large'
  why=grouped?'Sort 8 bars first. Then add 7 at a time.':'Add one bar at a time, from left to right.'
  detail='Height = value'
 }else if(f.event==='end'){
  title='32 bars <span>✓</span> Sorted';why='The curves trace each bar from input to output.'
  detail=f.count+' comparisons on this input'
 }else if(i===clip.trick){
  const other=keys[old.pair[1]]+1
  title=pair+' <span>&lt;</span> '+fmt(other)
  why='Since '+a[0]+' < '+a[1]+', both bars go right of '+a[0]+'.'
  detail='2 bars · 9 → '+gapCount(p[0])+' gaps each'
 }else if(f.event==='load'&&p.length>1){
  title='7 bars <span>·</span> '+(n+1)+' gaps'
  why='One row per bar. Each dot is a possible gap.'
  detail='● possible gap   × ruled out'
 }else if(i===clip.first||i===clip.first-1&&clip.first>0){
  const known=i===clip.first
  title=known?pair:a.map(fmt).join(' <span>?</span> ')
  why=known?a[1]+' goes after '+a[0]+'. Next, compare '+a[0]+' with '+(keys[f.order[n>>1]]+1)+'.':'These two bars have the same possible gaps.'
  detail=known?'One comparison · two bars':'Compare the two bars'
 }else{
  if(f.event==='pivot'){
   const k=p.findIndex(x=>f.pair.includes(x.id))
   const before=gapCount(old.pending[k]),after=gapCount(p[k])
   const right=f.pair[1]===p[k].id
   title=pair
   why=(keys[p[k].id]+1)+' goes to the '+(right?'right':'left')+' of '+a[right?0:1]+'.'
   detail=a.join(' < ')+'  ·  '+before+' → '+after+(after===1?' gap':' gaps')
  }else if(f.event==='insert'){
   title='Insert '+fmt(a[0])+' <span>↑</span>'
   const left=f.order[f.gap-1],right=f.order[f.gap+1]
   why=n===1?'This is the first bar.':f.grows?'One new gap can widen other ranges.':left!=null&&right!=null?a[0]+' fits between '+(keys[left]+1)+' and '+(keys[right]+1)+'.':left==null?'Place it at the left end.':'Place it at the right end.'
   detail='Insert '+a[0]+' at position '+(f.gap+1)
  }else if(f.event==='pair'||f.event==='focus'){
   title=f.event==='pair'?pair:a.map(fmt).join(' <span>?</span> ')
   why='Compare two bars before inserting either one.'
   detail=a.join(f.event==='pair'?' < ':' vs ')
  }else if(f.event==='clean'){
   title='Finish this batch';why='Find each remaining place by binary search.';detail='No more pairs'
  }else{
   const q=p.find(x=>f.pair.includes(x.id))||p[0],v=keys[q.id]+1
   title='Place '+fmt(v)
   why=gapCount(q)===1?'One gap left. Move the bar up.':'Each dot marks a possible gap for '+v+'.'
   detail=v+'  ·  '+gapCount(q)+(gapCount(q)===1?' gap':' gaps')
  }
  // Hold the main caption steady during fast runs. The readout follows every move.
  const slow=n<4||n===4&&f.event==='insert'||f.chapter===2&&f.event==='insert'&&n===9
  if(playing&&!slow){
   if(!grouped||f.chapter===1||f.chapter===5){
    title=!grouped?'One bar at a time':f.chapter===1?'Build the first 8':'Insert the last 3'
    why='Keep halving the range until one gap remains.'
   }else{
    title='Compare <span>→</span> Narrow <span>→</span> Insert'
    why='A single dot fixes the position.'
   }
  }
 }
 $('action').innerHTML=title
 $('reason').textContent=why
 $('detail').textContent=detail
}
function paint(still=false){
 const {times,frames,duration,marks}=clip
 let i=0
 while(i<frames.length-1&&times[i+1]<=pos)i++
 const f=frames[i],d=times[i+1]-times[i]
 const t=still?1:Math.min(1,(pos-times[i])/(f.event==='end'?d:Math.min(d*.91,.51)))
 renderer.draw(clip,i,t,keys,pinned)
 $('time').value=pos
 $('seek').style.setProperty('--pos',pos/duration*100+'%')
 if(i===step)return
 if(playing&&i>step&&f.event==='insert')feedback(keys[f.pair[0]])
 step=i
 $('count').textContent=f.count
 $('waiting').textContent=f.queue.length
 $('layerText').innerHTML='<span class="layerLabel">SORTED</span><b>'+f.order.length+'</b><span class="total">/ 32</span>'
 explain(i)
 $('detail').style.color=f.event==='end'?'var(--signal)':''
 $('time').setAttribute('aria-valuetext',f.order.length+' sorted, '+f.count+' comparisons')
 for(const [j,button] of [...$('choices').children].entries()){
  button.setAttribute('aria-pressed',i>=marks[j]&&i<(marks[j+1]??Infinity))
 }
 for(const tick of $('ticks').children)tick.classList.toggle('done',i>=+tick.dataset.step)
}
function play(v){
 playing=v;cancelAnimationFrame(raf)
 if(v)leave()
 if(step>=0&&clip.frames[step])explain(step)
 icon('toggle',v?'pause':'play')
 $('toggle').title=v?'Pause (Space)':'Play (Space)'
 $('toggle').setAttribute('aria-label',v?'Pause':'Play')
 if(v){
  if(pos>=clip.duration||step===clip.frames.length-1)pos=0
  else if(hold&&step>0)pos=clip.times[step]+Math.min((clip.times[step+1]-clip.times[step])*.91,.51)
  hold=false;last=performance.now();raf=requestAnimationFrame(tick)
 }
}
function tick(now){
 if(!playing)return
 pos=Math.min(clip.duration,pos+Math.min(.12,(now-last)/1000)*speed);last=now
 paint()
 if(pos>=clip.duration)play(false)
 else raf=requestAnimationFrame(tick)
}
function seek(t){
 leave();play(false);pos=t;hold=true;paint(true)
}
function go(i){seek(clip.times[Math.min(clip.frames.length-1,Math.max(0,i))])}
function setup(auto=true){
 const pattern=$('pattern').value
 $('patternName').textContent=$('pattern').selectedOptions[0].textContent
 keys=pattern==='random'?permutation(32,seed):Array.from({length:32},(_,i)=>pattern==='reverse'?31-i:pattern==='peak'?(i<16?2*i:63-2*i):(i%2===0?i/2:31-(i-1)/2))
 clip=schedule(keys,grouped)
 $('model').textContent=grouped?'Simplified demo':'Small inputs'
 $('group').setAttribute('aria-pressed',grouped);$('one').setAttribute('aria-pressed',!grouped)
 $('time').max=clip.duration
 $('choices').replaceChildren();$('ticks').replaceChildren()
 const steps=grouped?['Input','First 8','Batch 1','Batch 2','Batch 3','Last 3','Sorted']:['Input','1 – 8','9 – 16','17 – 24','25 – 32','Sorted']
 $('choices').style.setProperty('--stages',steps.length)
 const targets=grouped?[0,8,15,22,29,32]:[0,8,16,24,32]
 for(const [j,i] of clip.marks.entries()){
  const b=document.createElement('button');b.className='net'
  b.innerHTML='<span>'+steps[j]+'</span><span>'+(j===0?'32 bars':j===steps.length-1?'<b>'+clip.frames.at(-1).count+'</b> total':targets[j-1]+' <i>→</i> <b>'+targets[j]+'</b>')+'</span>'
  b.onclick=()=>go(i)
  $('choices').append(b)
 }
 const is=clip.frames.map((f,i)=>f.event==='insert'?i:-1).filter(i=>i>=0)
 for(const i of is){
  const mark=document.createElement('i');mark.dataset.step=i
  mark.style.left=clip.times[i]/clip.duration*100+'%';$('ticks').append(mark)
 }
 pinned=null;step=-1;seek(0);if(auto&&!reduced)play(true)
}
$('toggle').onclick=()=>play(!playing)
$('prev').onclick=()=>lesson>=0?$('back').click():go(step-1)
$('next').onclick=()=>lesson>=0?$('advance').click():go(step+1)
$('time').oninput=()=>seek(Number($('time').value))
$('speed').onclick=()=>{const options=[.25,.5,1,1.5,2];speed=options[(options.indexOf(speed)+1)%options.length];$('speed').textContent=speed+'×'}
$('pattern').onchange=()=>setup()
$('shuffleBtn').onclick=()=>{seed++;$('pattern').value='random';setup()}
$('one').onclick=()=>{grouped=false;setup()}
$('group').onclick=()=>{grouped=true;setup()}
$('hook').onclick=()=>{
 seed=37;$('pattern').value='random';grouped=true;setup(false)
 walkthrough(0)
}
$('advance').onclick=()=>walkthrough(lesson+1)
$('back').onclick=()=>walkthrough(Math.max(0,lesson-1))
$('audio').onclick=()=>{
 audio??=new AudioContext();audio.resume();sound=!sound
 $('audio').setAttribute('aria-pressed',sound);icon('audio',sound?'soundOn':'soundOff')
 if(sound)feedback(8)
}
let resume=false
$('about').onclick=()=>{resume=playing;play(false);$('guide').showModal()}
$('close').onclick=()=>$('guide').close()
$('guide').onclose=()=>{if(resume)play(true)}
$('guide').onclick=e=>{
 if(!e.currentTarget.open)return
 const r=e.currentTarget.getBoundingClientRect()
 if(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom)$('guide').close()
}
$('focus').onclick=async()=>{
 const full=document.body.classList.toggle('cinema')
 if(full){try{await document.documentElement.requestFullscreen()}catch{}}
 else if(document.fullscreenElement)await document.exitFullscreen()
}
document.addEventListener('fullscreenchange',()=>{if(!document.fullscreenElement)document.body.classList.remove('cinema')})
let down
canvas.onpointerdown=e=>{down=e.offsetX;canvas.setPointerCapture(e.pointerId)}
canvas.onpointermove=e=>{if(down!=null&&Math.abs(e.offsetX-down)>5)seek(Math.min(1,Math.max(0,e.offsetX/canvas.clientWidth))*clip.duration)}
canvas.onpointercancel=()=>down=null
canvas.onpointerup=e=>{
 if(down!=null&&Math.abs(e.offsetX-down)<=5){
  const id=renderer.hit(e.offsetX,e.offsetY)
  if(id===null&&pinned===null)$('toggle').click()
  else {pinned=id===pinned?null:id;paint(hold)}
 }
 down=null
}
document.addEventListener('keydown',e=>{
 if(e.ctrlKey||e.metaKey||e.altKey||$('guide').open||e.target.tagName==='SELECT'||e.target.closest('.switch'))return
 const key=e.key.toLowerCase()
 if(lesson>=0&&['arrowleft','arrowright'].includes(key)){
  e.preventDefault();$(key==='arrowleft'?'back':'advance').click();return
 }
 const id={' ':'toggle',arrowleft:'prev',arrowright:'next',r:'shuffleBtn',m:'audio',f:'focus','?':'about'}[key]
 if(id){e.preventDefault();$(id).click()}
 if(key==='escape'&&document.body.classList.contains('cinema'))$('focus').click()
 if(key==='home'||key==='end'){e.preventDefault();seek(key==='home'?0:clip.duration)}
})
setup()
new ResizeObserver(()=>paint(hold)).observe(canvas)
})()

