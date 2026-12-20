'use strict'
;(()=>{
const $=s=>document.querySelector(s),all=s=>Array.from(document.querySelectorAll(s))
const {limit,edit,query,picks,times}=Intervals
const reduce=matchMedia('(prefers-reduced-motion: reduce)')
const inks=['#459aff','#49baff','#51d2ff','#53e3ee','#56e9ce','#75f2b8','#aff19b','#dced86','#ffe282','#ffbd72','#ff9964','#ff7e84','#ff75ae','#e880df','#bc91ff','#9b9fff']
const ink=j=>inks[j.finish-1],mint='#94f6dc',orange='#ffb081',white='#f1f5ff',dim='#a8b4c5',edge='#293343',bg='#040609'
const cl=t=>Math.max(0,Math.min(1,t)),mix=(a,b,u)=>a+(b-a)*u,ease=u=>cl(u)**2*(3-2*cl(u))
const fmt=j=>j.name+' ['+j.start+', '+j.finish+')'
const count=n=>n+' job'+(n===1?'':'s')
let deck=[],at=0,u=0,playing=false,rate=1,last,raf=0,history=[],serial=16,pinned=null,editing,bounds,drag,hover
let W,H,S,m,L,R,X,drawing='',buttonsKey,visual,live
const board=$('#board'),time=$('#time')
function frame(plan,a,b,type,msg,seconds,index=-1){
 return {plan,a,b,type,msg,seconds,index,q:query(plan,a,b)}
}
function snapshot(plan){
 // Use the pre-edit tree, including its original inputs.
 const pair=(v)=>{
   const w={...v,b:v.a,y:v.x,kind:'reuse'}
   if(v.left){w.left=pair(v.left);w.right=pair(v.right)}
   return w
 }
 const root=pair(plan.root),nodes=[]
 function add(v){nodes.push(v);if(v.left){add(v.left);add(v.right)}}
 add(root)
 return {...plan,after:plan.before,root,nodes,newList:plan.oldList}
}
function trace(plan,a,b){
 const q=query(plan,a,b)
 if(!q.reads.length)return [frame(plan,a,b,'finish','No job fits entirely inside this window.',1.4)]
 const whole=a===0&&b===16
 const steps=q.reads.map((r,i)=>frame(plan,a,b,'read',
    whole?'The root already holds the answer. Read <b>'+count(r.count)+'</b> directly.':
    '<b>'+r.v.name+'</b> from time '+r.x+' adds <b>'+count(r.count)+'</b>. Free again at '+r.finish+'.',1.75,i))
 return steps.concat(frame(plan,a,b,'finish',whole?'The full schedule fits <b>'+count(q.total)+'</b>. Drag either handle to narrow the window.':
    'Each arc reads one block. <b>'+q.reads.map(r=>r.count).join(' + ')+(steps.length>1?' = '+q.total:'')+'</b>. Drag a handle to explore.',1))
}
function story(){
 const jobs=times.slice(0,15).map(i=>({id:i,start:i,finish:i+2,name:String.fromCharCode(65+i)}))
 const last={id:15,start:15,finish:16,name:'P'}
 const del=edit(jobs,jobs[0],false,[last])
 const ins=edit(del.after,last,true,[jobs[0]])
 const init=snapshot(del)
 return [
  frame(init,0,16,'start','Take the earliest finish that fits. A ends at 2, just as C starts.',2.45),
  frame(del,0,16,'edit','Delete <b>A</b>. Every choice shifts. The left half still takes four jobs but now finishes at 9.',3.65),
  frame(del,0,16,'reuse','Same right half, new input. Free at <b>9</b> instead of 8, it takes three jobs instead of four.',3.2),
  frame(ins,0,16,'edit','Insert <b>P [15, 16)</b>. It starts when N ends. The root count returns to eight.',2.9),
  frame(ins,3,15,'window','Narrow the window to <b>[3, 15)</b>. Only jobs fully inside can count.',1.85),
  ...trace(ins,3,15)
 ]
}
const current=()=>deck[at]
function path(d,c,w=1,o=1,extra=''){drawing+='<path d="'+d+'" stroke="'+c+'" stroke-width="'+w+'" stroke-linecap="round" opacity="'+o+'" fill="none" '+extra+'/>'}
function line(a,b,c,d,col=edge,w=1,o=1){path('M'+a+' '+b+'L'+c+' '+d,col,w,o)}
function box(x,y,w,h,c,r=5,border='none',extra=''){drawing+='<rect x="'+x+'" y="'+y+'" width="'+Math.max(0,w)+'" height="'+Math.max(0,h)+'" rx="'+r+'" fill="'+c+'" stroke="'+border+'" '+extra+'/>'}
function text(x,y,t,c=white,s=S,align='middle',weight=500){drawing+='<text x="'+x+'" y="'+y+'" fill="'+c+'" text-anchor="'+align+'" font-size="'+s+'" font-weight="'+weight+'" dominant-baseline="central">'+t+'</text>'}
function dot(x,y,r,c){drawing+='<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+c+'"/>'}
function pulse(x,y,c){dot(x,y,17,c+'18');dot(x,y,10,c+'55');dot(x,y,5,c);dot(x,y,2.5,white)}
function group(a){drawing+='<g opacity="'+a+'">'}
function close(){drawing+='</g>'}
function measure(){
 const box=$('#scene').getBoundingClientRect()
 W=box.width;H=box.height;m=W<700;S=m?11:Math.max(12,Math.min(17,W/90))
 L=m?16:28;R=W-L;X=t=>L+(R-L)*t/16
 board.setAttribute('viewBox','0 0 '+W+' '+H)
}
function draw(t=1){
 const f=current(),{plan:p,q,type,index}=f
 const focus=hover??pinned,sel=focus!=null?p.nodes[focus]:null
 const moving=type==='window'&&t<1
 const a=moving?mix(0,f.a,ease(t)):f.a,b=moving?mix(16,f.b,ease(t)):f.b
 const whole=a===0&&b===16,read=type==='read',updating=type==='edit'
 const active=read?q.reads[index]:null
 const visible=type==='window'?[]:read?q.reads.slice(0,index+1):q.reads
 const map=new Map()
 function feed(v,x){
   map.set(v,x)
   if(v.left){feed(v.left,x);feed(v.right,v.b.left.map[x].finish)}
 }
 if(whole||updating||type==='reuse')feed(p.root,0)
 if(!whole)for(const r of visible)feed(r.v,r.x)
 const enter=sel?(map.get(sel)??sel.y):0
 const chosen=sel?picks(sel.b,enter):type==='window'?[]:read?visible.flatMap(r=>picks(r.v.b,r.x)):q.chosen
 const included=new Set(chosen)
 const shown=chosen
 const top=40,bot=H*(whole?.48:.465),pitch=(bot-top)/p.slots.length,Y=i=>top+(i+.5)*pitch
 bounds={L,R,pitch,top}
 drawing=''
 const yLine=H*.616,yRail=H*.56,arcH=H*.048
 const alpha=moving?ease((t-.55)/.45):1
 // Clock and movable half-open window.
 box(X(a),top,X(b)-X(a),bot-top,whole?'#070b10':'#0a1b20',4)
 for(const i of times){
   line(X(i),top,X(i),bot,i%2?'#18212c':'#25303b')
   if(Math.abs(i-a)*(R-L)/16>(m?20:27)&&Math.abs(i-b)*(R-L)/16>(m?20:27)&&(!m||W>324||i%2===0))text(X(i),19,i,i<a||i>b?'#738195':dim,m?10:S)
 }
 for(const [id,v] of [['from',a],['to',b]]){
   const wid=m?27:39
   const cx=X(v)+(X(b)-X(a)<wid+4?(id==='from'?-1:1)*(wid+4-X(b)+X(a))/2:0)
   const handleX=X(b)-X(a)<wid+4?Math.max(wid+3,Math.min(W-wid-3,(X(a)+X(b))/2))+(id==='from'?-1:1)*(wid+4)/2:cx
   line(X(v),34,X(v),bot,mint,1.6,.78)
   box(handleX-wid/2,5,wid,27,mint,7)
   text(handleX,18.5,Math.round(v),bg,m?12:S+1,'middle',700)
   if(!m){for(const k of [-1,1])line(handleX+k*14,15,handleX+k*14,22,'#407765',1.25)}
   const el=$('#'+id);el.style.left=handleX+'px'
   el.style.width=Math.min(44,Math.max(wid+1,X(b)-X(a)))+'px'
 }
 const cut=updating?Math.floor(ease(t/.8)*(p.slots.length+1)):p.slots.length
 const transition=p.oldList.filter(j=>j!==p.job)
 let frontier=0
 const wave=p.slots.filter((j,i)=>{
   const on=i<=cut?included.has(j):transition.includes(j)&&j.start>=frontier&&j.start>=a&&j.finish<=b
   if(on)frontier=j.finish
   return on
 })
 for(let i=1;i<wave.length;i++){
   const l=wave[i-1],r=wave[i]
   line(X(l.finish),Y(p.slots.indexOf(l)),X(r.start),Y(p.slots.indexOf(r)),ink(r),1.8,.93)
 }
 const hint=type==='reuse'?p.root.right:active?.v
 const hh=Math.min(27,pitch*.84)
 const slotList=p.slots
 slotList.forEach((j,i)=>{
   const x=X(j.start),z=X(j.finish),width=z-x,y=Y(i),on=wave.includes(j),c=ink(j)
   const live=p.after.includes(j),newJob=updating&&p.job===j
   if(!live&&!newJob&&j===slotList.at(-1)&&j.name==='P'&&!p.after.includes(j))return
   const inside=!sel||sel.lo<=i&&i<sel.hi
   const reaches=!hint||hint.lo<=i&&i<hint.hi
   group(!inside?.2:!live?newJob?1:.36:j.start<a||j.finish>b?.29:!reaches&&on?.64:1)
   if(on){box(x,y-hh/2-3,width,hh+6,c+'15',5);box(x,y-hh/2,width,hh,c,4);line(x+4,y-hh/2+1,z-4,y-hh/2+1,white,1,.39)}
   else box(x,y-hh/2,width,hh,live?'#222c3c':'#241916',4,live?'#3a4659':orange,live?'':'stroke-dasharray="4 3"')
   text((x+z)/2,y,j.name,on?bg:live?'#d4dce9':orange,Math.min(m?11:S,Math.max(9,hh*.78)),'middle',on?700:500)
   if(on&&width>50){dot(x+7,y,2.3,bg);dot(z-7,y,2.6,bg);dot(z-7,y,1.4,c)}
   if(!live)line((x+z)/2-7,y,(x+z)/2+7,y,orange)
   if(newJob||type==='start'&&j.id===0)box(x-1,y-hh/2-1,width+2,hh+2,'none',4,white)
   close()
 })
 if(type==='reuse'){
    const xx=X(9)
    path('M'+xx+' '+Y(7)+'V'+(bot+5),orange,2,.95,'stroke-dasharray="4 5"')
    pulse(xx,Y(7),orange)
 }
 // The two packed strips keep the before and after choices on the same clock.
 const rail=(list,y,h,ghost)=>{
   line(L,y,R,y,edge,1)
   for(const j of list){
     const x=X(j.start),w=X(j.finish)-x,c=ink(j)
     box(x+1,y-h/2,w-2,h,ghost?c+'1d':c,4,ghost?c:'none')
     if(!ghost||h>=15)text(x+w/2,y,j.name,ghost?c:bg,m?11:S,'middle',600)
   }
 }
 if(whole){
   const before=type==='edit'||type==='reuse'
   const rh=Math.min(31,H*.055)
   if(before){
     rail(p.oldList,H*.534,rh*.83,true)
     text(L*.44,H*.534,p.oldList.length,dim,m?10:S)
     text(L*.44,H*.606,p.newList.length,mint,m?10:S)
   }
   else{
     const note=type==='start'?'Earliest finish first':'Full schedule'
     text(L,H*.534,note,dim,S,'start')
     text(R,H*.534,count(p.newList.length),mint,S,'end')
   }
   rail(sel?chosen:before?wave:p.newList,H*.606,rh,false)
 }else{
   group(alpha)
   line(L,yRail,R,yRail,edge,1.5)
   for(const r of visible){
     const x=X(r.x),z=X(r.finish),yy=yRail
     const act=r===active
     const c=act?white:mint
     path('M'+x+' '+yy+'Q'+((x+z)/2)+' '+(yy-2*arcH)+' '+z+' '+yy,c,act?2.7:1.65)
     text((x+z)/2,yy-arcH-6,'+'+r.count,c,m?11:S+1,'middle',600)
     dot(x,yy,3,mint);dot(z,yy,3,mint)
     if(act){const v=ease(t);pulse(mix(x,z,v),yy-4*arcH*v*(1-v),mint)}
   }
   rail(shown,yLine,Math.min(29,H*.052),false)
   close()
 }
 const yHead=H*.69,ty=H*.758,depth=Math.max(...p.nodes.map(n=>n.depth)),space=H*.212
 line(0,H*.658,W,H*.658,edge)
 text(0,yHead,'Finish order',white,S,'start',550)
 const label=sel?(map.has(sel)?"":"Preview  ·  ")+sel.name+'   ·   '+enter+' → ('+sel.b.map[enter].count+', '+sel.b.map[enter].finish+')':
   updating?'Orange path  ·  updated tables':type==='reuse'?'Right half  ·  same table':
   whole?'Total at the root':'Mint nodes  ·  blocks read'
 text(W,yHead,label,sel?white:updating?orange:mint,m?11:S,'end')
 const nSlots=slotList.length
 const xy=v=>[L+(R-L)*(v.lo+v.hi)/2/nSlots,ty+(v.left?space*(depth-v.depth)/depth:0)]
 const hit=v=>visible.some(r=>r.v===v)
 if(type==='reuse'&&!sel){
   const [a,y]=xy(p.root.left),[b]=xy(p.root.right)
   const width=m?48:103
   line(a+Math.min((R-L)/nSlots*.93,38),y,b-Math.min((R-L)/nSlots*.93,38),y,mint,1.6)
   box((a+b-width)/2,y-10,width,20,bg,2)
   text((a+b)/2,y,m?'9 →':'Free at 9 →',mint,S)
   if(t<1)pulse(mix(a+30,b-30,ease(t)),y-12,mint)
 }
 function tree(v){
   const [x,y]=xy(v),node=v.b,arrive=map.get(v)
   const changed=updating&&v.kind!=='reuse'
   const hot=sel?sel===v:hint===v||whole&&v===p.root||!whole&&hit(v)
   const tint=changed?orange:hot?mint:arrive==null?'#435064':'#718499'
   const inside=!sel||sel.lo<=v.lo&&v.hi<=sel.hi
   const h=Math.min(29,space/(depth||1)*.73),w=Math.min(v.left?75:39,(R-L)/nSlots*(v.left?1.85:.87))
   if(v.left){
     for(const ch of [v.left,v.right]){
       const [X2,Y2]=xy(ch),cy=(y+Y2)/2
       const pathHot=changed&&ch.kind!=='reuse'
       const readPath=!whole&&visible.some(r=>r.v.lo>=ch.lo&&r.v.hi<=ch.hi)
       const d='M'+X2+' '+Y2+' C'+X2+' '+cy+' '+x+' '+cy+' '+x+' '+y
       path(d,pathHot?orange:readPath?mint:'#3a485c',pathHot||readPath?2.2:1.3,inside?1:.2)
       if(pathHot&&t<1){
          const dt=cl(t*depth-(depth-ch.depth))
          if(dt>0&&dt<1)pulse(mix(X2,x,ease(dt)),mix(Y2,y,dt),orange)
       }
       tree(ch)
     }
   }
   const lit=hot||changed&&v===p.root,leaf=!v.left
   const picked=leaf&&included.has(node.job)
   const col=picked?ink(node.job):lit?tint:'#101822'
   group(inside?1:.31)
   box(x-w/2,y-h/2,w,h,col,leaf?4:h/2,picked?col:tint)
   const label=leaf?(node.job?.name||'–'):arrive==null?'·':node.map[arrive].count
   text(x,y,label,picked||lit?bg:changed?orange:white,m?10:Math.min(S,h*.76),'middle',lit||picked?700:500)
   if(hot&&leaf)box(x-w/2-2,y-h/2-2,w+4,h+4,'none',5,white)
   close()
   box(x-w/2-1,y-h/2-3,w+2,h+6,'transparent',3,'none','data-node="'+p.nodes.indexOf(v)+'"')
 }
 tree(p.root)
 board.innerHTML=drawing
 visual={top,pitch,hh}
}
function place(){
 const p=current().plan
 const key=p.after.map(j=>j.id).join(',')
 if(buttonsKey!==key){
   buttonsKey=key
   $('#bars').replaceChildren()
   $('#jobs').replaceChildren(new Option('Choose job',''))
   for(const j of p.after){
     const el=document.createElement('button')
     el.title=fmt(j)+' · Delete or copy'
     el.setAttribute('aria-label',el.title)
     el.onclick=()=>editor(j)
     $('#bars').append(el)
     $('#jobs').add(new Option(fmt(j),j.id))
   }
 }
 all('#bars button').forEach((el,i)=>{
   const j=p.after[i],y=visual.top+visual.pitch*(p.slots.indexOf(j)+.5)
   el.style.cssText='left:'+X(j.start)+'px;top:'+(y-visual.pitch/2)+'px;width:'+(X(j.finish)-X(j.start))+'px;height:'+visual.pitch+'px'
 })
}
function meter(){
 const v=Math.min(at+u,deck.length-1)
 time.value=v;$('#track').style.setProperty('--pos',100*v/(deck.length-1)+'%')
 time.setAttribute('aria-valuetext','Step '+(at+1)+' of '+deck.length)
}
function controls(){
 const end=at===deck.length-1
 const label=playing?'Pause':end?'Replay':'Play'
 const el=$('#toggle');el.setAttribute('aria-label',label);el.title=label+' (Space)'
 el.querySelector('use').setAttribute('href','#'+(playing?'pause':end?'restart':'play'))
 $('#prev').disabled=!at;$('#next').disabled=end
 $('#undo').disabled=!history.length&&!at
}
function render(){
 const f=current(),p=f.plan
 const whole=f.a===0&&f.b===16
 const reading=f.type==='read'&&!whole
 const total=reading?f.q.reads[f.index].prior+f.q.reads[f.index].count:f.q.total
 $('#total').textContent=f.type==='window'?'':total
 $('#total').nextElementSibling.textContent=f.type==='window'?'Window':reading?'counted':total===1?'job fits':'jobs fit'
 $('#scope').textContent=whole?'All time':'From '+f.a+' to '+f.b
 $('#stepNo').textContent=at+1;$('#steps').textContent='/ '+deck.length
 $('#detail').innerHTML=f.msg
 $('#choose').hidden=!p.after.length
 $('#add').disabled=p.after.length>=limit
 $('#full').disabled=whole
 for(const [id,n,min,max] of [['from',f.a,0,f.b-1],['to',f.b,f.a+1,16]]){
   const el=$('#'+id)
   for(const [k,val] of [['min',min],['max',max],['now',n]])el.setAttribute('aria-value'+k,val)
 }
 time.max=deck.length-1
 $('#ticks').innerHTML=deck.map((s,i)=>'<i style="left:'+i/(deck.length-1)*100+'%"></i>').join('')
 board.setAttribute('aria-label','Maximum '+total+'. '+f.q.chosen.map(fmt).join(', ')+'. '+$('#detail').textContent)
 draw(playing&&!reduce.matches?cl(u*1.47):1)
 place();meter();controls()
}
function clear(){hover=null;pinned=null}
function pause(){playing=false;cancelAnimationFrame(raf);controls()}
function jump(n){
 pause();clear();n=Math.max(0,Math.min(deck.length-1,n));at=Math.floor(n);u=n-at;render()
}
function tick(now){
 const prev=u
 u+=Math.min(.09,(now-last)/1000)*rate/current().seconds;last=now
 if(u>=1){
   at++;u=0;clear()
   if(at===deck.length-1)playing=false
   render()
 }else{
   if(prev<.7&&!reduce.matches)draw(cl(u*1.47))
   meter()
 }
 if(playing)raf=requestAnimationFrame(tick)
}
function play(){
 if(playing){pause();return}
 if(at===deck.length-1)jump(0)
 clear();last=performance.now();playing=true;render();raf=requestAnimationFrame(tick)
}
function load(steps,start=0,run=false){
 pause();deck=steps;at=start;u=0;clear();render()
 if(run&&at<deck.length-1)play()
}
function remember(){history.push({deck,at})}
function undo(){
 const old=history.pop()
 if(old)load(old.deck,old.at)
 else jump(at-1)
}
function setWindow(p,a,b,run=false){
 const f=frame(p,a,b,'window','Read blocks from left to right. Each finish becomes the next starting time.',1.25)
 const next=[f,...trace(p,a,b)]
 load(next,run?1:next.length-1,run&&!reduce.matches)
}
function manualQuery(){
 const f=current()
 remember();setWindow(f.plan,f.a,f.b,true)
}
for(const id of ['from','to']){
 const el=$('#'+id)
 const update=v=>{
   const {a,b,plan}=current()
   const next=id==='from'?[Math.max(0,Math.min(v,b-1)),b]:[a,Math.min(16,Math.max(v,a+1))]
   if(next[0]===a&&next[1]===b)return
   if(!drag||!drag.changed)remember()
   if(drag)drag.changed=true
   setWindow(plan,...next)
 }
 el.onpointerdown=e=>{
   pause();clear();render();el.setPointerCapture(e.pointerId)
   drag={id,changed:false}
 }
 el.onpointermove=e=>{
   if(drag?.id!==id||!el.hasPointerCapture(e.pointerId))return
   const px=e.clientX-board.getBoundingClientRect().left
   update(Math.round(16*(px-L)/(R-L)))
 }
 el.onlostpointercapture=()=>drag=null
 el.onkeydown=e=>{
   const f=current(),v=id==='from'?f.a:f.b
   const n={ArrowLeft:v-1,ArrowDown:v-1,ArrowRight:v+1,ArrowUp:v+1,Home:0,End:16}[e.key]
   if(n!=null){e.preventDefault();e.stopPropagation();update(n)}
 }
}
function pickNode(i){
 pause();pinned=i===pinned?null:i;hover=null;draw()
}
board.onclick=e=>{
 const value=e.target.dataset.node
 pickNode(value===undefined?null:+value)
}
board.onpointermove=e=>{
 if(playing||drag||e.pointerType==='touch'||pinned!=null)return
 const value=e.target.dataset.node
 const n=value==null?null:+value
 if(hover!==n){hover=n;draw()}
}
board.onpointerleave=()=>{if(hover!=null){hover=null;draw()}}
function editor(j){
 pause();clear();render()
 editing=j
 $('#editMode').textContent=j?'SELECTED JOB':'NEW JOB'
 $('#editTitle').textContent=j?fmt(j):'Insert a job'
 $('#numbers').hidden=!!j
 $('#start').value=0;$('#finish').value=1
 $('#finish').setCustomValidity('')
 $('#clone').hidden=!j||current().plan.after.length>=limit
 $('#hint').textContent=!j?'Use whole times from 0 to 16. Jobs can touch or overlap.':$('#clone').hidden?'The schedule holds up to 20 jobs.':'Copies are separate jobs with the same start and finish.'
 $('#apply').textContent=j?'Delete '+j.name:'Insert job'
 $('#apply').classList.toggle('delete',!!j)
 $('#editor').showModal()
 if(!j){$('#start').focus();$('#start').select()}
}
function apply(insert){
 const {plan:old,a,b}=current(),list=old.after
 const name=Array.from('ABCDEFGHIJKLMNOPQRSTUVWXYZ').find(s=>!list.some(j=>j.name===s))
 const j=insert?{id:serial++,name,start:editing?.start??+$('#start').value,finish:editing?.finish??+$('#finish').value}:editing
 const p=edit(list,j,insert)
 const prev=snapshot(p),base=frame(prev,a,b,'before','Before the edit. '+count(query(prev,a,b).total)+' fit.',1.25)
 const after=frame(p,a,b,'edit',(insert?'Insert ':'Delete ')+'<b>'+fmt(j)+'</b>. Only tables on its path need checking.',2)
 remember();$('#editor').close()
 const frames=[base,after,...trace(p,a,b)]
 load(frames,reduce.matches?frames.length-1:1,!reduce.matches)
}
$('#jobs').onpointerdown=pause
$('#jobs').onchange=e=>{
 const j=current().plan.after.find(j=>String(j.id)===e.target.value)
 e.target.selectedIndex=0
 if(j)editor(j)
}
$('#start').oninput=$('#finish').oninput=()=>$('#finish').setCustomValidity(+$('#finish').value<=+$('#start').value?'Finish must be later than start.':'')
$('#form').onsubmit=e=>{e.preventDefault();apply(!editing)}
$('#clone').onclick=()=>apply(true)
$('#add').onclick=()=>editor(null)
$('#info').onclick=()=>{pause();$('#guide').showModal()}
all('.dismiss').forEach(el=>el.onclick=()=>el.closest('dialog').close())
$('#full').onclick=()=>{remember();setWindow(current().plan,0,16)}
$('#read').onclick=manualQuery
$('#undo').onclick=undo
$('#reset').onclick=()=>{history=[];load(story())}
$('#toggle').onclick=play
$('#speed').onclick=e=>{
 rate=rate===1?1.5:rate===1.5?2:rate===2?.5:1
 e.target.textContent=rate+'×';e.target.ariaLabel='Playback speed '+rate+'×'
}
$('#prev').onclick=()=>jump(at-1)
$('#next').onclick=()=>jump(at+1)
time.oninput=()=>jump(+time.value)
$('.switch').ontoggle=()=>{if($('.switch').open)pause()}
document.addEventListener('keydown',e=>{
 if(e.metaKey||e.altKey||e.ctrlKey||$('dialog[open]')||$('.switch').open||e.target.matches('select,[role=slider]'))return
 if(e.key===' '&&e.target.matches('button:focus-visible'))return
 const fn={' ':play,ArrowRight:$('#next').onclick,ArrowLeft:$('#prev').onclick,Home:()=>jump(0),End:()=>jump(deck.length-1),r:$('#reset').onclick,z:undo,Escape:()=>{clear();render()},'?':$('#info').onclick}[e.key]
 if(fn){e.preventDefault();fn()}
})
document.addEventListener('visibilitychange',()=>{if(document.hidden)pause()})
measure();load(story(),0,!reduce.matches)
new ResizeObserver(()=>{measure();render()}).observe($('#scene'))
})()
