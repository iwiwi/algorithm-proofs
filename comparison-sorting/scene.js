// A frame is a snapshot of the decision process. Interpolate only between snapshots.
function schedule(keys,grouped){
 const frames=trace(keys,grouped),times=[0],marks=[]
 const first=frames.findIndex(f=>f.event==='pair')
 const trick=first>0&&frames[first+1].pending[1].lo>0?first+1:-1
 for(const [i,f] of frames.entries()){
  const next=frames[i+1],n=f.order.length
  if(grouped?i===0||frames[i-1].chapter!==f.chapter:
    (i===0||f.event==='end'||f.event==='load'&&n%8===0))marks.push(i)
  let d=({start:1.9,load:.19,focus:.16,pair:.28,pivot:.16,pick:.06,insert:.28,clean:.32,end:1.25})[f.event]
  if(f.chapter>=2&&f.chapter<=4){
   if(f.event==='load')d=f.chapter===2?3:1.35
   if(i===first-1)d=1.35
   if(i===first)d=2.65
   if(i===trick)d=3.4
   if(f.chapter===2&&f.event==='insert'&&n===9)d=1.9
  }
  if(f.event==='start')d=2.6
  if(f.chapter===1&&n<2)d=({load:.85,pick:.09,insert:.95,pivot:1.75})[f.event]
  if(f.chapter===1&&f.event==='insert'&&n===2)d=1.05
  if(f.chapter===1&&n===2&&f.event!=='insert')d=({load:.65,pick:.08,pivot:.9})[f.event]
  if(f.chapter===1&&n===3)d=({load:1.4,pick:.08,pivot:1.7,insert:.9})[f.event]
  if(f.chapter===1&&n===4&&f.event==='insert')d=1.4
  if(next&&next.chapter!==f.chapter)d+=.28
  times.push(times[i]+d)
 }
 return {frames,times,marks,trick,first,duration:times.at(-1)}
}
function stageRenderer(canvas){
 const g=canvas.getContext('2d')
 const palette=[[35,129,255],[66,181,255],[117,204,255],[172,192,255],[221,189,236],[255,170,164],[255,128,104],[255,83,56]]
 const mix=(a,b,t)=>a+(b-a)*t,clamp=t=>Math.min(1,Math.max(0,t))
 const colors=Array.from({length:32},(_,v)=>{
  const a=v/31*7,i=Math.min(6,a|0)
  return palette[i].map((x,k)=>Math.round(mix(x,palette[i+1][k],a-i))).join(',')
 })
 const color=(v,a=1)=>'rgba('+colors[v]+','+a+')'
 function line(x,y,X,Y,c,w=1){
  g.strokeStyle=c;g.lineWidth=w;g.beginPath();g.moveTo(x,y);g.lineTo(X,Y);g.stroke()
 }
 function dot(x,y,r,c){
  g.fillStyle=c;g.beginPath();g.arc(x,y,r,0,2*Math.PI);g.fill()
 }
 function text(s,x,y,sz,c,align='center'){
  g.textAlign=align;g.textBaseline='middle';g.fillStyle=c
  g.font='500 '+sz+'px -apple-system,BlinkMacSystemFont,"Helvetica Neue",Arial,"Hiragino Sans",sans-serif'
  g.fillText(s,x,y)
 }
 function glow(x,y,v,r){
  const a=g.createRadialGradient(x,y,0,x,y,r)
  a.addColorStop(0,color(v,.82));a.addColorStop(.22,color(v,.37));a.addColorStop(1,color(v,0))
  g.fillStyle=a;g.fillRect(x-r,y-r,r*2,r*2)
  dot(x,y,2.4,color(v));dot(x,y,1.25,'#fff')
 }
 function bar(x,y,b,width,v,alpha,hot){
  g.globalAlpha=alpha
  const l=x-width/2,edge=Math.min(3.4,width*.25,(b-y)*.4)
  const grad=g.createLinearGradient(x,y,x,b)
  for(const [p,a] of [[0,1],[.22,.89],[.74,.56],[1,.29]])grad.addColorStop(p,color(v,a))
  g.beginPath();g.roundRect(l,y,width,b-y,[edge,edge,0,0]);g.fillStyle=grad;g.fill()
  g.shadowBlur=hot?20:Math.min(14,width*.72);g.shadowColor=color(v)
  line(l+edge*.7,y+1,x+width*.5-edge*.7,y+1,color(v),Math.min(3.6,width*.22))
  g.shadowBlur=0
  line(l+edge*.7,y+1,x+width*.5-edge*.7,y+1,'rgba(255,255,255,'+(hot?1:.74)+')',1.1)
  g.globalAlpha=1
 }
 let hits=[]
 function draw(clip,i,t,keys,pinned){
  const w=canvas.clientWidth,h=canvas.clientHeight
  if(!w||!h)return
  const dpr=Math.min(2,window.devicePixelRatio||1)
  if(canvas.width!==Math.round(w*dpr)||canvas.height!==Math.round(h*dpr)){
   canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr)
  }
  g.setTransform(dpr,0,0,dpr,0,0);g.clearRect(0,0,w,h);hits=[]
  const f=clip.frames[i],prev=clip.frames[Math.max(i-1,0)],mobile=w<660
  const left=mobile?Math.max(29,w*.05):Math.max(51,w*.046),right=w-left,W=right-left
  const base=Math.min(h*.59,h*.89-84),origin=h*.897,mini=h*.081,height=Math.max(12,base-Math.max(28,h*.058))
  const pitch=W/32,X=j=>left+(j+.5)*pitch
  const u=clamp(t);t=u*u*(3-2*u)
  const highlighted=new Set(f.pair)
  if(f.event==='load'&&f.pending.length===1)highlighted.add(f.pending[0].id)
  if(i===clip.trick)prev.pair.forEach(v=>highlighted.add(v))
  const hot=id=>pinned===null?highlighted.has(id):pinned===id
  const attention=i===clip.trick||i===clip.first||i===clip.first-1
  const dim=id=>pinned!==null?pinned!==id:attention&&!highlighted.has(id)
  const start=f.chapter===0,finish=f.chapter===6
  const wave=finish?clamp(u*1.14)*33:-10
  function geometry(state){
   const source=state.chapter===0?state.queue:state.order,n=source.length
   const width=Math.min(mobile?34:76,(W/(n+1))*.712)
   const step=W/(n+1)
   const point=k=>left+step*(k+.5)
   const slot=p=>base+(origin-base)*(.115+(state.pending.length===1&&!state.batch||state.chapter===5?3:p.slot)*.128)
   const pos=keys.map((v,id)=>({x:X(id),y:origin,h:4+mini*v/31,width:pitch*.66,alpha:0}))
   source.forEach((id,k)=>{
    const full=n===32,x=full?X(k):left+(k+1)*step
    pos[id]={x,y:base,h:5+height*keys[id]/31,width:full?pitch*.712:width,alpha:1}
   })
   for(const p of state.pending){
    const l=point(p.lo),r=point(p.hi),y=slot(p)
    pos[p.id]={x:(l+r)/2,y:y+2,h:4,width:5,alpha:0,l,r,row:y}
   }
   return {pos,point}
  }
  const A=geometry(prev),B=geometry(f)
  line(left,base+2,right,base+2,'#222a35')
  line(left,origin-3,right,origin-3,'#222a35')
  for(let k=0;k<=f.order.length&&f.pending.length;k++){
    const x=B.point(k)
    line(x,base+5,x,origin-6,'#1c2530')
  }
  const pending=new Set(f.pending.map(p=>p.id))
  const waiting=new Set(f.queue)
  for(let id=0;id<32;id++){
   const x=X(id),v=keys[id],a=dim(id)?.13:hot(id)?1:pending.has(id)?.87:waiting.has(id)?.66:.29
   g.fillStyle=color(v,a);g.fillRect(x-pitch*.34,origin,pitch*.68,3+mini*v/31)
   if(hot(id))glow(x,origin-3,v,13)
   hits.push({id,x,y:origin-5,b:h,width:pitch})
   if(start||finish){
    const target=B.pos[id],r=finish?target.x:x
    g.beginPath();g.moveTo(x,origin-4);g.bezierCurveTo(x,origin-(origin-base)*.56,r,base+(origin-base)*.56,r,base+4)
    g.lineWidth=hot(id)?2:1;g.strokeStyle=color(v,dim(id)?.04:hot(id)?.94:finish?.35:.22);g.stroke()
    glow(r,base+4,v,mobile?6:10)
   }
  }
  if(left>=44){
   text('Input',left*.5,origin+8,11,'#919fb1')
   text(start?'Start':'Sorted',left*.5,base-9,11,'#919fb1')
  }
  for(const p of f.pending){
   const id=p.id,v=keys[id],z=B.pos[id],a=A.pos[id],on=hot(id)
   const y=z.row,l=mix(a.l??a.x,z.l,t),r=mix(a.r??a.x,z.r,t)
   const opacity=dim(id)?.29:on?1:.72
   g.globalAlpha=opacity
   if(on){
    line(l,y,l,base+2,color(v,.5));line(r,y,r,base+2,color(v,.5))
    if(pinned===id||f.pending.length===1){
     g.beginPath();g.moveTo(X(id),origin-3)
     g.bezierCurveTo(X(id),y+(origin-y)*.38,(l+r)/2,origin-(origin-y)*.38,(l+r)/2,y)
     g.strokeStyle=color(v,.55);g.lineWidth=1.35;g.stroke()
    }
    if(p.lo===p.hi&&t>.9){
     const target=B.point(p.lo)
     line(target,base-12,target,y,color(v,.85),1.5)
     line(target,base-12,target-4,base-7,color(v),1.6)
     line(target,base-12,target+4,base-7,color(v),1.6)
    }
   }
   const before=prev.pending.find(q=>q.id===id)
   const removed=before&&f.event==='pivot'&&(p.lo>before.lo||p.hi<before.hi)
   if(removed&&on){
    for(let k=before.lo;k<=before.hi;k++){
     if(k>=p.lo&&k<=p.hi)continue
     const x=B.point(k),radius=mobile?2:3
     if(x>=l&&x<=r)continue
     line(x-radius,y-radius,x+radius,y+radius,'#778397',1.2);line(x-radius,y+radius,x+radius,y-radius,'#778397',1.2)
    }
   }
   line(l,y,r,y,color(v,.67),on?1.9:1.15)
   for(let k=p.lo;k<=p.hi;k++){
    const x=B.point(k)
    if(x<l||x>r)continue
    dot(x,y,on?4:mobile?2:2.9,color(v))
    if(on)dot(x,y,1.8,'#fff')
   }
   for(const x of [l,r])glow(x,y,v,on?15:8)
   const lx=left*.5
   if(on){
    const bh=Math.min(18,(origin-base)*.119)
    g.fillStyle=color(v);g.beginPath();g.roundRect(lx-11,y-bh/2,22,bh,4);g.fill()
   }
   text(v+1,lx,y,mobile?10:13,on?'#040609':color(v))
   if(!mobile&&on&&removed)text((before.hi-before.lo+1)+'→'+(p.hi-p.lo+1),w-lx,y,12,color(v))
   hits.push({id,x:(l+r)/2,y:y-7,b:y+7,width:r-l+14})
   g.globalAlpha=1
  }
  const labels=[]
  for(const id of keys.map((_,j)=>j).sort((a,b)=>keys[b]-keys[a])){
   const a=A.pos[id],z=B.pos[id],v=keys[id],alpha=mix(a.alpha,z.alpha,t)
   if(alpha<.003)continue
   const x=mix(a.x,z.x,t),b=mix(a.y,z.y,t),width=mix(a.width,z.width,t)
   const y=b-mix(a.h,z.h,t),focus=hot(id)
   if(z.alpha>a.alpha&&t<1){
    const trail=g.createLinearGradient(a.x,a.y,x,b)
    trail.addColorStop(0,color(v,0));trail.addColorStop(1,color(v,.72*Math.sin(t*Math.PI)))
    line(a.x,a.y,x,b,trail,2)
    glow(x,b,v,12)
   }
   bar(x,y,b,width,v,alpha*(dim(id)?.39:1),focus)
   if(z.alpha)hits.push({id,x,y:y-15,b,width:width+4})
   if(alpha>.7&&(focus||width>13||(!mobile&&pitch>16))){
    labels.push({x,y,v,focus,alpha:dim(id)?.55:1})
   }
   if(finish&&Math.abs(wave-v)<1.35)glow(x,y,v,18)
  }
  for(const {x,y,v,focus,alpha} of labels.sort((a,b)=>a.focus-b.focus)){
   g.globalAlpha=alpha
   const size=mobile?11:14
   if(focus){
    g.beginPath();g.roundRect(x-12,y-24,24,19,4);g.fillStyle='#eff4fc';g.fill()
   }
   text(v+1,x,y-(focus?14:11),size,focus?'#040609':color(v))
   g.globalAlpha=1
  }
 }
 return {draw,color,hit:(x,y)=>hits.find(p=>Math.abs(x-p.x)<p.width/2&&p.y<=y&&y<=p.b)?.id??null}
}
