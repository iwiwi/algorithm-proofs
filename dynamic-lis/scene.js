/* Same scene and same logical edit clock for playback, scrubbing and capture. */
const Scene=(()=>{
  const bg='#040609',ink='#f3f6fc',mid='#a8b5c7',mint='#91f4dc',orange='#ffb37d'
  const palette=['#44adff','#46d4ff','#43e7dc','#66efb3','#a2f393','#d7f177',
    '#ffe17e','#ffb56e','#ff876f','#ff739c','#e08bff','#ac99ff']
  const color=v=>palette[v-1]
  const clamp=x=>Math.max(0,Math.min(1,x))
  const smooth=x=>clamp(x)**2*(3-2*clamp(x))
  const between=(a,b,x)=>smooth((x-a)/(b-a))
  const mix=(a,b,p)=>a+(b-a)*p
  const font='-apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif'
  function label(g,t,x,y,size,fill=ink,weight=500,align='center'){
    g.fillStyle=fill;g.textAlign=align;g.textBaseline='middle'
    g.font=weight+' '+size+'px '+font
    g.fillText(String(t),x,y)
  }
  function line(g,a,b,c,w=1) {
    g.strokeStyle=c;g.lineWidth=w;g.beginPath();g.moveTo(a.x,a.y);g.lineTo(b.x,b.y);g.stroke()
  }
  function circle(g,p,r,fill,edge,w=1){
    g.beginPath();g.arc(p.x,p.y,Math.max(.01,r),0,Math.PI*2)
    if(fill){g.fillStyle=fill;g.fill()}
    if(edge){g.lineWidth=w;g.strokeStyle=edge;g.stroke()}
  }
  function halo(g,p,r,c,alpha){
    const grad=g.createRadialGradient(p.x,p.y,0,p.x,p.y,r)
    grad.addColorStop(0,c);grad.addColorStop(1,c+'00')
    g.save();g.globalAlpha*=alpha;circle(g,p,r,grad);g.restore()
  }
  function box(g,x,y,w,h,r,c){
    g.fillStyle=c;g.beginPath();g.roundRect(x,y,w,h,r);g.fill()
  }
  // Change logical state once per operation. The cursor is hollow while traveling.
  // All filled points, the active line, length and inequality use the same state.
  function frame(prev,next,t=1){
    const edit=prev===next?null:next.edit
    const kind=edit?.type, cut=kind==='delete'?.31:kind==='insert'?.42:.44
    const after=!edit||t>=cut
    const s=after?next:prev, wave=clamp((t-cut)/(.95-cut))
    const shift=kind==='insert'?between(.012,.29,t):kind==='delete'?between(.35,.67,t):0
    return {prev,next,edit,kind,t,s,after,wave,shift,cut}
  }
  function plot(g,f,opt){
    const {w,h,video=false,blocks=false,focus=-1,pulse=null,echo=false}=opt
    const {prev,next,edit,kind,s,t,shift,after,wave,cut}=f
    const narrow=!video&&w<560
    const n=Math.max(1,prev.a.length,next.a.length)
    const pitch=m=>Math.min((w-(narrow?1:10))/Math.max(m,1),video?86:narrow?48:110)
    const unit=mix(pitch(prev.a.length),pitch(next.a.length),shift)
    const r=Math.max(8,Math.min(unit*.412,h*.084,video?31:narrow?18:23))
    const pad=r+(video?17:7)
    const base=h-(video?12:blocks?46:29)
    const low=base-r-(video?27:12), high=pad
    const Y=v=>mix(low,high,(v-1)/11)
    const X=(i,m)=>w*.5+(i-(m-1)/2)*pitch(m)
    function where(x) {
      const a=prev.a.findIndex(y=>y.id===x.id),b=next.a.findIndex(y=>y.id===x.id)
      const x0=X(a,prev.a.length),x1=X(b,next.a.length)
      return {x:a<0?x1:b<0?x0:mix(x0,x1,shift),y:Y(x.v),id:x.id,v:x.v}
    }
    const pts=s.a.map(where), path=s.path.map(where)
    const active=new Set(path.map(p=>p.id))
    const first=mix(X(0,prev.a.length),X(0,next.a.length),shift)-unit*.42, last=w-first
    const weight=video?7:narrow?3:4
    const ink2='#263342'
    g.save();g.lineCap='round'
    if(!pts.length)label(g,'Insert a value to start',w/2,h/2,16,mid)
    if(blocks&&pts.length){
      let j=0
      for(const [b,arr] of s.blocks.entries()){
        const count=arr.length
        if(!count)continue
        const left=pts[j].x-unit*.47,right=pts[j+count-1].x+unit*.47
        const c=['#74cbff','#9ff7d6','#d6b7ff'][b]
        box(g,left,2,right-left,base+20,5,c+'0b')
        line(g,{x:left+3,y:base+23},{x:right-3,y:base+23},c+'90',1.4)
        label(g,'ABC'[b],(left+right)/2,base+35,12,c,600)
        j+=count
      }
    }
    if(pts.length){
      for(let v=1;v<=12;v++){
        const y=Y(v)
        if(!video && !narrow)line(g,{x:first,y},{x:last,y},'#10151d',.9)
        for(const p of pts)circle(g,{x:p.x,y},video?1.55:narrow?.88:1.1,'#202c39')
      }
      line(g,{x:first,y:base},{x:last,y:base},ink2,video?2:1)
    }
    let highlight=pulse===null?(edit&&after?wave:null):pulse
    const shine=i=>highlight===null?0:Math.max(0,1-Math.abs(highlight*(path.length+1)-1-i)/1.25)
    for(const [i,p] of pts.entries()){
      const chosen=active.has(p.id),c=color(p.v)
      const grad=g.createLinearGradient(p.x,p.y,p.x,base)
      grad.addColorStop(0,chosen?c+'46':'#34415380')
      grad.addColorStop(1,chosen?c+'08':'#3441530b')
      const sw=Math.min(r*1.36,unit*.62)
      box(g,p.x-sw/2,p.y,sw,base-p.y,2,grad)
      line(g,{x:p.x,y:base},{x:p.x,y:p.y},chosen?c+'60':'#3d4a5c80',video?2:1)
      box(g,p.x-sw/2,base-1,sw,video?4:2,1,chosen?c:'#425064')
      if(!video)label(g,i+1,p.x,base+(blocks?11:16),narrow?10.5:12,focus===i?ink:mid,focus===i?700:450)
    }
    // Brief dashed trace of the retired links. The solid chain is always optimal.
    if(edit&&after&&echo&&wave<1){
      g.save();g.setLineDash([weight,weight*1.5]);g.globalAlpha=(1-wave)*.64
      const old=prev.path.map(where)
      for(let i=1;i<old.length;i++)line(g,old[i-1],old[i],'#a5b0c5',weight*.48)
      g.restore()
    }
    for(let i=1;i<path.length;i++){
      const a=path[i-1],b=path[i]
      const grad=g.createLinearGradient(a.x,a.y,b.x,b.y)
      grad.addColorStop(0,color(a.v));grad.addColorStop(1,color(b.v))
      // Rise early when skipping a tie at the lower end (and conversely).
      const inside=pts.filter(p=>p.x>a.x&&p.x<b.x)
      const bend=inside.some(p=>p.v===a.v)?-.42:inside.some(p=>p.v===b.v)?.42:0
      const at=u=>({x:mix(a.x,b.x,u),y:mix(a.y,b.y,u-2*bend*u*(1-u))})
      const stroke=d=>{
        g.strokeStyle=grad;g.lineWidth=d;g.beginPath();g.moveTo(a.x,a.y)
        g.quadraticCurveTo((a.x+b.x)/2,mix(a.y,b.y,.5-bend),b.x,b.y);g.stroke()
      }
      g.save();g.globalAlpha=.12;stroke(weight*2.7);g.restore()
      stroke(weight)
      if(highlight!==null){
        const q=highlight*(path.length+1)-i
        if(q>0&&q<1){
          const u=at(q)
          halo(g,u,r*1.2,'#ffffff',.54)
          line(g,at(Math.max(0,q-.18)),u,ink,weight*.95)
          circle(g,u,weight*.84,ink)
        }
      }
    }
    const point=(p,on,sz,glow)=>{
      const c=color(p.v)
      if(on)halo(g,p,sz*(2+glow),c,.22+glow*.22)
      circle(g,p,sz+(video?3:1.6),bg)
      circle(g,p,sz,on?c:'#202b39',on?null:'#526178',video?2.2:1)
      label(g,p.v,p.x,p.y+sz*.05,sz*(p.v>9?1.04:1.11),on?'#050b12':'#d2dcea',on?720:600)
    }
    for(const p of pts)if(!active.has(p.id))point(p,false,r*.86,0)
    for(const [i,p] of path.entries())point(p,true,r*(1+.11*shine(i)),shine(i))
    if(pts[focus])circle(g,pts[focus],r+3,null,ink,1.6)
    if(edit && t<1){
      const from=prev.a.find(x=>x.id===edit.id),to=next.a.find(x=>x.id===edit.id)
      const pos=where(to||from), old=where(from||to)
      const accent=kind==='delete'?orange:ink
      g.save()
      g.globalAlpha=between(0,.084,t)*(1-between(.73,.99,t))
      if(!after&&kind==='insert'){
        g.setLineDash([3,6])
        line(g,{x:pos.x,y:base},pos,mint,weight*.56)
        g.setLineDash([])
        g.globalAlpha*=between(.145,.235,t)
        const p={x:pos.x,y:mix(base-r,pos.y,between(.185,cut,t))}
        circle(g,p,r*.85,bg,mint,weight*.5)
        label(g,'+',p.x,p.y,r*1.4,mint,500)
      }else if(kind==='replace'&&!after){
        const p={x:pos.x,y:mix(old.y,pos.y,between(.11,cut,t))}
        if(Math.abs(old.y-pos.y)>r*1.4){
          g.setLineDash([4,5]);line(g,{x:old.x,y:old.y+Math.sign(pos.y-old.y)*r},pos,orange,weight*.45);g.setLineDash([])
        }
        circle(g,p,r*1.2,null,orange,weight*.45)
      }else if(kind==='delete'&&after){
        g.globalAlpha*=1-between(cut,.54,t)
        g.setLineDash([5,7]);circle(g,old,r*(1+wave),null,orange,weight*.47)
      }else{
        const p=after?pos:old
        if(after&&kind==='replace'&&Math.abs(old.y-pos.y)>2*r){
          g.save();g.globalAlpha*=.52;g.setLineDash([4,6])
          line(g,old,{x:pos.x,y:pos.y+Math.sign(old.y-pos.y)*r*1.3},orange,weight*.42)
          circle(g,old,r*.7,bg,orange,weight*.4);g.restore()
        }
        circle(g,p,r*(1.23+.11*Math.sin(t*15)),null,accent,weight*.49)
        if(after&&wave<.6){
          g.globalAlpha*=1-wave/.6
          circle(g,p,r*(1.3+wave*2.3),null,accent,weight*.37)
        }
        if(!after&&kind==='delete'){
          const x=r*1.14
          line(g,{x:p.x-x,y:p.y+x},{x:p.x+x,y:p.y-x},orange,weight*.75)
        }
      }
      g.restore()
    }
    if(opt.equal){
      const a=pts[1],b=pts[2]
      if(a&&b&&a.v===b.v){
        g.save();g.globalAlpha=opt.equal
        const y=a.y-r*1.72
        line(g,{x:a.x,y},{x:a.x,y:a.y-r*1.22},orange,3)
        line(g,{x:b.x,y},{x:b.x,y:b.y-r*1.22},orange,3)
        line(g,{x:a.x,y},{x:b.x,y},orange,3)
        box(g,(a.x+b.x)/2-21,y-19,42,38,3,bg)
        label(g,'=',(a.x+b.x)/2,y,37,orange,700)
        g.restore()
      }
    }
    g.restore()
    return {pts,r,low,high,base,unit,path}
  }
  function chain(g,s,w,h,pulse=null,video=false) {
    const n=s.path.length
    if(!n){label(g,'Empty sequence',w/2,h/2,14,mid);return}
    const step=Math.min(w/(n-.2),video?115:68)
    const size=Math.min(step*.71,h*.95,video?68:38)
    for(const [i,p] of s.path.entries()){
      const x=w/2+(i-(n-1)/2)*step,y=h/2
      const a=pulse===null?0:Math.max(0,1-Math.abs(pulse*(n+1)-1-i))
      if(i)label(g,'<',x-step/2,y,Math.min(step*.35,video?38:20),mid,500)
      const c=color(p.v),b=size*(1+a*.07)
      if(a)halo(g,{x,y},size*.98,c,a*.45)
      box(g,x-b/2,y-b*.405,b,b*.81,b*.15,c)
      label(g,p.v,x,y+b*.02,b*.59,'#050b12',700)
    }
  }
  return {plot,chain,frame,color,between,label,bg,mid,ink,mint,orange,font}
})()
