(() => {
'use strict'
const $=s=>document.querySelector(s), $$=s=>Array.from(document.querySelectorAll(s))
const colors={A:'#ff826a',B:'#6bbfff',C:'#bd9aff',D:'#ffcc71',M:'#98f5df',N:'#bac6d4'}
const hue=(key,text=key)=>'<b style="color:'+colors[key]+'">'+text+'</b>'
const pair=(k,h)=>hue(k,k+' × '+h)
const arr=(n,fn)=>Array.from({length:n},(_,i)=>fn(i))
const arrow='<span class="arrow">→</span>'
const row=buildRow('DCADBABCBDBBACAA')
const {input,blocks,records,path}=row
const innerRow=buildRow(input,4,4)
const scene=$('#scene'),deck=$('#target'),slider=$('#end'),seek=$('#time'),toggle=$('#toggle')
const reduced=matchMedia('(prefers-reduced-motion: reduce)')
const steps=[]
function chapter(c,acts){
  acts.forEach((frames,a)=>frames.forEach(([id,ms=2900])=>steps.push({id,c,a,ms})))
}
chapter(0,[
  [['open',2900],['one',1850],['two',1850],['flat',2150],['fill',2950]],
  [['blocks',3400],['pairsCost',3100]]
])
chapter(1,[
  [['unary',2900],['zero',2750],['double',2850]],
  [['bits',3000],['decode',3400],['unaryCost',3000]]
])
chapter(2,[
  [['positions',3050],['save2',2300],['save3',2300],['save4',2850]],
  [['lookup',3000],['read',3000],['compare',3800]],
  [['wide',3100],['half',3300],['tiny',3500]]
])
chapter(3,[
  [['limit',3400],['coarse',3000],['first',3500]],
  [['edges',3500],['three',3500]],
  [['drop',3250],['restore',3400]]
])
const at=id=>steps.findIndex(t=>t.id===id)
let pos=0,want=10,bigEnd=14,mask=7,speed=1,playing=false,clock,began=0,elapsed=0
let picture,previous=null
function pushTitle(title,body,answer,extra){
  $('#speech h2').innerHTML=title
  $('#speech p').innerHTML=body
  $('#outcome').innerHTML=answer
  $('#extra').innerHTML=extra
}
const equal=(n,str)=>n+' '+str+(n===1?'':'s')
const ordinal=n=>['','first','second','third','fourth','fifth','sixth','seventh'][n]
function bitGroup(block,i,marked){
  return block.bits.split('').map((bit,j)=>bit==='1'
    ?'<span class="bit '+(marked&&j===block.rise-1?'mark':'')+'">1</span>':'<i>0</i>').join('')
}
function packet(i,key,text,label,on,off,to,extra='',access=''){
  return '<button class="packet '+(on?'on ':'')+(off?'off':'')+'" style="--key:'+colors[key]+'" id="s'+i+'" data-to="'+to+'" '+access+'>'+
      '<span class="slot '+extra+'">'+text+'</span><span class="lbl">'+label+'</span></button>'
}
function setupSource(d,lo,hi,bright,stride){
  slider.min=steps[pos].c===3?12:4
  slider.value=d
  slider.setAttribute('aria-valuetext','Range from 2 to '+d+', excluding '+d)
  scene.style.setProperty('--end',d*100/input.length+'%')
  $('#handle span').textContent=d
  const a=$('#array')
  const data=lo===2?row:innerRow
  const {heights}=data
  if(a.dataset.start!==String(lo)){
    a.dataset.start=lo
    a.innerHTML=[...input].map((k,p)=>{
    const count=p>=lo?'<div class="stem" style="--frac:'+heights[p]/5+'"><b>'+heights[p]+'</b></div>':''
    return '<div role="listitem" aria-label="Index '+p+', '+k+(count?', count '+heights[p]:'')+'" class="key" id="k'+p+'" style="--key:'+colors[k]+'"><div class="hist">'+count+'</div><span class="idx">'+p+'</span><span class="tile">'+k+'</span></div>'
  }).join('')
  }
  ;[...a.children].forEach((cell,p)=>{
    cell.classList.toggle('fade',p<lo||p>=hi)
    cell.classList.toggle('focus',bright.includes(p))
    cell.classList.toggle('divider',p%stride===stride-1&&p!==15)
  })
}
function render({id,c,a},animate){
  const active=document.activeElement
  const focus=active.closest('#target button')?.id
  const space=c===2&&a===2
  $('#source').hidden=deck.hidden=$('#lines').hidden=space
  $('#space').hidden=!space
  $('#lines').style.display=$('#stairs').style.display=space?'none':''
  const shown={one:4,two:6,flat:8,fill:16,unary:6,zero:8,double:12,positions:4,save2:6,save3:10,save4:12}
  const d=shown[id]??(c===3?bigEnd:want)
  const n=(d-2)/2, selected=blocks[n-1], r=row.read(d), u=row.unary(d)
  const range='[2, '+d+')', ans=pair(selected.key,selected.h), readout=range+arrow+ans
  const links=[],bright=[]
  let lo=2,hi=d,markup='',stride=2
  const link=(p,i,key,lit=true,back=false,span=0)=>links.push({p,i,key,lit,back,span})
  const faces=(k,h)=>k+'<i>×</i>'+h
  const endLabel=v=>'<i>End</i>'+v
  const slotLabel=h=>'<i>Peak</i>'+h
  const call=(h,t,o=readout,e='Drag the right cut')=>pushTitle(h,t,o,e)
  if(space) {
    renderSpace(id,animate)
    picture=null
  } else if(c<=1) {
    const reading=a===1
    const isBit=c===1
    const found=isBit&&id!=='bits'&&reading
    const head=isBit?u.which:n-1
    let highlight=reading?[selected.p]:[]
    if(id==='open'){
      call('Which key appears most?', 'Start at index 2. Save the winner and its count at each block end.', readout,'Drag the right cut · 2 keys per block')
      highlight=[selected.p]
    }
    if(id==='one')call('Save the first winner',hue('A')+' and '+hue('D')+' tie at one. Keep the first key to reach it.',readout,'End 4')
    if(id==='two')call('A sets a new peak','At index 5, the second '+hue('A')+' raises the peak from 1 to 2.',readout,'End 6')
    if(id==='flat')call('The next block changes nothing',hue('B')+' catches up. We store '+pair('A',2)+' again.',readout,'End 8')
    if(id==='fill')call('One answer per block end','Build a row like this for every starting block.', '7 ends'+arrow+'7 pairs','This row starts at 2')
    if(id==='blocks')call('Read one cell','The cell under end '+d+' already holds the answer for '+range+'.',readout,'Try another end cut')
    if(id==='pairsCost')call('Smaller blocks, more pairs','Halve the block size to scan shorter edges. The table doubles in both directions.', 's × s'+arrow+'s² cells','s = number of blocks')
    if(id==='unary')call('Unary differences · STACS ’12','Write '+hue('M','1')+' for each rise in the peak, then <b>0</b> to close the block.','1, 2'+arrow+'10 10','Chan et al. · STACS ’12')
    if(id==='zero')call('No rise? Just a zero.','From end 6 to end 8 the peak stays at 2. Only the block ends.','2 − 2 = 0'+arrow+'0','Unary differences')
    if(id==='double')call('Two rises in one block','The peak climbs from 3 to 5. Write two ones and the closing zero.', '5 − 3 = 2'+arrow+hue('B','11')+'0','Unary differences')
    if(id==='bits')call('Count the ones','Stop at the '+ordinal(n)+' zero for end '+d+'. The '+equal(u.h,'one')+' '+(u.h===1?'gives':'give')+' the peak.',range+arrow+'Peak '+u.h,'Read '+equal(n,'group'))
    if(id==='decode'){
      const [p,q]=[u.found.block,u.found.block+2]
      call('The last 1 locates a block','Check the keys in ['+p+', '+q+') over '+range+'. '+pair(u.key,u.h)+' wins.',readout,'Last rise · end '+q)
    }
    if(id==='unaryCost')call('At most 16 bits for this row','With 8 blocks, set aside keys with over 8 copies. Each row has at most 8 ones and 8 zeros.', '5 ones + 7 zeros','s = 8 blocks · 12 bits here')
    if(!reading&&id!=='open')highlight=isBit?arr(2,j=>d-2+j):[selected.p]
    if(found)highlight=[u.found.block,u.found.block+1]
    if(id==='bits')highlight=[]
    if(id==='unaryCost')highlight=[]
    bright.push(...highlight)
    markup='<div class="deck">'+blocks.map((b,i)=>{
      const isOn=id==='unaryCost'?false:id==='bits'?i<n:found?i===head:i===n-1
      const passed=i>=n&&id!=='unaryCost'
      const ghost=passed||(id==='blocks'||id==='pairsCost')&&i!==n-1
      const value=isBit?bitGroup(b,i,found&&i===head):faces(b.key,b.h)
      const key=isBit&&!b.rise?'N':b.key
      if(!passed||id==='open'){
        const lit=found?i===head:isOn||(!reading&&i<n)
        if(isBit)link(b.end-2,i,key,lit,found,2)
        else link(b.p,i,b.key,lit,reading)
      }
      return packet(i,key,value,endLabel(b.end),isOn,ghost,b.end,isBit?'code':'',
        'aria-label="End '+b.end+', '+(isBit?'bits '+b.bits:b.key+' occurs '+b.h+' times')+'"')
    }).join('')+'</div>'
  } else if(id==='compare'){
    const sat=r.saturated
    const message=sat?'The pair and the ones give '+selected.h+'. Four positions only prove a lower bound.':equal(u.h,'one')+' and '+equal(r.h,'position')+' below '+d+'. Both recover the same peak.'
    call('Three ways to read one range',message,readout,'Tap a row to replay its lookup')
    bright.push(r.p)
    const cell=(k,content,on,faint)=>'<span class="chip '+(on?'on ':'')+(faint?'off':'')+'" style="--key:'+colors[k]+'">'+content+'</span>'
    const track=(i,title,html)=>'<button class="track" data-code="'+i+'"><strong>'+title+'</strong>'+html+'</button>'
    markup=track(0,'Pairs',blocks.map((b,i)=>cell(b.key,faces(b.key,b.h),i===n-1,i>=n)).join(''))+
      track(1,'Unary',blocks.map((b,i)=>cell(b.rise?b.key:'N',bitGroup(b,i,i===u.which),i===u.which,i>=n)).join(''))+
      track(2,'Positions',records.map(v=>cell(v.key,v.p,r.h===v.h,v.p>=d)).join('')+
        '<small>'+(sat?'≥ '+r.h:'Slot '+r.h+' → '+hue(r.key))+'</small>')
  } else if(c===2||id==='limit'){
    const query=a===1||id==='limit'
    const last=id==='read'||id==='limit'
    const partial=r.saturated
    if(id==='positions')call('Save where the peak first rises','The first '+hue('A')+' is at index 2. Save <b>2</b> in the slot for peak 1.','Peak 1'+arrow+'Index 2','2B = 4 slots per row')
    if(id==='save2')call('Where did we first reach 2?',hue('A')+' reaches two copies at index 5. A later tie adds nothing.','Peak 2'+arrow+'Index 5','2B = 4 slots per row')
    if(id==='save3')call('A new leader at index 8','The third '+hue('B')+' sets a record. Save its position in slot 3.', 'Peak 3'+arrow+'Index 8','2B = 4 slots per row')
    if(id==='save4')call('Only twice the block size','Two keys per block give four slots. Index 10 fills the last one. The fifth '+hue('B')+' goes unrecorded.', 'Peak 4'+arrow+'Index 10','2 × 2 = 4 slots')
    if(id==='lookup'||id==='read'){
      if(partial)call('All four slots qualify','Every saved index is below '+d+'. The row only tells us that the peak is at least 4.',range+arrow+'≥ 4','See High counts')
      else if(!last)call('Which positions fit?','Take the last index strictly below '+d+'. That’s '+hue(r.key,r.p)+' in slot '+r.h+'.',range+arrow+'Slot '+r.h,'Try another end cut')
      else call('One position gives both answers','Slot '+r.h+' gives the count. Follow index '+r.p+' back to '+hue(r.key)+' for the key.',readout,'Slot '+r.h+' → index '+r.p)
    }
    if(id==='limit')call('Four records. How many copies?','Set the end to '+d+'. The last slot still says “at least 4”. We need an exact count.',range+arrow+'≥ 4','2B = 4 slots')
    bright.push(...(query?[r.p]:r.slots.map(v=>v.p)))
    markup='<div class="deck four">'+records.map(({key,p,h},i)=>{
      const used=p<d
      if(used)link(p,i,key,!query||r.p===p,last)
      const end=2*Math.floor(p/2)+2
      return packet(i,key,p,slotLabel(h),used&&p===r.p,!used,end,'','aria-label="Peak '+h+', index '+p+'. Query through end '+end+'"')
    }).join('')+'</div>'
  } else {
    const lay=row.layer(d)
    stride=4
    if(a===0){
      lo=lay.a;hi=lay.d
      const chosen=lay.first
      if(id==='coarse')call('Look inside wider blocks','Use blocks of four. Trim the edges of '+range+' to get ['+lo+', '+hi+').','Inner peak'+arrow+lay.peak,'One frequency layer')
      else call('Find the first cut at peak '+lay.peak,'End '+chosen+' gets there first. Its preceding block must contain an inner winner.', 'Block ['+(chosen-4)+', '+chosen+')','First cut · '+chosen)
      if(id==='first')bright.push(...arr(4,i=>chosen-4+i))
      markup='<div class="deck three">'+path.map(({d:v,h},i)=>{
        const used=v<=hi,on=v===chosen
        if(used)link(v-4,i,'B',on,id==='first',4)
        return packet(i,'B','<span class="pill"><i>Peak</i>'+h+'</span>',endLabel(v),on,!used,Math.max(12,v),'','aria-label="Inner peak '+h+' at cut '+v+'. Show its block"')
      }).join('')+'</div>'
    }else{
      const calls=lay.calls
      const win=calls.filter((v,i)=>mask&(1<<i)).sort((x,y)=>y.h-x.h)[0]
      const correct=win?.h===selected.h
      const got=win?pair(win.key,win.h):'—'
      const checked='Direct count　'+ans
      const names=['Left edge','First peak','Right edge']
      const given=id==='drop'||id==='edges'?5:7
      if(mask!==given){
        if(!win)call('All searches are off','Switch on a block to test its keys. A direct count gives '+ans+'.','No candidates',checked)
        else if(!correct)call('The winner slipped through','The best remaining count is '+win.h+'. A direct count finds '+ans+'.',got+arrow+ans,checked)
        else call('The count still matches','These searches find '+got+'. Try turning off another block.',range+arrow+got,checked)
      }else if(d===16&&id!=='drop')call('A and B tie at five','The left edge finds '+pair('A',5)+'. The inner block finds '+pair('B',5)+'. Either is a mode.',range+arrow+got,checked)
      else if(id==='edges')call('Try the two edges first','Score their keys over '+range+'. The best edge count is '+win.h+'.','Edges'+arrow+got,'Scored on the full range')
      else if(id==='three')call('Add the first peak block','Score its keys over ['+lay.a+', '+lay.first+'). This inner prefix proves '+pair(calls[1].key,calls[1].h)+'.',range+arrow+got,checked)
      else if(id==='drop'){
        if(correct)call('The edges suffice here','They also find '+got+'. Drag the end to 14 to see the missing block matter.',range+arrow+got,checked)
        else call('What if we skip the middle?','The edge searches find only '+win.h+'. The full range actually contains '+selected.h+' copies of '+hue(selected.key)+'.',got+arrow+ans,checked)
      }else call('Three searches recover the peak','If the peak drops inside, an edge holds a winner. Otherwise the first peak block does.',range+arrow+got,checked)
      if(win)bright.push(...win.hits)
      markup='<div class="trio">'+calls.map((v,i)=>{
        const on=!!(mask&(1<<i))
        if(on)link(v.block,i,v.key,true,false,4)
        return '<button id="s'+i+'" data-pick="'+i+'" aria-pressed="'+on+'" class="packet '+(on?'on':'off')+'" style="--key:'+colors[v.key]+'">'+
          '<span class="lbl">'+names[i]+'</span><span class="slot">'+faces(v.key,v.h)+'</span><small>['+v.l+', '+v.r+')</small></button>'
      }).join('')+'</div>'
    }
  }
  if(!space){
    deck.classList.toggle('compare',id==='compare')
    deck.classList.toggle('writing',a===0&&c!==3&&id!=='open')
    setupSource(d,lo,hi,bright,stride)
    deck.innerHTML=markup
    deck.setAttribute('aria-label',id==='compare'?'Compare the three rows':c===0?'Winners by end cut':c===1?'Unary differences by end cut':c===2||id==='limit'?'First position at each peak':a===0?'Inner peak by end cut':'Toggle candidate searches')
    if(focus)$('#'+focus)?.focus({preventScroll:true})
    picture={lo,hi,links,id,d}
    drawLines(animate)
    if(animate){
      const packets=$$('.packet.on .slot')
      for(const [i,packet] of packets.entries())packet.animate([{opacity:.38,transform:'translateY(-5px)'},{opacity:1,transform:'none'}],{duration:400,delay:80*i,easing:'ease-out',fill:'backwards'})
      const first=previous?.lo===lo?previous.d:lo
      for(let i=first;i<d;i++){
        const bar=$('#k'+i+' .stem')
        if(bar&&!bar.closest('.fade'))bar.animate([{opacity:.2,clipPath:'inset(100% 0 -30px)'},{opacity:1,clipPath:'inset(-36px -15px -30px)'}],{duration:390,delay:34*(i-first),easing:'ease-out',fill:'backwards'})
      }
    }
  }
  previous=space?null:picture
}

function drawLines(animate=false){
  if(!picture)return
  const {lo,hi,links}=picture
  const {tops,heights}=lo===2?row:innerRow
  const bounds=scene.getBoundingClientRect(), unit=bounds.width/16
  const rect=s=>$(s).getBoundingClientRect()
  const bottom=rect('#k0 .tile').bottom-bounds.top
  const starts=arr(16,i=>(i+.5)*unit)
  const yTop=i=>rect('#k'+i+' .stem').top-bounds.top-2
  let svg=''
  // Each horizontal segment sits just above the current record. Lift the path
  // at the first copy of a new record, keeping the count labels unobstructed.
  const topAt=[]
  const stepHeight=rect('#k'+lo+' .hist').bottom-rect('#k'+lo+' .stem').top
  for(let p=lo;p<16;p++)topAt[p]=yTop(p)-(tops[p]-heights[p])*stepHeight
  function stair(start,end,op){
    if(start>=end)return
    let path='M'+(unit*start)+' '+topAt[start]
    for(let p=start;p<end;p++){
      if(p>start&&tops[p]!==tops[p-1])path+='V'+topAt[p]
      path+='H'+(unit*(p+1))
    }
    svg+='<path d="'+path+'" fill="none" stroke="#d4e1f4" stroke-opacity="'+op+'" stroke-width="1.2" stroke-linejoin="round"/>'
  }
  stair(lo,hi,.63);stair(hi,16,.15)
  $('#stairs').innerHTML=svg
  svg=''
  // Draw the current right boundary in the gap between keys.
  const axis=rect('#handle')
  svg+='<path d="M'+(picture.d*unit)+' '+(axis.bottom-bounds.top+4)+'V'+bottom+'" stroke="#98f5df" stroke-dasharray="3 4" opacity=".56"/>'
  const glow=unit<35?1.7:2.35
  for(const {p,i,key,lit,back,span} of [...links].sort((a,b)=>a.lit-b.lit)){
    const r=rect('#s'+i+' '+(deck.querySelector('.trio')?'.lbl':'.slot'))
    const x0=span?(p+span/2)*unit:starts[p], x1=(r.left+r.right)/2-bounds.left
    const y0=bottom+(span?12:3),y1=r.top-bounds.top-5
    const x=back?x1:x0, y=back?y1:y0, u=back?x0:x1, v=back?y0:y1
    const bend=(v-y)*.48, c=colors[key]
    const path='M'+x+' '+y+'C'+x+' '+(y+bend)+' '+u+' '+(v-bend)+' '+u+' '+v
    const opacity=lit?1:.19
    svg+='<g fill="'+c+'" opacity="'+opacity+'">'
    if(span){
      const l=unit*p+3,r=unit*(p+span)-3
      svg+='<path d="M'+l+' '+(y0-6)+'v3q0 3 3 3H'+(r-3)+'q3 0 3 -3v-3" fill="none" stroke="'+c+'" stroke-width="1.25"/>'
    }
    if(lit)svg+='<path d="'+path+'" stroke="'+c+'" opacity=".23" stroke-width="6" fill="none" style="filter:blur(4px)"/>'
    svg+='<path class="'+(lit?'flow':'')+'" d="'+path+'" stroke="'+c+'" stroke-width="'+(lit?glow:1.15)+'" fill="none" pathLength="1"/>'
    svg+='<circle cx="'+x+'" cy="'+y+'" r="'+(lit?3:2)+'"/><circle class="'+(lit?'landing':'')+'" cx="'+u+'" cy="'+v+'" r="'+(lit?3:2)+'"/></g>'
  }
  $('#lines').innerHTML=svg
  if(animate){
    $$('.flow').forEach((el,i)=>{
      el.style.strokeDasharray='1'
      el.animate([{strokeDashoffset:1},{strokeDashoffset:0}],{duration:480,delay:52*i,easing:'ease-in-out',fill:'backwards'})
    })
    $$('.landing').forEach((el,i)=>el.animate([{opacity:0},{opacity:1}],{duration:110,delay:52*i+390,fill:'backwards'}))
  }
}

const dimensions=[16,8,4]
let priorSize=0
function renderSpace(id,animate){
  const idx=['wide','half','tiny'].indexOf(id)
  const B=dimensions[idx],n=512,s=n/B
  const mats=[['Counts',s,'B'],['Unary',s/8,'C'],['Positions',2*B,'A']]
  const titles=['Compare the space','Half the block size, four times the area','Same space for positions']
  const sub=['Start with 512 keys. Each square of the grid is one 16-bit word. Halve the block size below.',
    'The first two tables grow both ways. Positions need twice the rows but half the columns.',
    'Twice as many rows, half as many slots per row. But what if all the slots fill up?']
  pushTitle(titles[idx],sub[idx],'n = 512'+arrow+'2n positions','Table budgets only · 16-bit words')
  $('#grids').innerHTML=mats.map(([name,cols,k],i)=>{
    const color=colors[k]
    return '<div class="area" style="--key:'+color+'"><h3>'+name+'</h3>'+
      '<svg viewBox="0 0 136 136" aria-hidden="true"><defs><pattern id="dots'+i+'" width="1" height="1" patternUnits="userSpaceOnUse"><rect width=".79" height=".79" fill="'+color+'"/></pattern></defs>'+
      '<rect x="4" y="4" width="128" height="128" stroke="#27303d" stroke-width=".5" stroke-dasharray="1.5 2" fill="none"/>'+
      '<rect class="field" x="'+(68-cols/2)+'" y="'+(132-s)+'" width="'+cols+'" height="'+s+'" fill="url(#dots'+i+')"/></svg>'+
      '<span>'+s+' × '+cols+'</span><strong>'+(cols*s).toLocaleString('en-US')+'</strong><small>'+(idx===0?'words':i===2?'unchanged':idx===1?'4× original':'16× original')+'</small></div>'
  }).join('')
  if(animate&&priorSize&&priorSize!==B){
    $$('.field').forEach((el,i)=>{
      const scale=B/priorSize, x=i===2?1/scale:scale
      // Morph the actual rectangle. The grid pattern remains fixed in user units.
      const oldWidth=mats[i][1]*x, oldHeight=s*scale, cols=mats[i][1]
      const keyframes=arr(35,j=>{
        const t=j/34, f=t*t*(3-2*t)
        const h=oldHeight*Math.pow(s/oldHeight,f)
        const w=i===2?2*n/h:oldWidth*Math.pow(cols/oldWidth,f)
        return {x:(68-w/2)+'px',y:(132-h)+'px',width:w+'px',height:h+'px'}
      })
      el.animate(keyframes,{duration:800})
    })
  }
  priorSize=B
  $$('[data-size]').forEach((el,i)=>el.setAttribute('aria-pressed',idx===i))
}
function sync(){
  const frame=steps[pos],{c,a}=frame
  const action=playing?'Pause':pos===steps.length-1?'Replay':'Play'
  toggle.title=action+' (Space)'
  toggle.setAttribute('aria-label',action)
  toggle.querySelector('use').setAttribute('href','#'+(playing?'pause':action==='Play'?'play':'undo'))
  $('#prev').disabled=pos===0
  $('#next').disabled=pos===steps.length-1
  $('#speed').textContent=speed+'×'
  $('#speed').setAttribute('aria-label','Speed '+speed+' times')
  $('#page').textContent=(pos+1)+' / '+steps.length
  $('#seek').style.setProperty('--pos',100*pos/(steps.length-1)+'%')
  seek.value=pos
  seek.setAttribute('aria-valuetext','Step '+(pos+1)+' of '+steps.length+', '+$('#speech h2').textContent)
  $$('#ticks i').forEach((e,i)=>e.classList.toggle('done',i+1<=pos))
  $$('[data-ch]').forEach((b,i)=>b.setAttribute('aria-pressed',c===i))
  $$('[data-act]').forEach((b,i)=>{
    b.setAttribute('aria-pressed',a===i)
    if(i===2)b.textContent=c===3?'Test':'Space'
  })
}
function draw(animate){
  if(steps[pos].a!==2||steps[pos].c!==2)priorSize=0
  render(steps[pos],animate&&!reduced.matches)
  sync()
}
function move(next,animate=true,keep=false){
  pos=Math.min(Math.max(0,next),steps.length-1)
  elapsed=0
  if(!keep)mask=['drop','edges'].includes(steps[pos].id)?5:7
  draw(animate)
}
function pause(){
  if(!playing)return
  clearTimeout(clock)
  elapsed+=(performance.now()-began)*speed
  playing=false
  scene.getAnimations({subtree:true}).forEach(anim=>anim.pause())
  sync()
}
function go(next,animate=true,keep=false){pause();move(next,animate,keep)}
function jump(id){go(at(id))}
function schedule(){
  began=performance.now()
  clock=setTimeout(()=>{
    if(pos+1===steps.length-1)playing=false
    move(pos+1)
    if(playing)schedule()
  },Math.max(0,(steps[pos].ms-elapsed)/speed))
}
function play(){
  if(playing)return pause()
  if(pos===steps.length-1)reset()
  playing=true
  scene.getAnimations({subtree:true}).forEach(anim=>anim.play())
  sync()
  schedule()
}
function reset(){
  want=10;bigEnd=14
  go(0,false)
}
function changeChapter(i){
  const {a,c}=steps[pos]
  const carry=a===1&&c!==i
  if(c===3&&carry)want=bigEnd
  if(i===3)bigEnd=want>=12?want:14
  jump((carry?['blocks','decode','read','three']:['open','unary','positions','limit'])[i])
}
function changeCut(end,animate=false){
  const {c,a,id}=steps[pos]
  if(c===3){
    bigEnd=Math.min(16,Math.max(12,end))
    go(a===0&&id!=='limit'?at('first'):pos,animate,a!==0)
  }else{
    want=Math.min(16,Math.max(4,end))
    go(at(id==='compare'?'compare':['blocks',id==='bits'?'bits':'decode','read'][c]),animate)
  }
}
$$('[data-ch]').forEach((b,i)=>b.onclick=()=>changeChapter(i))
$$('[data-act]').forEach((b,i)=>b.onclick=()=>{
  const c=steps[pos].c
  if(i===2&&c!==3)return jump('wide')
  jump([['open','blocks'],['unary','bits'],['positions','lookup'],['limit','edges','drop']][c][i])
})
$$('[data-size]').forEach((b,i)=>b.onclick=()=>jump(['wide','half','tiny'][i]))
deck.onclick=e=>{
  const btn=e.target.closest('button')
  if(!btn)return
  if(btn.hasAttribute('data-code')){
    jump(['blocks','decode','read'][+btn.dataset.code])
  }else if(btn.hasAttribute('data-pick')){
    mask^=1<<Number(btn.dataset.pick)
    go(pos,true,true)
  }else if(steps[pos].c===3&&steps[pos].id!=='limit'){
    if(btn.id==='s0'){
      pause()
      const low=row.path[0]
      pushTitle('The inner peak starts at '+low.h,'In [4, 8), '+pair('B',low.h)+' leads. The next block raises the peak to 5.','Inner cut'+arrow+'8','First block')
      $$('#array .key').forEach((el,i)=>{el.classList.toggle('focus',4<=i&&i<8);el.classList.toggle('fade',i<4||i>=8)})
      $$('#target .packet').forEach((el,i)=>{el.classList.toggle('on',i===0);el.classList.toggle('off',i!==0)})
      picture.hi=8
      picture.links=[{p:4,i:0,key:'B',lit:true,back:true,span:4}]
      drawLines(!reduced.matches);sync()
    }else {bigEnd=+btn.dataset.to;jump('first')}
  }else{
    if(steps[pos].id==='limit'){want=+btn.dataset.to;jump('read')}
    else changeCut(+btn.dataset.to,true)
  }
}
let drag=null
function snap(e){
  const r=$('#array').getBoundingClientRect()
  const end=Math.round(8*(e.clientX-r.left)/r.width)*2
  const next=Math.min(16,Math.max(Number(slider.min),end))
  if(next!==+slider.value||steps[pos].a===0&&steps[pos].c!==3)changeCut(next)
}
slider.onpointerdown=e=>{
  if(!e.isPrimary||e.button!==0)return
  e.preventDefault();pause()
  drag=e.pointerId;slider.setPointerCapture(drag);snap(e)
}
slider.onpointermove=e=>{if(e.pointerId===drag)snap(e)}
slider.onlostpointercapture=()=>drag=null
slider.oninput=()=>changeCut(+slider.value)
slider.onkeydown=e=>{
  const next={ArrowLeft:-2,ArrowRight:2,ArrowUp:2,ArrowDown:-2,Home:-16,End:16}[e.key]
  if(next!==undefined){e.preventDefault();changeCut(+slider.value+next)}
}
seek.max=steps.length-1
$('#ticks').innerHTML=steps.map((f,i)=>i&&i<steps.length-1?'<i class="'+(steps[i-1].c!==f.c?'stop':'')+'" style="left:'+100*i/(steps.length-1)+'%"></i>':'').join('')
seek.oninput=()=>go(+seek.value,false)
seek.onpointerdown=pause
$('#prev').onclick=()=>go(pos-1,false)
$('#next').onclick=()=>go(pos+1)
$('#reset').onclick=reset
toggle.onclick=play
$('#speed').onclick=()=>{
  const resume=playing
  pause()
  speed=({1:1.5,1.5:2,2:.5,.5:1})[speed]
  if(resume)play()
  else sync()
}
$('#help').onclick=()=>{pause();$('#guide').showModal()}
$('#close').onclick=()=>$('#guide').close()
$('.switch').ontoggle=()=>{if($('.switch').open)pause()}
document.addEventListener('keydown',e=>{
  if(e.metaKey||e.altKey||e.ctrlKey||$('.switch').open||$('#guide').open)return
  if(e.key===' '&&e.target.closest('button,summary'))return
  if(e.target.closest('input')&&/^(Arrow|Home|End|Page)/.test(e.key))return
  const action={' ':play,ArrowRight:()=>go(pos+1),ArrowLeft:()=>go(pos-1,false),Home:()=>go(0),End:()=>go(steps.length-1),r:reset,'?':$('#help').onclick}[e.key]
  if(/^[1234]$/.test(e.key)){e.preventDefault();changeChapter(+e.key-1)}
  else if(action){e.preventDefault();action()}
})
document.addEventListener('visibilitychange',()=>{if(document.hidden)pause()})
reduced.addEventListener('change',()=>{pause();draw(false)})
new ResizeObserver(()=>drawLines(false)).observe(scene)
const init=()=>go(Math.max(0,at(location.hash.slice(1))),false)
window.addEventListener('hashchange',init)
init()
})()
