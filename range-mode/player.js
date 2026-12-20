(() => {
  const $ = id => document.getElementById(id)
  const diagram = rangeDiagram($('drawing'), $('handles'))
  const examples = [...document.querySelectorAll('header nav button')]
  const motion = matchMedia('(prefers-reduced-motion: reduce)')
  const stages = [
    ['Range', ['intro','split'], 'M8 4H4v16h4m8-16h4v16h-4M8 12h8'],
    ['Records', ['record'], 'M3 18h6v-6h6V6h6'],
    ['Lookup', ['lookup','cap','exact','seed'], 'M18 10a7 7 0 1 1-14 0 7 7 0 1 1 14 0Zm-2 5 5 6'],
    ['Left', ['left'], 'M3 17C3 4 21 4 21 17m-4-4 4 4 2-5'],
    ['Right', ['right'], 'M21 17C21 4 3 4 3 17m4-4-4 4-2-5'],
    ['Result', ['done'], 'M4 13l5 5 11-12']
  ]
  const stageOf = f => stages.findIndex(([,types])=>types.includes(f.type))
  const speeds = [1,1.5,2,.5,.75]
  let example, index, plan, counts, tied, step = 0, pin = null
  let playing = false, speed = 1, elapsed = 0, startTime = 0, timer = 0
  const frame = () => plan.frames[step]
  const final = () => plan.frames.length-1
  const mark = (k, text=k) => '<b style="color:'+diagram.color(k)+'">'+text+'</b>'
  const score = ({key,h}) => key ? mark(key,key+' × '+h) : '0'
  const interval = (a,d) => '['+a+', '+d+')'

  function describe(f) {
    const {a,d,l,z,interior,answer,saturated} = plan
    const {B,keys,cap} = index
    const {key,h,p,q,hit,offset,rise} = f
    const full = interval(l,z), middle = interval(a,d)
    const changed = interior.h && interior.key!==answer.key
    const ties = tied.map(k=>mark(k)).join(tied.length>2?', ':' and ')
    if(pin) {
      const n=counts[pin]
      return [mark(pin)+' appears '+n+(n===1?' time':' times')+' in '+full,
        'Direct count · Tap '+pin+' again to return to the query.']
    }
    switch (f.type) {
      case 'intro':
        if(a===d) return ['Scan just the fringes','Start at zero. The range contains '+(z-l)+' '+(z-l===1?'key.':'keys.')]
        if(saturated) return ['The table stops at '+cap, 'Simplified exact lookup · The interior holds '+score(interior)+'.']
        if(tied.length>1) return [ties+' tie at '+answer.h, 'Any most frequent key works. This scan keeps '+mark(answer.key)+'.']
        if(changed) return [mark(interior.key)+' leads inside. '+mark(answer.key)+' wins overall.',
          'The interior has '+score(interior)+'. Across the full range, '+mark(answer.key)+' appears '+answer.h+' times.']
        return [score(answer)+' wins the range','Only a key on a fringe can beat the interior peak of '+interior.h+'.']
      case 'split':
        return a===d ? ['Start with a count of 0','No interior remains between the block cuts. Scan the fringes directly.'] :
          ['Keep the interior '+middle,'Use the first cut after '+l+' and the last cut at or before '+z+'. Each block has '+B+' keys.']
      case 'record': {
        const {p:y,h:g,key:k}=rise
        return [mark(k)+' reaches '+g+' first at index '+y,
          'Precomputed from '+a+' · '+(g===1?'Each bar counts copies of its key so far.':'Save the index only when the highest count rises.') ]
      }
      case 'lookup':
        return f.inside ? [rise.p+' is before the cut at '+d,'The interior contains at least '+rise.h+' '+(rise.h===1?'copy':'copies')+' of '+mark(rise.key)+'.'] :
          ['Skip the record at '+rise.p, 'Index '+rise.p+' falls outside '+middle+'. All later records do too.']
      case 'cap':
        return ['At least '+cap+' in the interior','The count reached 2B. Look up the exact answer, even at equality.']
      case 'exact':
        return ['Exact interior count · '+score(f),'Simplified lookup · Read the stored answer for '+middle+' before scanning.']
      case 'seed':
        return ['Start the scans with '+score(f),'Only a fringe key can beat '+h+'. Look for '+(h+1)+' copies with a single jump.']
      case 'left':
      case 'right': {
        const dir=f.type==='left'?'forward':'back'
        const k=mark(keys[p])
        const source=k+' at '+p
        const head=offset===0 ? 'Count '+source : source+' · Try '+offset+' '+(offset===1?'copy':'copies')+' '+dir
        if(hit) return [head, (offset===0?'A zero jump counts this key.':'Index '+q+' is inside '+full+'.')+
          ' Raise the best to '+score(f)+' and retry at '+p+'.']
        return [head,(q===null?'No such copy.': 'Index '+q+' is outside '+full+'.')+' Keep '+score(f)+' and move on.']
      }
      case 'done':
        if(tied.length>1)return [ties+' tie at '+h,'The scan returns '+mark(key)+'. A tie never replaces the current leader.']
        return [score(f)+' wins '+full, changed ? 'The fringes change the winner from '+mark(interior.key)+' to '+mark(key)+'. The direct count agrees.' :
          'The direct count confirms that '+mark(key)+' is the most frequent key.']
    }
  }
  function updateButtons() {
    const label = playing ? 'Pause' : step === final() ? 'Replay' : 'Play'
    $('toggle').querySelector('use').setAttribute('href','#'+(playing?'pause':step===final()?'undo':'play'))
    $('toggle').setAttribute('aria-label', label)
    $('toggle').title=label+' (Space)'
    $('next').disabled=step===final()
    $('prev').disabled=step===0
    $('speed').textContent=speed+'×'
    $('speed').setAttribute('aria-label','Playback speed '+speed+'×')
  }
  function scene(animate=false) {
    diagram.draw(index, plan, frame(), pin, animate&&!motion.matches?610/speed:0)
  }
  function paint(animate=false) {
    const f=frame()
    const [title,detail]=describe(f)
    $('action').innerHTML=title
    $('reason').innerHTML=detail
    const current = stageOf(f)
    ;[...$('chapters').children].forEach((el,i)=>{
      if (i===current) el.setAttribute('aria-current','step')
      else el.removeAttribute('aria-current')
    })
    for (const b of $('totals').children) b.setAttribute('aria-pressed',b.dataset.key===pin)
    $('time').value=step
    $('time').setAttribute('aria-valuetext','Step '+(step+1)+' of '+(final()+1)+', '+stages[current][0]+'. '+$('action').textContent)
    $('seek').style.setProperty('--pos',step/final()*100+'%')
    ;[...$('ticks').children].forEach((el,i)=>el.classList.toggle('done',i+1<=step))
    const best = f.type==='intro' || f.type==='done' || pin
    const value=best ? plan.answer : f
    const verified=best && counts[value.key]===Math.max(...Object.values(counts))
    const label=best ? (tied.length>1?'One mode':'Mode') : f.type==='cap' || (f.type==='lookup' && f.h===index.cap) ? 'At least' : 'Best so far'
    $('answer').innerHTML='<span>'+label+'</span><strong style="color:'+diagram.color(value.key)+'">'+
      (value.key?value.key+' × '+value.h:'0')+' '+(verified?'<svg viewBox="0 0 20 20" aria-label="Matches direct count"><path d="M3 10l5 5 9-10"/></svg>':'')+'</strong>'
    updateButtons()
    scene(animate)
  }

  // A separate recount, independent of the saved rows and occurrence lists.
  for (const k of 'ABCD') {
    const b=document.createElement('button')
    b.dataset.key=k
    b.style.setProperty('--key',diagram.color(k))
    b.onclick=()=>{ pause();pin=pin===k?null:k;paint(true) }
    $('totals').append(b)
  }
  stages.forEach(([label,,icon],i)=>{
    const b=document.createElement('button')
    b.innerHTML='<svg aria-hidden="true" viewBox="0 0 24 24"><path d="'+icon+'"/></svg>'+label
    b.onclick=()=>go(plan.frames.findIndex(f=>stageOf(f)===i))
    $('chapters').append(b)
  })
  function change(l,z) {
    pause()
    plan=index.query(l,z)
    step=0;elapsed=0;pin=null
    const {a,d}=plan
    const intervalKeys=index.keys.slice(l,z)
    counts={A:0,B:0,C:0,D:0}
    for(const k of intervalKeys)counts[k]++
    tied=Object.keys(counts).filter(k=>counts[k]===Math.max(...Object.values(counts)))
    $('bounds').textContent=interval(l,z)
    $('size').textContent=index.B
    $('limit').textContent=index.cap
    for(const b of $('totals').children) {
      const k=b.dataset.key
      b.innerHTML='<b>'+k+'</b>'+counts[k]
      b.setAttribute('aria-label',k+', '+counts[k]+'. Trace positions')
      b.title='Trace '+k
    }
    for (const [id,min,max,x] of [['start',0,z-1,l],['end',l+1,index.n,z]]) {
      for(const [prop,v] of Object.entries({min,max,now:x}))$(id).setAttribute('aria-value'+prop,v)
    }
    $('time').max=final()
    $('ticks').innerHTML=plan.frames.slice(1,-1).map((_,i)=>'<i style="left:'+100*(i+1)/final()+'%"></i>').join('')
    ;[...$('chapters').children].forEach((b,i)=>b.disabled=!plan.frames.some(f=>stageOf(f)===i))
    const records=a===d?'none':plan.row.rises.map(({h,p,key})=>h+' by '+key+' at '+p).join(', ')
    $('description').textContent='Array from index zero: '+index.keys.join(', ')+'. Range '+interval(l,z)+'. Interior '+interval(a,d)+'. Saved increases: '+records+'.'
    examples.forEach((b,i)=>b.setAttribute('aria-pressed',i===example&&l===rangeExamples[i].l&&z===rangeExamples[i].z))
    paint()
  }
  function load(i) {
    const {input,B,l,z}=rangeExamples[i]
    example=i
    if(!index || index.B!==B || index.keys.join('')!==input)index=rangeIndex(input,B)
    change(l,z)
  }
  function pause() {
    if(!playing)return
    clearTimeout(timer)
    elapsed+=(performance.now()-startTime)*speed
    playing=false
    for(const a of $('drawing').getAnimations({subtree:true}))a.pause()
    updateButtons()
  }
  function schedule() {
    startTime=performance.now()
    timer=setTimeout(()=>{
      elapsed=0
      step++
      if(step===final())playing=false
      paint(true)
      if(playing)schedule()
    }, Math.max(0,frame().duration*1000-elapsed)/speed)
  }
  function toggle() {
    if(playing) return pause()
    if(pin || step===final())go(step===final()?0:step)
    playing=true
    updateButtons()
    for(const a of $('drawing').getAnimations({subtree:true}))a.play()
    schedule()
  }
  function go(i) {
    pause()
    pin=null;elapsed=0
    step=Math.min(final(),Math.max(0,i))
    paint()
  }
  for(const isLeft of [true,false]) {
    const el=$(isLeft?'start':'end')
    let drag=null
    const update=x=>{
      const {l,z}=plan
      const b=isLeft?Math.max(0,Math.min(z-1,x)):Math.min(index.n,Math.max(l+1,x))
      if(b!==(isLeft?l:z))change(isLeft?b:l,isLeft?z:b)
    }
    el.onpointerdown=e=>{
      if(e.button!==0||!e.isPrimary)return
      pause()
      el.setPointerCapture(e.pointerId)
      el.classList.add('grabbing')
      drag={id:e.pointerId,x:e.clientX,pos:isLeft?plan.l:plan.z}
    }
    el.onpointermove=e=>{
      if(drag?.id===e.pointerId)update(drag.pos+Math.round((e.clientX-drag.x)/diagram.unit()))
    }
    el.onlostpointercapture=()=>{drag=null;el.classList.remove('grabbing')}
    el.onkeydown=e=>{
      const x=isLeft?plan.l:plan.z
      const v={Home:0,End:index.n,ArrowUp:x+1,ArrowRight:x+1,ArrowDown:x-1,ArrowLeft:x-1}[e.key]
      if(v!==undefined){e.preventDefault();e.stopPropagation();update(v)}
    }
  }
  examples.forEach((b,i)=>b.onclick=()=>load(i))
  $('toggle').onclick=toggle
  $('prev').onclick=()=>go(step-1)
  $('next').onclick=()=>go(step+1)
  $('reset').onclick=()=>load(example)
  $('time').oninput=e=>go(Number(e.target.value))
  $('time').onpointerdown=pause
  $('speed').onclick=()=>{
    const resume=playing
    pause()
    speed=speeds[(speeds.indexOf(speed)+1)%speeds.length]
    updateButtons()
    if(resume)toggle()
  }
  $('help').onclick=()=>{pause();$('guide').showModal()}
  $('close').onclick=()=>$('guide').close()
  document.querySelector('.switch').ontoggle=e=>{if(e.target.open)pause()}
  document.addEventListener('keydown',e=>{
    if(e.altKey||e.ctrlKey||e.metaKey||$('guide').open||document.querySelector('.switch').open)return
    if(e.key===' ' && e.target.closest('button,summary'))return
    if(e.target===$('time') && ['ArrowRight','ArrowLeft','ArrowUp','ArrowDown','End','Home','PageUp','PageDown'].includes(e.key))return
    const keys={' ':toggle,ArrowLeft:()=>go(step-1),ArrowRight:()=>go(step+1),Home:()=>go(0),End:()=>go(final()),r:()=>load(example),'?':$('help').onclick,Escape:()=>go(step)}
    const handler=keys[e.key]
    if(typeof handler==='function'){e.preventDefault();handler()}
  })
  document.addEventListener('visibilitychange',()=>{if(document.hidden)pause()})
  motion.addEventListener('change',()=>{pause();scene()})
  load(0)
  new ResizeObserver(()=>scene()).observe($('plot'))
})()
