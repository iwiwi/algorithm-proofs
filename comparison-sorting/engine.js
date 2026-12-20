/* Executable teaching model. All branching on unknown keys goes through ask().
   A gap index is the number of chain elements preceding a key, from 0 to length. */
function permutation(n,seed){
  let a=Array.from({length:n},(_,i)=>i)
  for(let i=n-1;i>0;i--){
    seed=(Math.imul(seed,1664525)+1013904223)>>>0
    let j=Math.floor((seed/4294967296)*(i+1))
    ;[a[i],a[j]]=[a[j],a[i]]
  }
  return a
}
function trace(keys,batches=true){
  const n=keys.length, order=[],queue=keys.map((_,i)=>i), pending=[], steps=[], rel=[]
  let count=0,batch=0,chapter=0
  function save(event,detail='',pair=[],extra={}){
    steps.push({order:[...order],queue:[...queue],pending:pending.map(p=>({...p})),count,batch,chapter,event,detail,pair,...extra})
  }
  function ask(i,j){count++;return keys[i]<keys[j] ? [i,j] : [j,i]}
  function propagate(){
    // A known x<y gives weakly ordered gap indices, even in the same gap.
    for(let pass=0;pass<pending.length;pass++)
      for(let [x,y] of rel){
        if(!pending.includes(x)||!pending.includes(y)) continue
        x.hi=Math.min(x.hi,y.hi); y.lo=Math.max(x.lo,y.lo)
      }
  }
  function comparePivot(p,i){
    let pivot=order[i],a=ask(p.id,pivot)
    if(a[0]===p.id) p.hi=i
    else p.lo=i+1
    propagate()
    save('pivot','',a)
  }
  function load(k){
    rel.length=0
    for(let i=0;i<k;i++)pending.push({id:queue.shift(),lo:0,hi:order.length,shift:0,slot:i})
    save('load')
  }
  function finish(p,type){
    save('pick',type,[p.id])
    while(p.lo<p.hi) comparePivot(p,(p.lo+p.hi)>>1)
    const b=p.lo
    order.splice(b,0,p.id);pending.splice(pending.indexOf(p),1)
    let grows=0,shifts=0
    const before=pending.map(q=>[q.lo,q.hi])
    for(const q of pending){
      if(b<q.lo){q.lo++;q.hi++}
      else if(b<=q.hi)q.hi++
      for(let [x,y] of rel){
        if(x===p&&y===q) q.lo=Math.max(q.lo,b+1)
        if(y===p&&x===q) q.hi=Math.min(q.hi,b)
      }
    }
    propagate()
    pending.forEach((q,i)=>{
      const [lo,hi]=before[i]
      if(q.hi-q.lo>hi-lo){q.shift++;grows++}
      if(q.lo===lo+1&&q.hi===hi+1)shifts++
    })
    save('insert',type,[p.id],{gap:b,grows,shifts})
  }
  function single(){load(1);finish(pending[0],'one')}
  function local(){
    while(pending.length){
      const ready=pending.find(p=>p.hi-p.lo<2)
      if(ready){finish(ready,'ready');continue}
      const active=pending.filter(p=>p.shift<2).sort((a,b)=>(a.hi-a.lo)-(b.hi-b.lo))
      let a,b
      for(let x of active){
        let y=active.find(y=>x!==y&&x.lo===y.lo&&x.hi===y.hi&&!rel.some(v=>v.includes(x)&&v.includes(y)))
        if(y){a=x;b=y;break}
      }
      if(!b){
        save('clean')
        while(pending.length) finish(pending[0],'clean')
        break
      }
      save('focus','',[a.id,b.id])
      const answer=ask(a.id,b.id)
      if(answer[0]!==a.id)[a,b]=[b,a]
      rel.push([a,b]);save('pair','',answer)
      const k=(a.lo+a.hi)>>1
      comparePivot(a,k)
      if(b.lo<=k&&b.hi>k)comparePivot(b,k)
    }
  }
  save('start')
  chapter=1
  for(let i=0;i<(batches?Math.min(n,8):n);i++)single()
  if(batches){
    while(queue.length>=7){
      batch++;chapter=1+batch
      load(7);local()
    }
    chapter=5
    while(queue.length) single()
  }
  chapter=6;save('end')
  return steps
}
if(typeof module!='undefined') module.exports={trace,permutation}
