/* Exact toy model. IDs belong to positions through a replacement, never to values. */
const LIS = (() => {
  const capacity=16, maxKey=12
  const initial=[1,5,2,7,3,8,4,10,6,11,9,12]
  const demo=[
    {type:'insert',i:2,v:6},
    {type:'replace',i:2,v:5},
    {type:'delete',i:10},
    {type:'replace',i:8,v:5},
    {type:'insert',i:10,v:8}
  ]
  // For each length store the smallest possible last key. Equality replaces.
  function feed(front, word) {
    const f=front.slice()
    for(const {v} of word) {
      let l=0,r=f.length
      while(l<r) {const m=(l+r)>>1; if(f[m]<v) l=m+1; else r=m}
      f[l]=v
    }
    return f
  }
  // Separate illustration only. Maximize shared identities, then prefer a
  // smaller final key. Stable scan order settles equal endpoints.
  function witness(a, previous) {
    const keep=new Set(previous.map(x=>x.id)), best=[]
    const empty={path:[],score:0}
    const better=(x,y)=>x.path.length!==y.path.length?x.path.length>y.path.length:
      x.score!==y.score?x.score>y.score:x.path.at(-1)?.v<y.path.at(-1)?.v
    let result=empty
    for(const x of a){
      let p=empty
      for(const y of best) if(y.path.at(-1).v<x.v && better(y,p))p=y
      const b={path:p.path.concat(x),score:p.score+Number(keep.has(x.id))}
      best.push(b)
      if(better(b,result))result=b
    }
    return result.path
  }
  function fronts(blocks){
    let f=[]
    return blocks.map(b=>f=feed(f,b))
  }
  function create(blocks,next,prev=[],passes=[],edit=null){
    const a=blocks.flat(), f=fronts(blocks), path=witness(a,prev)
    return {a,blocks,next,path,f,len:f.at(-1).length,passes,edit}
  }
  function start(values=initial){
    const a=values.map((v,id)=>({id,v}))
    return create([a.slice(0,4),a.slice(4,8),a.slice(8)],a.length)
  }
  function patch(orig, i, add) {
    const before=fronts(orig), blocks=orig.map(b=>b.slice())
    let k=0,j=i
    while(add ? j>blocks[k].length : j>=blocks[k].length) j-=blocks[k++].length
    const w=blocks[k],x=add||w[j], u=w.slice(0,j), v=w.slice(j+(add?0:1))
    // Immediately before the common suffix the two inputs both contain c.
    const c=feed(before[k-1]||[],u)
    const y=c.findIndex(t=>t>=x.v)
    if(y!==-1)c.splice(y,1)
    const bridge=before.slice(0,k)
    bridge.push(feed(c,v))
    if(add)w.splice(j,0,x);else w.splice(j,1)
    for(let h=k+1;h<blocks.length;h++)bridge.push(feed(bridge[h-1],blocks[h]))
    const after=fronts(blocks)
    return {orig,blocks,before,bridge,after,k,j,x,add:!!add}
  }
  function apply(s,e){
    const {type,i,v}=e, insert=type==='insert', drop=type==='delete'
    if(!['insert','delete','replace'].includes(type)||!Number.isInteger(i)||i<0||
       i>=s.a.length+Number(insert)||(insert&&s.a.length>=capacity)||
       (!drop&&(!Number.isInteger(v)||v<1||v>maxKey)))throw Error('Invalid edit')
    const id=insert?s.next:s.a[i].id, passes=[]
    if(!insert)passes.push(patch(s.blocks,i,null))
    if(!drop)passes.push(patch(passes.at(-1)?.blocks||s.blocks,i,{id,v}))
    return create(passes.at(-1).blocks,s.next+Number(insert),s.path,passes,
      {...e,id,old:insert?null:s.a[i].v})
  }
  function timeline() {
    const states=[start()]
    for(const edit of demo)states.push(apply(states.at(-1),edit))
    return states
  }
  return {start,apply,timeline,capacity,maxKey,feed,demo}
})()
if(typeof module!=='undefined')module.exports=LIS
