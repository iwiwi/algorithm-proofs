/* An edit has one layout for both snapshots. Reserve a vacant position
   for an insertion, or keep the vacated leaf on deletion. Each new
   demonstration balances its own layout from scratch. */
'use strict'
const Intervals = (() => {
  const end = 16, limit = 20
  const times = Array.from({length:end+1}, (_,i) => i)
  const order = (a,b) => a.finish - b.finish || a.id - b.id
  const same = (a,b) => a.count === b.count && a.finish === b.finish
  const leaf = (lo, job) => ({
    lo, hi:lo+1, job, max:job?.start??-1,
    map:times.map(x => job && x <= job.start
      ? {count:1, finish:job.finish}
      : {count:0, finish:x})
  })
  function join(left, right) {
    return {max:Math.max(left.max,right.max),lo:left.lo, hi:right.hi, left, right,
      map:left.map.map(a => {
        const b = right.map[a.finish]
        return {count:a.count + b.count, finish:b.finish}
      })}
  }
  function build(slots, vacant, lo=0, hi=slots.length) {
    if (hi-lo === 1) return leaf(lo, vacant.has(lo) ? null : slots[lo])
    const mid = Math.ceil((lo+hi)/2)
    return join(build(slots,vacant,lo,mid), build(slots,vacant,mid,hi))
  }
  // Path copy. The other child (including its whole map) is reused as is.
  function revise(n, pos, job) {
    if (pos<n.lo || pos>=n.hi) return n
    const next = n.left
      ? join(revise(n.left,pos,job), revise(n.right,pos,job))
      : leaf(pos,job)
    if (n.map.every((a,x) => same(a,next.map[x]))) next.map = n.map
    return next
  }
  // Recover identities separately. Matching output pairs need not imply
  // matching lists, especially when an interval has a duplicate.
  function picks(n,x) {
    if (!n.map[x].count) return []
    if (!n.left) return [n.job]
    return [...picks(n.left,x),...picks(n.right,n.left.map[x].finish)]
  }
  function edit(jobs,job,insert=false, holes=[]) {
    const before = [...jobs].sort(order)
    const after = insert ? [...jobs,job].sort(order) : before.filter(j=>j.id!==job.id)
    const slots = (insert ? after : before).concat(holes).sort(order)
    const pos = slots.findIndex(j=>j.id===job.id)
    if (pos<0 || slots.length>limit || !Number.isInteger(job.start) ||
        !Number.isInteger(job.finish) || job.start<0 || job.finish>end ||
        job.finish<=job.start || (insert && before.some(j=>j.id===job.id))) throw Error('Invalid edit')
    const oldRoot = build(slots,new Set([...holes.map(j=>slots.indexOf(j)),insert ? pos : -1]))
    const newRoot = revise(oldRoot,pos,insert ? job : null)
    const nodes = [], path = [], leaves = []
    function pair(a,b,x,y,depth) {
      const {lo,hi} = a, name = slots[lo].name + (hi-lo>1 ? '–'+slots[hi-1].name : '')
      const v = {a,b,x,y,lo,hi,name,depth,
        kind:a===b ? 'reuse' : a.map===b.map ? 'equal' : 'change'}
      nodes.push(v)
      if (a.left) {
        v.left = pair(a.left,b.left,x,y,depth+1)
        v.right = pair(a.right,b.right,a.left.map[x].finish,b.left.map[y].finish,depth+1)
      } else leaves.push(v)
      if (a!==b) path.push(v)
      return v
    }
    const root = pair(oldRoot,newRoot,0,0,0)
    return {before,after,job,insert,slots,pos,root,nodes,path,leaves,
      oldList:picks(oldRoot,0),newList:picks(newRoot,0)}
  }
  // A window reads the largest covered blocks with a legal input.
  // The table keys beyond the separator are kept for inspection only.
  function query(plan,start,deadline) {
    let x=start,total=0
    const reads=[]
    function walk(v,bound) {
      const n=v.b
      if(n.max<x || plan.slots[n.lo].finish>deadline)return
      if(!n.left || (x<=bound && plan.slots[n.hi-1].finish<=deadline)){
        const {count,finish}=n.map[x]
        reads.push({v,x,count,finish,prior:total})
        total+=count
        x=finish
      }else{
        walk(v.left,bound)
        walk(v.right,plan.slots[n.left.hi-1].finish)
      }
    }
    walk(plan.root,0)
    // Reconstruct witnesses for the illustration only.
    const chosen=reads.flatMap(r=>picks(r.v.b,r.x))
    return {reads,total,chosen}
  }
  return {limit,edit,query,picks,times}
})()
if(typeof module!=='undefined')module.exports=Intervals
