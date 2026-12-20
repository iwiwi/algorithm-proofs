// This lesson uses a fixed left cut. Precompute one row in all three encodings.
function buildRow(input, start=2, width=2) {
  const blocks=[], records=[], heights=[], tops=[], cap=2*width
  const counts=new Map(), locations=new Map()
  for(let p=0;p<input.length;p++){
    const key=input[p]
    if(!locations.has(key))locations.set(key,[])
    locations.get(key).push(p)
  }
  let peak=0,lead=null,first=-1,prev=0
  for(let p=start;p<input.length;p++){
    const key=input[p], h=(counts.get(key)||0)+1
    counts.set(key,h)
    heights[p]=h
    if(h>peak){
      lead=key
      first=p
      peak=h
      if(h<=cap)records.push({p,h,key})
    }
    tops[p]=peak
    if((p+1)%width===0){
      blocks.push({end:p+1,key:lead,h:peak,p:first,bits:'1'.repeat(peak-prev)+'0',rise:peak-prev})
      prev=peak
    }
  }
  // Tiny occurrence lists let us show the actual candidates checked for each call.
  function search(block,w,l,r){
    const keys=[...new Set(input.slice(block,block+w))]
    const scores=keys.map(key=>{
      const hits=locations.get(key).filter(p=>l<=p && p<r)
      return {key,h:hits.length,hits}
    }).sort((a,b)=>b.h-a.h)
    return {block,w,l,r,scores,...scores[0]}
  }
  function unary(end){
    const code=blocks.map(b=>b.bits).join('')
    const zeros=(end-start)/width
    let i=0,m=0,h=0,which=-1
    while(m<zeros){
      if(code[i++]==='0')m++
      else {h++;which=m}
    }
    const found=search(start+width*which,width,start,end)
    return {key:found.key,h,which,found,ones:i-m}
  }
  function read(end){
    const slots=records.filter(rec=>rec.p<end)
    const last=slots.at(-1)
    return {slots,saturated:slots.length===cap,h:slots.length,key:input[last.p],p:last.p}
  }
  // One coarse layer, with the exact prefix path materialized for this small example.
  const wide=2*width,a=(Math.floor(start/wide)+1)*wide
  const path=[]
  const local=new Map()
  let best=0
  for(let p=a;p<input.length;p++){
    const v=(local.get(input[p])||0)+1
    local.set(input[p],v)
    best=Math.max(best,v)
    if((p+1)%wide===0)path.push({d:p+1,h:best})
  }
  function layer(end){
    if(!read(end).saturated)throw Error('Need a saturated interval')
    const inner=path.filter(v=>v.d<=end), peak=inner.at(-1).h
    const d=inner.at(-1).d, first=inner.find(v=>v.h===peak).d
    const left=Math.floor(start/wide)*wide,right=Math.floor((end-1)/wide)*wide
    const calls=[search(left,wide,start,end),search(first-wide,wide,a,first),search(right,wide,start,end)]
    return {calls,a,d,first,peak,inner}
  }
  return {input,start,width,blocks,heights,tops,records,cap,unary,read,path,layer}
}
