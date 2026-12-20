// One coordinate system links each record, array element and jump landing.
function rangeDiagram(svg, handles) {
  const ink = '#f3f5fa', muted = '#a3afc0', mint = '#a1f9eb', bg = '#040609'
  const palette = Object.fromEntries([...('ABCD')].map(k =>
    [k, getComputedStyle(document.body).getPropertyValue('--' + k.toLowerCase()).trim()]))
  const color = key => palette[key] || ink
  let unit
  function draw(index, plan, frame, pin, animate) {
    const {B, n, keys, lists, cap} = index
    const {l, z, a, d, row, answer, interior, saturated} = plan
    const {type, p, q, rise} = pin ? {type:"intro"} : frame
    const scan = type === 'left' || type === 'right'
    const summary = type === 'intro' || type === 'done'
    const step = type === 'record', lookup = type === 'lookup'
    const empty = a === d
    const {width:W, height:H} = svg.getBoundingClientRect()
    if (!W || !H) return
    const mini = W < 535, compact = W < 800
    unit = W / n
    const edge = i => unit * i, x = i => unit * (i + .5)
    const gap = Math.max(2, Math.min(unit * .115, 10))
    const tileH = Math.min(Math.max(unit * .87, 34), H * .17, 88)
    const numH = mini ? 23 : 30, railH = mini ? 17 : 21
    const base = Math.round((H - tileH - railH - numH - 38) * .55)
    const top = base + numH, foot = top + tileH, rail = foot + railH
    const buffer = mini ? 11 : 14
    const lw = compact ? 1.6 : 2.15
    const font = mini ? 11 : compact ? 12 : 14
    let body = '', defs = ''
    function text(str, X, Y, size, fill=ink, weight=500, align='middle', attrs='') {
      body += '<text x="'+X+'" y="'+Y+'" text-anchor="'+align+'" dy=".35em" font-size="'+size+'" font-weight="'+weight+'" fill="'+fill+'" '+attrs+'>'+str+'</text>'
    }
    function path(shape, stroke, width=1, attrs='') {
      body += '<path d="'+shape+'" stroke="'+stroke+'" fill="none" stroke-width="'+width+'" stroke-linecap="round" stroke-linejoin="round" '+attrs+'/>'
    }
    function line(X,Y,X2,Y2,c,w,attrs) {path('M'+X+' '+Y+'L'+X2+' '+Y2, c,w,attrs)}
    function rect(X,Y,w,h,r,c,attrs='') {
      body += '<rect x="'+X+'" y="'+Y+'" width="'+w+'" height="'+h+'" rx="'+r+'" fill="'+c+'" '+attrs+'/>'
    }
    function dot(X,Y,r,c,attrs='') {
      body += '<circle cx="'+X+'" cy="'+Y+'" r="'+r+'" fill="'+c+'" '+attrs+'/>'
    }
    for (const [k, c] of Object.entries(palette)) {
      defs += '<linearGradient id="bar'+k+'" x2="0" y2="1"><stop stop-color="'+c+'" stop-opacity=".95"/><stop offset="1" stop-color="'+c+'" stop-opacity=".14"/></linearGradient>'
      defs += '<linearGradient id="tile'+k+'" x2="0" y2="1"><stop stop-color="'+c+'"/><stop offset="1" stop-color="'+c+'" stop-opacity=".81"/></linearGradient>'
    }
    const inRange = i => i >= l && i < z
    // The selected key's occurrence list is drawn beneath the same x positions.
    const focus = pin || (scan ? keys[p] : rise ? rise.key : type === 'split' ? null
      : summary ? answer.key : frame.key)
    const list = lists.get(focus) || []
    const copies = list.filter(i => pin || scan || summary || empty ? inRange(i) :
      i >= a && i <= (step || lookup ? rise.p : d-1))
    const active = i => copies.includes(i) || (scan && q === i)
    const first = scan ? p : copies[0]
    const last = scan ? q : copies.at(-1)

    // The profile above the array shows per-key running counts and their maximum.
    const all = !empty ? row.rises : []
    const visible = step ? all.slice(0,rise.h) : type === 'split' ? [] : all

    const r = Math.min(mini ? 9 : 14, unit * .4, Math.max(8, (base-17)/7.5))
    const exact = saturated && (summary || scan || type === 'exact')
    const maxLevel = Math.max(1,all.length, saturated ? interior.h : 0)
    const level = (base-2*r-13)/maxLevel
    const Y = h => base - level*h
    const cutoff = !empty && !step && type !== 'split'
    const plotEnd = step ? rise.p+1 : n
    const captionW = empty ? W : edge(a)
    const capX = mini ? 1 : 4
    if(type==='split' && !empty) {
      if(captionW>64)text('Block cuts',capX,base*.54,Math.min(14,captionW/6),muted,500,'start')
    } else if (empty) {
      // Keep short ranges legible without inventing a row for a missing interior.
      const mid = base*.48
      text('Empty interior',W/2,mid-9,mini?16:20,ink,550)
      text('No saved row needed',W/2,mid+16,font,muted)
    } else if (captionW >= 67) {
      const narrow = captionW < 137
      const fs = narrow ? 12 : compact ? 14 : 16
      const y = base*.54
      if (narrow) {
        text('First',capX,y-16,fs,ink,550,'start')
        text('increases',capX,y,fs,ink,550,'start')
        text('from '+a,capX,y+20,11,muted,450,'start')
      } else {
        path('M'+capX+' '+(y-23)+'h9v-5h9v-5h9',mint,1.7)
        text('First increases',capX,y+1,fs,ink,550,'start')
        text('From index '+a,capX,y+24,font,muted,450,'start')
      }
    } else {
      text('From',capX,base*.49,11,muted,500,'start')
      text(a,capX,base*.49+17,13,ink,550,'start')
    }
    const start = edge(a), end = edge(d)
    if (!empty) {
      rect(start,5,end-start,base-5,2,'#b6dfff',type==='split'?'class="align" opacity=".10"':'opacity=".035"')
      for(let i=a; i<=n; i+=B) {
        const cut = i === d || i === a
        line(edge(i),6,edge(i),base,cut ? '#7b9aab' : '#3b4653',cut?1.25:1,'stroke-dasharray="3 5"')
      }
      if (type !== 'split') {
        const bw = unit * (mini ? .51 : .47)
        const records = new Set(visible.map(v=>v.p))
        const heights = row.heights
        const prepared = all.at(-1)?.h === cap
        const stop = prepared ? all.at(-1).p+1 : n
        for(let i=a; i<plotEnd; i++) {
          if (i >= stop && (!exact || i>=d)) continue
          const k = keys[i], y = Y(heights[i]), hot = records.has(i) || (exact && heights[i]>cap)
          const ghost = (cutoff && i>=d) || (lookup && i>rise.p)
          const alpha = ghost ? .18 : hot ? 1 : .46
          const x0 = x(i)-bw/2
          body += '<g opacity="'+alpha+'" '+(step&&i===rise.p?'class="grow"':'')+'>'
          rect(x0,y,bw,Math.max(0,base-y),Math.min(4,bw/5),'url(#bar'+k+')')
          line(x0+2,y+1,x0+bw-2,y+1,color(k),Math.min(3,bw/4))
          body += '</g>'
        }
        // Each step starts at the FIRST position whose count reaches that level.
        for (const v of visible) {
          const xx=x(v.p), yy=Y(v.h)-r-3, faded=(cutoff && v.p>=d) || (lookup && v.h>rise.h)
          const next = visible[v.h]
          const X = next ? x(next.p) : edge(Math.min(plotEnd,stop))-2
          const current = rise?.p===v.p
          const colorHere = color(v.key)
          const stroke = faded ? '#677585' : '#bed4dc'
          if(X>xx) {
            const attr=faded?'stroke-dasharray="3 4"':''
            if(cutoff && xx < end && X > end) {
              line(xx,yy,end,yy,stroke,lw)
              line(end,yy,X,yy,'#677585',1.3,'stroke-dasharray="3 4"')
            } else line(xx,yy,X,yy,stroke,lw,attr)
            if(next) line(X,yy,X,Y(next.h)-r-3,cutoff&&next.p>=d?'#677585':stroke,lw,cutoff&&next.p>=d?'stroke-dasharray="3 4"':'')
          }
          const lit = current || (!faded && v.h===interior.h && !rise)
          if(lit)dot(xx,yy,r+3,colorHere,'opacity=".23"')
          if(current && lookup)line(xx,yy,xx,top-1,colorHere,1.8,'class="jump" pathLength="1" opacity=".72"')
          dot(xx,yy,r,faded?bg:colorHere,'stroke="'+(lit?ink:faded?'#7c8796':bg)+'" stroke-width="'+(mini?1.1:1.8)+'"')
          text(v.h,xx,yy,Math.max(10,r*1.12),faded?'#b3bdcd':bg,650)
        }
      } else {
        const fs=(end-start)/4
        text(fs<11?'In':'Interior', (start+end)/2,base*.48,Math.max(11,Math.min(20,fs)),mint,550)
      }
    }
    line(0,base,W,base,'#36404f')
    // Array and its zero-based coordinates.
    for (let i=0; i<n; i++) {
      const k=keys[i], c=color(k), cx=x(i)
      const witness = rise?.p===i
      const selected = scan ? i===p || i===q : pin || summary ? active(i) : witness
      const alpha = selected ? 1 : !inRange(i) ? .23 : pin || scan ? (active(i) ? .86 : .36) :
        summary ? .81 : type==='split' ? (i>=a&&i<d?1:.55) : i>=a && i<plotEnd && (step||i<d)? .93 : .42
      const w = unit - gap - (i%B===0 || i%B===B-1 ? gap*.26 : 0)
      const rad = Math.min(9,w*.17)
      if(witness && lookup) rect(cx-unit*.36,base+1,unit*.72,numH-2,4,bg)
      text(i,cx,base+numH*.5,font,selected?ink:inRange(i)?'#b4c0ce':'#8791a0',selected?650:400,'middle','class="mono"')
      if(selected)rect(cx-w/2-1,top-1,w+2,tileH+2,rad+1,c,'opacity=".55" style="filter:blur(7px)"')
      rect(cx-w/2,top,w,tileH,rad,'url(#tile'+k+')','opacity="'+alpha+'"')
      if(selected && (!summary || pin)) rect(cx-w/2,top,w,tileH,rad,'none','stroke="'+ink+'" stroke-width="'+(mini?1.3:2)+'"')
      text(k,cx,top+tileH*.5,Math.min(33,Math.max(12,unit*.45),tileH*.58),alpha<.52?c:'#080c11',650)
      if(i && i%B===0)line(edge(i),top,edge(i),foot,'#46515e',1)
    }
    // Editable boundaries and the three spans. Shift only the grips for close handles.
    const pad = Math.max(0,22-(window.innerWidth-W)/2)
    const left = Math.max(pad, Math.min(edge(l),W-pad-44))
    const right = Math.min(W-pad, Math.max(edge(z),left+44))
    const mid = Math.min(W-pad-22,Math.max(22+pad,(edge(l)+edge(z))*.5))
    const close = edge(z)-edge(l)<44
    const grips = [close ? mid-22 : left,close ? mid+22 : right]
    handles.style.top = rail+'px'
    for (const [i,el] of [...handles.children].entries()) {
      const pos = edge(i?z:l)
      el.style.left = grips[i]+'px'
      path('M'+pos+' '+(top-4)+'V'+(foot+4)+'L'+grips[i]+' '+rail,ink,1.6)
    }
    function segment(lo, hi, label, c, on) {
      if (hi<=lo) return
      const s=edge(lo), t=edge(hi), y=rail
      const thick=on ? 2.6 : 1.4
      const sw=(label.length*(mini?5.25:7.4))+(mini?9:16)
      const cx=(s+t)*.5
      if(t-s>sw+buffer*2) {
        line(s+1,y,cx-sw/2,y,c,thick)
        line(cx+sw/2,y,t-1,y,c,thick)
        text(label,cx,y,mini?11:13,c,on?600:500)
      } else line(s+1,y,t-1,y,c,thick)
      if(lo!==l) line(s,y-5,s,y+5,c,1.35)
    }
    const fg = '#c1cbd7'
    segment(l,a,unit* (a-l) < 130 ? 'Left':'Left fringe',type==='left'?ink:fg,type==='left')
    segment(a,d,'Interior',mint,!scan&&!summary)
    segment(d,z,unit* (z-d) < 135 ? 'Right':'Right fringe',type==='right'?ink:fg,type==='right')

    // Arcs fan out from one occurrence. A bright arc is a single list access.
    const arcTop = rail + (mini?19:20), bottom = H-24
    const space = bottom-arcTop-24
    const dir = type==='right' ? -1 : 1
    const targets = copies.filter(i=>(i-first)*dir>0 && (!scan || Math.abs(index.rank[i]-index.rank[first])<=frame.offset))
    if (scan && q!==null && !targets.includes(q) && q!==p) targets.push(q)
    const lineColor = color(focus)
    if (focus && first!==undefined) {
      const from=x(first)
      const far = Math.max(1,...targets.map(i=>Math.abs(i-first)))
      for (const i of targets) {
        const to=x(i), delta=to-from, dist=Math.abs(delta)
        const highlight=i===last, miss=highlight && scan && !frame.hit
        const order = Math.abs(index.rank[i]-index.rank[first])/targets.length
        const depth = Math.max(10,Math.min(space*(.09+.91*(.68*order+.32*Math.abs(i-first)/far)),dist*.83+13))
        const c = miss ? '#c0cad8' : lineColor
        const pathD='M'+from+' '+arcTop+'C'+from+' '+(arcTop+depth*1.32)+' '+to+' '+(arcTop+depth*1.32)+' '+to+' '+arcTop
        if (highlight) path(pathD,c,mini?5:9,'opacity=".14" style="filter:blur(4px)"')
        path(pathD,c,highlight ? (mini?2.4:3.1) : mini?1.5:2,
          'opacity="'+(highlight ? 1 : scan ? .3 : .74)+'" '+(miss?'stroke-dasharray="4 5"':(highlight || scan && q===null)?'class="jump" pathLength="1"':''))
        if (highlight && scan) {
          if (miss) path('M'+(to-4)+' '+(arcTop-2)+'l8 8m0 -8l-8 8',ink,2)
          else path('M'+(to-5)+' '+(arcTop+6)+'l5 -6 5 6',c,2.3)
        } else dot(to,arcTop,mini?2.5:3.4,c)
      }
      dot(from,arcTop,mini?4:5,lineColor,'stroke="#fff" stroke-width="1.2"')
    }
    if (focus && !scan && !copies.length) {
      text('No '+focus+' in this range',W/2,(rail+H)/2,font+2,lineColor)
    } else if (focus) {
      const ok = scan && frame.hit
      const slots = scan ? list.slice() : copies
      if (scan && q===null) {
        if (dir===1) slots.push(null)
        else slots.unshift(null)
      }
      const tag = focus+(mini?' at':' positions')
      const tagWidth = mini?37:91
      const stride = Math.min(mini?32:42,(W-tagWidth-4)/Math.max(1,slots.length))
      const origin = (W-tagWidth-stride*slots.length)*.5
      text(tag,origin,bottom,font+1,lineColor,550,'start')
      slots.forEach((i,j)=>{
        const cx = origin+tagWidth+stride*(j+.5), src=first===i, dst=last===i
        const w = Math.min(stride-3,mini?26:33), h=mini?22:26
        if (src || dst) rect(cx-w/2,bottom-h/2,w,h,5,src?lineColor:bg,
          'stroke="'+(dst && scan && !ok ? muted : lineColor)+'" stroke-width="1.3"')
        text(i===null?'×':i, cx,bottom,Math.min(font+1,stride*.6),
          src ? bg : dst && scan && !ok ? muted : active(i) ? ink : muted,src||dst?600:400,'middle','class="mono"')
      })
    } else {
      const intervalLabel=(s,t)=>'['+s+', '+t+')'
      const info = empty ? (a===l ? 'Right fringe '+intervalLabel(d,z) : z===d ? 'Left fringe '+intervalLabel(l,a) : 'Left '+intervalLabel(l,a)+'  +  Right '+intervalLabel(d,z)) :
        '['+l+', '+a+')   +   ['+a+', '+d+')   +   ['+d+', '+z+')'
      text(info,W/2,(rail+H)/2,mini?13:17,muted,500,'middle','class="mono"')
    }
    svg.innerHTML='<defs>'+defs+'</defs>'+body
    if(animate) {
      const options={duration:animate,easing:'cubic-bezier(.21,.65,.28,1)',fill:'backwards'}
      for(const el of svg.querySelectorAll('.align')) {
        el.style.transformOrigin=start+'px 0'
        el.animate([{transform:'scaleX(0)'},{transform:'scaleX(1)'}],options)
      }
      for(const el of svg.querySelectorAll('.jump')) {
        el.style.strokeDasharray='1'
        el.animate([{strokeDashoffset:1},{strokeDashoffset:0}],options)
      }
      for(const el of svg.querySelectorAll('.grow')) {
        el.style.transformOrigin='0 '+base+'px'
        el.animate([{transform:'scaleY(0)'},{transform:'scaleY(1)'}],options)
      }
    }
  }
  return {draw,color,unit:()=>unit}
}
