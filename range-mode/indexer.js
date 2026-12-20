// The index depends only on the array and block size. Positions are zero based.
function rangeIndex(input, B) {
  const keys = Array.from(input), n = keys.length, cap = 2 * B
  const lists = new Map(), rank = []
  keys.forEach((k, p) => {
    if (!lists.has(k)) lists.set(k, [])
    rank.push(lists.get(k).length)
    lists.get(k).push(p)
  })

  // Each row starts at a block boundary. Store only the first cap rises.
  // heights are drawing data. The query never uses them to find a mode.
  const rows = new Map()
  for (let a = B; a <= n; a += B) {
    const rises = [], heights = [], counts = new Map(), exact = new Map()
    let peak = 0, key = null
    for (let p = a; p < n; p++) {
      const k = keys[p]
      const h = (counts.get(k) || 0) + 1
      counts.set(k, h)
      heights[p] = h
      if (h > peak) {
        peak = h
        key = k
        if (h <= cap) rises.push({p, key, h})
      }
      // Small-model substitute for frequency layers. Only used at saturation.
      if ((p + 1) % B === 0 && peak >= cap) exact.set(p + 1, {key, h: peak})
    }
    rows.set(a, {rises, heights, exact})
  }

  function query(l, z) {
    if (!(0 <= l && l < z && z <= n)) throw new RangeError('Invalid interval')
    const i = Math.floor(l / B) + 1, j = Math.floor(z / B)
    const [a, d] = i <= j ? [i * B, j * B] : [l, l]
    const row = i <= j ? rows.get(a) : null
    const frames = []
    let key = null, h = 0
    function emit(type, duration, data = {}) {
      frames.push({type, duration, key, h, ...data})
    }
    emit('intro', 2.6)
    emit('split', 2.3)
    if (a < d) {
      // Replay the relevant precomputed row. Each saved position is a witness.
      for (const rise of row.rises) emit('record', 1.45, {rise})
      for (const r of row.rises) {
        const inside = r.p < d
        if (inside) {
          key = r.key
          h = r.h
        }
        emit('lookup', inside ? 1.05 : 1.45, {rise: r, inside})
        if (!inside) break // the rest are strictly later
      }
    }
    const saturated = h === cap
    if (saturated) {
      emit('cap', 2.45)
      ;({key, h} = row.exact.get(d))
      emit('exact', 2.6)
    } else if (h) emit('seed', 1.95)
    const interior = {key, h}

    // Both scans visit positions in increasing order. A hit raises the bound
    // by exactly one and retries from the SAME origin at the new distance.
    function scan(start, end, sign) {
      for (let p = start; p < end; p++) {
        const k = keys[p], list = lists.get(k)
        for (;;) {
          const offset = h, toRank = rank[p] + sign * offset
          const q = list[toRank] ?? null
          const hit = q !== null && l <= q && q < z
          if (hit) {
            key = k
            h++
          }
          emit(sign > 0 ? 'left' : 'right', hit ? 2.2 : 1.55,
            {p, q, offset, toRank, hit})
          if (!hit) break
        }
      }
    }
    scan(l, a, 1)
    scan(d, z, -1)
    emit('done', 0)
    return {l, z, a, d, row, frames, interior, saturated, answer: {key, h}}
  }
  return {keys, B, n, cap, lists, rank, rows, query}
}
