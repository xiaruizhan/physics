'use strict'

// One API for static hosting and offline file:// builds. The first page only
// needs the first shard. A search loads the other shards once, on demand.
const atlasQuery = (() => {
  const meta = DB.index
  const base = new URL('./index/', document.currentScript.src)
  const loaded = new Map()
  const pending = new Map()
  const keys = meta.columns.slice(1)
  const supported = new Set([...keys, 'all', 'both', 'unknown'])
  const order = new Set(['relevance', 'formula', 'experiment', 'simulation', 'pairs',
                          'records', 'confirmed', 'variants', 'computed'])
  const cmp = (a, b) => a < b ? -1 : a > b ? 1 : 0
  const symbol = s => s.slice(0, 1).toUpperCase() + s.slice(1).toLowerCase()
  const chemical = s => s.replace(/[₀-₉]/g, ch => ch.charCodeAt(0) - 8320)
  const elements = f => new Set(f.match(/[A-Z][a-z]?/g) || [])
  const blank = () => ({mp:0, experiment:0, simulation:0, pairs:0, confirmed:0, variants:0,
                         metadata:0, review:0, eels:0, derived:0, computed:0, records:0, indexed:0})

  globalThis.__ofpAtlasIndex = (i, rows) => {
    if (!meta.files[i] || !Array.isArray(rows) || rows.length !== meta.files[i].rows)
      throw new Error('材料目录分片不完整')
    loaded.set(i, rows)
  }

  function load(i) {
    if (loaded.has(i)) return Promise.resolve(loaded.get(i))
    if (pending.has(i)) return pending.get(i)
    const p = new Promise((resolve, reject) => {
      const file = meta.files[i]
      const el = document.createElement('script')
      el.src = new URL(file.name, base)
      // A local file has an opaque origin. Integrity was already verified by install().
      if (base.protocol !== 'file:') {
        el.integrity = 'sha256-' + btoa(file.sha256.match(/../g).map(h => String.fromCharCode(parseInt(h,16))).join(''))
      }
      const done = () => {
        el.remove()
        pending.delete(i)
        if (loaded.has(i)) resolve(loaded.get(i))
        else reject(new Error('材料目录加载失败，请重试'))
      }
      el.onload = done
      el.onerror = done
      document.head.append(el)
    })
    pending.set(i, p)
    return p
  }

  function parse(obj) {
    const text = (key, fallback='') => {
      const value = chemical(String(obj[key] ?? fallback).trim())
      if (value.length > 100) throw new RangeError('检索词过长')
      return value
    }
    const kind = text('kind') || 'all', sort = text('sort') || 'relevance'
    const offset = text('offset', '0'), limit = text('limit', '25')
    if (!supported.has(kind) || !order.has(sort)) throw new RangeError('请选择有效的筛选或排序条件')
    if (!/^[0-9]{1,8}$/.test(offset) || !/^[0-9]{1,3}$/.test(limit) || +limit < 1 || +limit > 200)
      throw new RangeError('分页参数无效')
    return {q:text('q'), f:text('formula'), el:text('element').split(/[, +，]+/).filter(Boolean).map(symbol),
            a:symbol(text('absorber')), e:text('edge').toUpperCase(), kind, sort, offset:+offset, limit:+limit}
  }

  function add(sum, cell) {
    for (let i = 1; i < cell.length; i++) sum[keys[i-1]] += cell[i]
    sum.computed = sum.mp + sum.simulation
    sum.records = sum.computed + sum.experiment
    sum.indexed = sum.records + sum.metadata + sum.review + sum.eels
    return sum
  }

  function row([formula, cells]) {
    const groups = cells.map(cell => {
      const [absorber, edge] = meta.channels[cell[0]]
      return {absorber, edge, ...add(blank(), cell)}
    })
    return {formula, groups, ...cells.reduce(add, blank())}
  }

  function matches(c, kind, f, a, e) {
    if (kind === 'all') return true
    if (kind === 'unknown') return !f
    if (kind === 'simulation') return c[1] || c[3]
    if (kind === 'both') return f && a && e && c[2] && (c[1] || c[3])
    return c[meta.columns.indexOf(kind)]
  }

  function compare(sort, q) {
    const key = sort === 'simulation' ? 'computed' : sort
    if (sort === 'formula') return (x,y) => cmp(x[0],y[0])
    if (sort !== 'relevance') return (x,y) => y[2][key] - x[2][key] || cmp(x[0],y[0])
    const search = q.toLowerCase()
    const rank = f => f === q ? 0 : f.toLowerCase() === search ? 1 : f.toLowerCase().startsWith(search) ? 2 : 3
    return (x,y) => rank(x[0]) - rank(y[0]) || y[2].confirmed - x[2].confirmed ||
      y[2].pairs - x[2].pairs || y[2].experiment - x[2].experiment ||
      y[2].computed - x[2].computed || cmp(x[0], y[0])
  }

  const inc = (obj, key) => { obj[key] = (obj[key] || 0) + 1 }
  function filter(parts, opts, all) {
    const {q,f,a,e,el,sort,kind} = opts
    const term = q.toLowerCase()
    const facets = {absorber:{}, edge:{}, element:{}, kind:{}}
    const totals = {formulas:0,groups:0,unknown:0,...blank()}
    const list = []
    for (const batch of parts) {
      for (const [formula,cells] of batch) {
        if ((f && f !== formula) || (term && !formula.toLowerCase().includes(term))) continue
        const atoms = elements(formula)
        if (!el.every(atom => atoms.has(atom))) continue
        const keep = [], stats = blank()
        const absorbers = new Set(), edges = new Set()
        let both = false
        for (const c of cells) {
          const [absorber,edge] = meta.channels[c[0]]
          if ((a && a !== (absorber || '?')) || (e && e !== (edge || '?'))) continue
          if (!matches(c,kind,formula,absorber,edge)) continue
          keep.push(c)
          add(stats,c)
          if (!all) {
            add(totals,c)
            totals.groups++
            absorbers.add(absorber)
            edges.add(edge)
            if (matches(c,'both',formula,absorber,edge)) both = true
          }
        }
        if (!keep.length) continue
        if (!formula) {
          totals.unknown += stats.indexed
          if (kind !== 'unknown') continue
        } else if (!all) {
          totals.formulas++
          for (const atom of atoms) inc(facets.element,atom)
          for (const absorber of absorbers) inc(facets.absorber,absorber)
          for (const edge of edges) inc(facets.edge,edge)
          for (const key of keys) if (key === 'simulation' ? stats.computed : stats[key]) inc(facets.kind,key)
          if (both) inc(facets.kind,'both')
        }
        list.push([formula,keep,stats])
      }
    }
    list.sort(compare(sort,q))
    return {list,facets:all ? meta.facets : facets,totals:all ? meta.totals : totals}
  }

  return async function atlasQuery(params={}) {
    const opts = parse(params)
    const {q,f,a,e,el,kind,sort,offset,limit} = opts
    const all = !(q || f || a || e || el.length) && kind === 'all'
    if (all && sort === 'relevance') {
      let start = 0
      const pages = []
      for (let i = 0; i < meta.files.length && start < offset + limit; i++) {
        const end = start + meta.files[i].rows
        if (end > offset) {
          const from = Math.max(0,offset-start), to = Math.max(0,offset+limit-start)
          pages.push(load(i).then(r => r.slice(from,to).filter(x => x[0])))
        }
        start = end
      }
      const rows = (await Promise.all(pages)).flat().map(row)
      return {rows,total:meta.totals.formulas,facets:meta.facets,totals:meta.totals,offset,limit}
    }
    const parts = await Promise.all(meta.files.map((_,i) => load(i)))
    const {list,facets,totals} = filter(parts,opts,all)
    return {rows:list.slice(offset,offset+limit).map(row),total:list.length,facets,totals,offset,limit}
  }
})()

globalThis.atlasQuery = atlasQuery
