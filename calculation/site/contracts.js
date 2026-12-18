'use strict'
/* Community architecture manifests use physical quantities as identities.
   A local bounded iteration belongs to a node and is not a back edge. */
function contractTopology(entry){
 const graph=entry.details.graph, source=new Map(),users=new Map()
 const nodes=new Map(graph.map(n=>[n.id,n]))
 for(const n of graph){
  for(const p of n.outputs)source.set(p.quantity,n)
  for(const p of n.inputs){
   if(!users.has(p.quantity))users.set(p.quantity,[])
   users.get(p.quantity).push(n)
  }
 }
 const groups=[],rank=new Map(),pending=new Set(),order=[],edges=[]
 function visit(n){
  if(rank.has(n))return rank.get(n)
  if(pending.has(n))throw Error('计算架构存在跨节点循环')
  pending.add(n)
  let level=0
  const inbound=new Map()
  for(const p of n.inputs){
   const parent=source.get(p.quantity)
   if(!parent)continue
   level=Math.max(level,1+visit(parent))
   if(!inbound.has(parent))inbound.set(parent,[])
   inbound.get(parent).push(p.quantity)
  }
  for(const [from,ports] of inbound)edges.push({from,to:n,ports})
  pending.delete(n)
  rank.set(n,level)
  if(!groups[level])groups[level]=[]
  groups[level].push(n)
  order.push(n)
  return level
 }
 for(const key of entry.order||[])if(nodes.has(key))visit(nodes.get(key))
 for(const n of graph)visit(n)
 return {nodes,groups,rank,order,edges,users,source}
}

function mountContractGraph(target,entry,stage){
 const catalog=DB.contributions,items=catalog.items,topo=contractTopology(entry)
 const {nodes,order,source,users,edges,groups}=topo
 const resolve=p=>p&&items.find(t=>t.id===p.id&&t.sha256===p.sha256)
 const method=resolve(entry.details.method)
 const implementations=items.filter(x=>x.kind==='implementation'&&resolve(x.details.architecture)?.sha256===entry.sha256)
 const components=items.filter(t=>t.kind==='component')
 const binding=(i,n)=>resolve(i?.details.bindings[n.id])
 const ports=n=>[...n.inputs,...n.outputs]
 const outlet=q=>entry.contract.outputs.some(p=>p.quantity===q)
 const [stageKey,raw]=(stage||'').split('?'),url=new URLSearchParams(raw)
 const tabs=[['ports','输入输出'],['code','组件与实现'],['results','整链证据']]
 let node=nodes.get(stageKey)||order.find(n=>implementations.some(i=>binding(i,n)))||order.find(n=>n.iteration)||order[0]
 let impl=implementations.find(i=>i.id===url.get('impl'))||implementations.find(i=>binding(i,node))||implementations[0]
 let tab=tabs.find(([k])=>k===url.get('pane'))?.[0]||'ports'
 let current=ports(node)[Number(url.get('port')??-1)]||node.outputs[0]
 let selectedResult=url.get('result')
 let narrow=url.get('scope')==='near'
 let zoom=1
 const asLabel=t=>esc(t.title)+' · v'+t.version
 const item=(t,label)=>t?`<a href="${entryLink(t)}">${label||asLabel(t)} ${icon('ArrowRight',15)}</a>`:''
 const file=(path,label)=>`<a href="${esc(sourceFile(path))}" target="_blank" rel="noopener noreferrer">${esc(label||path)} ${icon('ArrowUpRight',14)}</a>`
 const action=(k,v,l,attrs='')=>`<button data-cg-${k}="${esc(v)}" ${attrs}>${l}</button>`
 const go=n=>action('select',n.id,esc(n.title)+icon('ChevronRight',15))
 const list=(label,a)=>`<div class="cg-list"><b>${esc(label)}</b>${a.join('')}</div>`
 const refTag=t=>`<a class="cg-person" href="#researchers/${t.author}/all">${icon('UserRound',15)} ${esc(t.author)}</a>`
 const declared=p=>entry.contract.inputs.some(v=>v.quantity===p.quantity)
 const owns=(t,k)=>Object.prototype.hasOwnProperty.call(t,k)
 const related=(a,b)=>edges.some(e=>e.from===a&&e.to===b||e.to===a&&e.from===b)
 function compatible(t){
  const samePorts=k=>t.contract[k].length===node[k].length&&node[k].every(p=>t.contract[k].some(v=>v.quantity===p.quantity&&v.unit===p.unit&&v.shape===p.shape))
  const rules=t.contract.conditions,expected=entry.contract.conditions
  const tags=impl?.tags||entry.tags
  return t.details.stage===node.id&&samePorts('inputs')&&samePorts('outputs')&&
   Object.keys(rules).length===Object.keys(expected).length&&Object.entries(expected).every(([k,v])=>owns(rules,k)&&v===rules[k])&&
   tags.systems.every(k=>t.tags.systems.includes(k))&&tags.observable===t.tags.observable
 }
 const candidates=()=>components.filter(compatible)
 const results=()=>impl?catalog.results.filter(r=>r.implementation===impl.id&&resolve(entryById(r.id)?.details.implementation)?.sha256===impl.sha256):[]
 const getResult=()=>results().find(r=>r.id===selectedResult)||results()[0]
 const urlOf=()=>{
  const q=new URLSearchParams()
  if(impl)q.set('impl',impl.id)
  if(tab!=='ports')q.set('pane',tab)
  if(current!==node.outputs[0])q.set('port',String(ports(node).indexOf(current)))
  if(tab==='results'&&getResult())q.set('result',getResult().id)
  if(narrow)q.set('scope','near')
  return entryLink(entry)+'/'+node.id+(q.size?'?'+q:'')
 }
 function topology(){
  const levels=narrow?groups.map(g=>g.filter(n=>n===node||related(n,node))).filter(g=>g.length):groups
  const pos=new Map(),coordinates=new Map()
  const rows=Math.max(...levels.map(col=>col.length))
  const w=242,h=96,dy=126,dx=316
  const W=w+dx*(levels.length-1)+60,H=rows*dy+60
  levels.forEach((col,x)=>col.forEach((n,y)=>{
   pos.set(n,{x:30+x*dx,y:45+dy*(y+(rows-col.length)/2)})
   coordinates.set(n,x)
  }))
  // Several quantities between the same two nodes share one route. Highlight the
  // selected quantity on every producer/consumer pair, including parallel paths.
  const connectors=edges.filter(e=>pos.has(e.from)&&pos.has(e.to)).map(e=>{
   const a=pos.get(e.from),b=pos.get(e.to)
   const x=a.x+w,y=a.y+h/2,X=b.x,Y=b.y+h/2
   const far=coordinates.get(e.to)-coordinates.get(e.from)>1
   const rail=16+(coordinates.get(e.from)%4)*6
   const track=far?`M${x} ${y} Q${x+25} ${y} ${x+25} ${y-18} V${rail+12}Q${x+25} ${rail} ${x+37} ${rail} H${X-37}Q${X-25} ${rail} ${X-25} ${rail+12} V${Y-18}Q${X-25} ${Y} ${X-4} ${Y}`:`M${x} ${y} C${x+46} ${y} ${X-46} ${Y} ${X-4} ${Y}`
   const active=e.ports.includes(current.quantity),linked=e.from===node||e.to===node
   return {active,html:`<g class="${active?'cg-flowing':linked?'cg-near':''}"><title>${esc(e.ports.join('、'))}</title><path d="${track}"/><path d="M${X-10} ${Y-5} L${X-4} ${Y} ${X-10} ${Y+5}"/></g>`}
  }).sort((a,b)=>Number(a.active)-Number(b.active)).map(e=>e.html).join('')
  const cards=[...pos].map(([n,p])=>{
   const selected=n===node,active=binding(impl,n),end=n.outputs.some(o=>outlet(o.quantity))
   const focus=ports(n).some(v=>v.quantity===current.quantity)
   const symbol=n.iteration?'RefreshCw':active?'Code2':end?'Target':n.inputs.some(declared)?'Database':'Boxes'
   return action('node',n.id,`<span>${icon(symbol,18)}<strong>${esc(n.title)}</strong></span>
    <span>${n.inputs.length} 输入 · ${n.outputs.length} 输出${n.iteration?'<em>迭代</em>':active?'<em>已绑定</em>':end?'<em>产物</em>':''}</span>`,
    `aria-pressed="${selected}" title="${esc(n.title)}" class="${focus?'cg-on':''}" style="left:${p.x}px;top:${p.y}px;width:${w}px;height:${h}px"`)
  }).join('')
  return `<div class="cg-scroll" role="region" aria-label="架构数据流图" tabindex="0">
   <div class="cg-space" style="width:${W*zoom}px;height:${H*zoom}px"><div class="cg-plane" style="width:${W}px;height:${H}px;transform:scale(${zoom})">
    <svg width="${W}" height="${H}" fill="none" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${connectors}</svg>${cards}</div>
   </div></div>`
 }
 function inspectPorts(){
  const q=current.quantity,producer=source.get(q),consumers=users.get(q)||[]
  const side=(key,name)=>`<div class="cg-portgroup"><b>${name}</b>${node[key].length?node[key].map(p=>
   action('port',ports(node).indexOf(p),icon(key==='inputs'?'ArrowRight':'ArrowUpRight',15)+esc(p.quantity),`aria-pressed="${p===current}"`)).join(''):'无外部输入'}</div>`
  return `<div class="cg-parts"><div>${side('inputs','读入')}${side('outputs','写出')}</div>
   <div class="cg-port"><h3>${esc(q)}</h3>
   <p>单位　${esc(current.unit)}　 ·　形状　${esc(current.shape)}</p>
   ${list('来源',producer?[producer===node?'<span>本节点</span>':go(producer)]:['<span>架构输入</span>'])}
   ${list('流向',[...consumers.map(n=>n===node?'<span>本节点</span>':go(n)),...(outlet(q)?['<span>架构输出</span>']:[]),...(consumers.length||outlet(q)?[]:['<span>没有登记消费者</span>'])])}
   </div></div>`
 }
 function versionCard(t,label){
  const parents=t.parents.map(resolve).filter(Boolean),source=t.source.find(f=>f.path===t.details.entry)
  return `<article class="cg-version"><div class="cg-row"><span>${label}</span>${refTag(t)}</div>
   <h3>${item(t)}</h3><p>${esc(t.summary)}</p>
   ${source?file(source.path,source.language+' · '+source.path):''}
   ${t.details.test?`<p>${esc(t.details.test)}</p>`:''}
   <details><summary>版本与构建</summary>
   ${parents.length?list('继承',parents.map(t=>item(t))):''}
   ${t.details.build?`<p>${esc(t.details.build)}</p>`:''}
   ${t.source.map(f=>file(f.path,f.language+' · '+f.path)).join(' ')}
   <code>SHA-256 · ${esc(t.sha256)}</code>${file('contributions/'+t.id+'/manifest.json','版本清单')}</details>
   <a class="soft" href="#reviews/prepare/${t.id}">${icon('GitBranch',15)} 从此版本贡献</a></article>`
 }
 function inspectCode(){
  const active=binding(impl,node)
  const variants=candidates().filter(t=>t!==active)
  return `<div class="cg-parts"><div>${impl?versionCard(impl,'整链实现'):'<p>尚无登记的整链实现。</p>'}
   ${implementations.length>1?list('切换整链',implementations.filter(i=>i!==impl).map(i=>action('impl',i.id,esc(i.title)))):''}</div>
   <div>${active?versionCard(active,'本节点已绑定'):`<p>${impl?'该实现未单独登记这个节点的组件。':'暂无已绑定组件。'}</p>`}
   ${variants.map(t=>versionCard(t,'接口相符 · 尚未绑定至当前实现')).join('')}
   ${!variants.length?'<p>暂未发现其他兼容组件。</p>':''}
   <details><summary>组件匹配要求</summary><p>核对节点标识、每个输入和输出的物理量、单位和形状、完整计算条件、材料覆盖与观测量。静态匹配后仍需运行复验。</p></details>
   </div></div>`
 }
 function evidence(){
  const r=getResult()
  const possible=catalog.matches.filter(m=>m.implementation===impl?.id).map(m=>entryById(m.task)).filter(Boolean)
  const resources=possible.map(t=>`<div class="cg-list">${item(t)} ${file(t.details.reference.path,'参考数据')} <a href="#reviews/measure/${impl.id}/${t.id}">提交结果 ${arrow}</a></div>`).join('')
  if(!r)return `<p>${impl?'此实现尚无整链测量记录。':'暂无整链实现或测量记录。'} 当前节点也没有独立计时。</p>${resources}`
  const receipt=entryById(r.id),task=resolve(receipt.details.task),cmp=r.comparison
  const base=catalog.results.find(t=>t.id===cmp?.baseline),previous=entryById(base?.id)
  // The same environment fingerprint alone does not establish a paired batch.
  const paired=cmp?.comparable&&base?.task===r.task&&base.status==='replayed'&&r.status==='replayed'&&
   base.timingStatus==='archived'&&r.timingStatus==='archived'&&r.environment&&base.environment===r.environment&&
   previous?.details.evidence.sha256===receipt.details.evidence.sha256
  const status=r.timingStatus==='archived'?'归档计时':r.timingStatus==='reported'?'自报资源':'尚无已核计时'
  const signed=(n,d)=>Number.isFinite(n)?(n>0?'+':'')+(Math.abs(n)<.0001&&n!==0?n.toExponential(2):fmt(n,d)):'—'
  const stats=r.status==='replayed'&&r.metrics?`<div class="cg-numbers">${[['mae','MAE',6],['seconds','耗时 / s',3],['memoryMiB','内存 / MiB',2]].map(([k,name,d])=>`<span>${name}<strong>${Number.isFinite(r.metrics[k])?fmt(r.metrics[k],d):'—'}</strong></span>`).join('')}</div>`:'<p>仅登记证据，尚无复算分数。</p>'
  const compared=!cmp?'':paired?`<div class="cg-compare">同批整链对照　${item(previous)}<p>Δ MAE ${signed(cmp.delta.mae,6)}　 Δ 时间 ${signed(cmp.delta.seconds,3)} s　 Δ 内存 ${signed(cmp.delta.memoryMiB,2)} MiB</p></div>`:'<p>没有可核对的同批计时，不做性能比较。</p>'
  const reviews=catalog.reviews.filter(t=>t.result===r.id)
  return `<div class="cg-parts"><div>
   ${results().length>1?select('result','结果版本',results(),r.id):''}
   <div class="cg-row">${item(receipt)} <span>${status}</span></div>
   ${stats}${compared}<p>测量覆盖整条计算链，当前节点没有单独计时或误差。</p></div>
   <div><h3>复验资源</h3>${item(task)}<p>${esc(task.details.protocol)} · ${task.details.repeats} 轮 · ${esc(r.systems.join('、'))}</p>
    ${list('证据',[file(receipt.details.evidence.path,'测量记录'),file(task.details.reference.path,'参考数据'),item(receipt,'准备复验')])}
    ${reviews.length?list('复验',reviews.map(t=>item(entryById(t.id),esc(t.reviewer)+(t.authenticated?' · 身份已核':' · 身份未核')))):'<p>尚无独立复验。</p>'}
    ${possible.length?`<details><summary>兼容任务 · ${possible.length}</summary>${resources}</details>`:''}
   </div></div>`
 }
 function select(name,label,rows,value){
  return `<select aria-label="${label}" data-cg-pick="${name}">${rows.map(t=>`<option value="${esc(t.id)}" ${t.id===value?'selected':''}>${esc(t.title)}</option>`).join('')}</select>`
 }
 function render(updateURL=false){
  const bound=binding(impl,node)
  const loop=node.iteration
  const f=method?.details
  const controls=`<div class="cg-actions">${impl?select('impl','整链实现',implementations,impl.id):''}
   <a class="soft" href="#reviews/design/${entry.id}">${icon('Workflow',16)} 派生架构</a>
   <a class="soft" href="#reviews/prepare/${entry.id}">${icon('GitFork',16)} 贡献实现</a></div>`
  target.innerHTML=`<div class="cg-wrap">
   <div class="cg-row cg-title"><h2>${esc(entry.title)} <span>v${entry.version}</span></h2>${controls}</div>
   <div class="cg-map">
    <div class="cg-row cg-tools"><div>${icon('Workflow',17)} ${order.length} 个节点 · ${edges.length} 组依赖</div><div>
    ${action('scope','near',icon('ScanSearch',15)+(narrow?'全图':'相邻节点'),`aria-pressed="${narrow}"`)}
    ${[['out','ZoomOut','缩小'],['fit','Maximize2','适配画布'],['in','ZoomIn','放大']].map(([key,glyph,label])=>action('zoom',key,icon(glyph,16),`aria-label="${label}" title="${label}"`)).join('')}</div></div>
    ${topology()}
    <div class="cg-row cg-foot"><span>${icon('Cable',16)} ${esc(current.quantity)}</span>${select('node','定位节点',order,node.id)}</div>
   </div>
   <div class="cg-row cg-head"><h3>${esc(node.title)}</h3>
   <div class="cg-tabs">${tabs.map(([k,label])=>action('pane',k,label,`aria-pressed="${tab===k}"`)).join('')}</div></div>
   ${loop?`<p class="cg-loop">${icon('RefreshCw',15)} ${esc(loop.state)} · ${esc(loop.stop)} · 上限 ${loop.limit} 次</p>`:''}
   <div class="cg-inspect">${{ports:inspectPorts,code:inspectCode,results:evidence}[tab]()}</div>
   <div class="cg-row cg-bottom"><div>
   ${action('pane','code',icon('Code2',15)+(bound?esc(bound.title):candidates().length+' 个兼容组件'))}
   ${action('pane','results',icon('Clock3',15)+results().length+' 份整链记录')}</div>
   ${action('agent','copy',icon('Copy',15)+'复制给 Agent')}</div>
   <details><summary>架构版本、物理条件与检验</summary>
   <div class="cg-parts"><div>${method?`<h3>${item(method)}</h3><p>${esc(f.equation)}</p><p>${esc(f.prediction)}</p><p>${esc(f.failure)}</p>`:''}
   ${entry.parents.length?list('父版本',entry.parents.map(p=>item(resolve(p)))):''}
   ${file('contributions/'+entry.id+'/manifest.json','架构清单')}<code>SHA-256 · ${esc(entry.sha256)}</code></div>
   <div>${Object.entries(entry.contract.conditions).map(([k,v])=>`<p><b>${esc(k)}</b>　${esc(v)}</p>`).join('')}</div></div></details>
   </div>`
  const box=target.querySelector('.cg-scroll'),card=box.querySelector('[aria-pressed=true]')
  const a=card.getBoundingClientRect(),b=box.getBoundingClientRect()
  box.scrollLeft=a.left-b.left+(a.width-b.width)/2
  box.scrollTop=a.top-b.top+(a.height-b.height)/2
  if(updateURL)history.replaceState(null,'',urlOf())
 }
 function navigate(n){
  const q=current.quantity
  node=n
  current=ports(node).find(p=>p.quantity===q)||node.outputs[0]
 }
 function change(k,v){
  if(k==='node'||k==='select')navigate(nodes.get(v))
  if(k==='impl'){impl=implementations.find(i=>i.id===v);selectedResult=null}
  if(k==='port')current=ports(node)[+v]
  if(k==='scope')narrow=!narrow
  if(k==='result')selectedResult=v
  if(k==='pane')tab=v
  if(k==='zoom'){
   const view=target.querySelector('.cg-scroll'),plane=view.querySelector('.cg-plane')
   zoom=v==='fit'?Math.max(.4,Math.min(1,view.clientWidth/plane.offsetWidth,340/plane.offsetHeight)):Math.max(.4,Math.min(1.8,zoom+(v==='in' ? .15 : -.15)))
  }
  if(k==='agent'){
   const ids=[entry,impl,binding(impl,node),entryById(getResult()?.id)].filter(Boolean)
   const brief=ids.map(t=>`python3 -B tools/contributions.py check ${t.id}\nSHA-256 ${t.sha256}`)
   return copyToAgent([`从 xiaruizhan/physics 的 ${DB.publication.revision} 进入 calculation，核查计算架构 ${entry.title} 的 ${node.title}。`,
    ...brief,JSON.stringify(node),JSON.stringify(entry.contract.conditions),
    impl?`python3 -B tools/contributions.py match ${impl.id}`:'尚无登记实现。',
    '核对输入输出的物理量、单位、形状、适用域和失败条件。对所有下游提出复验步骤。整链记录不能推断单个节点的成本，跨批次不可比较速度。请勿自动运行第三方代码。',urlOf()].join('\n'))
  }
  render(true)
 }
 target.classList.add('cg-host')
 target.onchange=e=>{
  const pick=e.target.closest('[data-cg-pick]')
  if(pick)change(pick.dataset.cgPick,pick.value)
 }
 target.onclick=e=>{
  const b=e.target.closest('button')
  if(!b||!target.contains(b))return
  const attr=[...b.attributes].find(a=>a.name.startsWith('data-cg-'))
  if(!attr)return
  const k=attr.name.slice(8)
  change(k,attr.value)
  if(e.detail===0)target.querySelector('['+attr.name+'="'+CSS.escape(attr.value)+'"]')?.focus({preventScroll:true})
 }
 render()
}
