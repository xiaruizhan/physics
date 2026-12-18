'use strict'
/* The diagram is a projection of the catalog. The inspector keeps every port,
   including shared controls and paths that did not yield any contributions. */
function softwarePage(id,model,material){
 const g=DB.software, dict=rows=>Object.fromEntries(rows.map(r=>[r.id,r]))
 const stages=dict(g.stages),files=dict(g.artifacts),path=['rdinp','atomic','pot','xsph','fms','mkgtr','ff2x']
 const titles={rdinp:'输入结构',atomic:'原子态',pot:'有效势',xsph:'跃迁与相移',fms:'全多重散射',mkgtr:'跃迁投影',ff2x:'合成光谱',screen:'芯空穴屏蔽',opconsat:'介电损失',path:'路径搜索',genfmt:'路径振幅',sfconv:'多体卷积'}
 const tabs=[['source','原理与实现'],['files','数据接口'],['review','替换与验收'],['cost','精度与耗时']]
 const [system,q]=(material||'').split('?'), qs=new URLSearchParams(q)
 let mat=['FeO','Pd'].includes(system)?system:'FeO',v=byId(model)||byId('M06')
 let s=g.stages.find(t=>t.id===id)||stages.fms
 let tab=tabs.find(t=>t[0]===qs.get('tab'))?.[0]||'source'
 let view=qs.get('view')==='cost'?'cost':'map', branches=qs.has('branches')||!path.includes(s.id)
 let expanded=qs.has('all'), fn=qs.get('fn'),impl,run,measure,focused
 const implFor=t=>t.implementations.find(u=>u.models.includes(v.id))
 const clock=t=>t.timing[v.id][mat]
 const seconds=n=>n>=1?fmt(n,2)+' s':fmt(n*1000,n<.01?1:0)+' ms'
 const share=x=>x<.001?'＜0.1%':fmt(x*100,1)+'%'
 const btn=(kind,key,label,attrs='')=>`<button data-sw-${kind}="${esc(key)}" ${attrs}>${label}</button>`
 const go=(sid,caption)=>btn('goto',sid,caption||titles[sid],'class="sw-link"')
 const warning=sid=>(run.flags[sid]||[]).map(f=>({'IEEE_OVERFLOW_FLAG':'上溢','IEEE_UNDERFLOW_FLAG':'下溢','IEEE_DIVIDE_BY_ZERO':'除零','IEEE_INVALID_FLAG':'无效运算'})[f]||f).join('、')
 const publicLink=(href,label)=>`<a href="${esc(href)}" target="_blank" rel="noopener noreferrer">${esc(label)} ${icon('ArrowUpRight',15)}</a>`
 function loc(file,line){
  const name=file+' · L'+line
  return /^(engine|tools)\//.test(file)?publicLink(repo+'/blob/main/calculation/'+file+'#L'+line,name):btn('file',file+'|'+line,esc(name),'class="sw-location"')
 }
 function routeURL(){
  const p=new URLSearchParams()
  if(view==='cost')p.set('view',view)
  if(branches)p.set('branches','1')
  if(tab!=='source')p.set('tab',tab)
  if(expanded)p.set('all','1')
  if(fn)p.set('fn',fn)
  return '#software/'+s.id+'/'+v.id+'/'+mat+(p.toString()?'?'+p:'')
 }
 function trace(){
  impl=implFor(s)
  run=g.traces.find(t=>t.system===mat&&t.model===v.id)
  measure=clock(s)
  focused=s.calls.find(c=>c.id===fn)||s.calls.find(c=>c.id===(impl.interface?'gglu':impl.entry.toLowerCase()))||s.calls[0]
  fn=focused.id
  S.active=v.id;S.material=mat
 }
 function illustration(key){
  const dot=(x,y,r=2)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="currentColor" stroke="none"/>`
  const orbit=(deg)=>`<ellipse cx="40" cy="25" rx="24" ry="9" transform="rotate(${deg} 40 25)"/>`
  const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i)).join('')
  const wave=(x,y,formula,len=68)=>`<polyline points="${seq(len,i=>(i+x)+','+fmt(y-formula(i),2)+' ')}"/>`
  let shape=''
  switch(key){
   case 'rdinp':
    shape='<path d="M18 13 40 3 62 13 62 37 40 47 18 37Z M18 13 40 23 62 13 M40 23V47" /><path stroke-dasharray="2 2" d="M18 37 40 27 62 37 M40 27V3"/>'
    shape+=[[18,13],[40,3],[62,13],[62,37],[40,47],[18,37],[40,23]].map(([x,y])=>dot(x,y,2.4)).join('')+dot(40,27,3)
    break
   case 'atomic':
    shape=orbit(0)+orbit(60)+orbit(-60)+dot(40,25,3.5)+dot(22,19,2.3)+dot(47,5,2.3)+dot(53,43,2.3)
    break
   case 'pot':
    shape=seq(7,i=>`<path opacity="${.38+.10*i}" d="M8 ${10+i*2} Q25 ${8+i*2} 30 ${16+i*2} C34 ${35+i*2} 46 ${35+i*2} 50 ${16+i*2} Q55 ${8+i*2} 72 ${10+i*2}"/>`)+dot(40,16,3)
    break
   case 'xsph':
    shape='<path d="M12 42H68 M12 34H68 M12 17H68 M12 10H68" opacity=".56"/><path d="M30 40 51 8 M43 10 51 8 52 16" stroke-width="2"/>'+dot(30,40,3)+dot(57,17,2.5)+wave(4,24,i=>4*Math.sin(.62*i),35)
    break
   case 'fms':{
    const pts=[[12,24],[24,6],[53,8],[67,24],[52,44],[25,42]]
    shape='<path d="M12 24 24 6 53 8 67 24 52 44 25 42Z M12 24 52 44 53 8 25 42 24 6 67 24 12 24" opacity=".55"/><path d="M24 6 40 25 53 8 M25 42 40 25 52 44" stroke-width="1.8"/>'
    shape+=pts.map(([x,y])=>dot(x,y,2.5)).join('')+'<circle cx="40" cy="25" r="9" opacity=".5"/>'+dot(40,25,4)
    break
   }
   case 'mkgtr':
    shape=seq(4,i=>`<g opacity="${1-.19*i}">${wave(5,33-i*4,x=>(14-i*2)*Math.exp(-.002*(x-32)**2)*Math.sin(.19*x+i*.75))}</g>`)
    break
   case 'ff2x':{
    const mu=v.systems[mat].mu,lo=Math.min(...mu),span=Math.max(...mu)-lo||1
    shape='<path d="M6 5V44H76" opacity=".45"/>'+wave(7,42,x=>36*(mu[Math.round(x*(mu.length-1)/67)]-lo)/span)
    break
   }
  }
  return `<svg class="sw-sketch" viewBox="0 0 80 50" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${shape}</svg>`
 }
 function mapNode(key,index){
  const t=stages[key], active=t.state==='active', x=clock(t)
  const note=active?seconds(x.seconds):t.state==='empty'?'0 条路径':'已关闭'
  return btn('stage',key,`${active?illustration(key):icon(t.state==='empty'?'GitBranch':'CircleDashed',16)}<strong>${titles[key]}</strong><span>${note}</span>`,
   `class="sw-node ${active?'':'sw-side'}" style="--i:${index}" aria-pressed="${s.id===key}" title="${esc(t.summary)}"`)
 }
 function processMap(){
  const side=['opconsat','screen','path','genfmt','sfconv']
  // x coordinates use a 7-column grid. Only physical-data edges are drawn here.
  const mainLinks=path.slice(1).map((key,i)=>`<path class="${[key,path[i]].includes(s.id)?'is-lit':''}" d="M${i*100+85} 56h30" marker-end="url(#sw-tip)"/>`).join('')
  const extra=branches?`<path stroke-dasharray="4 4" d="M150 108V164 M250 108V164 M185 188H191Q197 188 197 180V154Q197 147 204 147H343Q350 147 350 140V111 M285 187H325Q350 187 350 160V114 M350 126V141Q350 150 359 150H442Q450 150 450 160V165 M485 187H515 M585 187H591Q600 187 600 178V157Q600 148 610 148H640Q650 148 650 138V111 M650 146V162"/>`:''
  return `<div class="sw-scroll"><div class="sw-flow${branches?' sw-open':''}">
   <svg class="sw-paths" viewBox="0 0 700 ${branches?'213':'145'}" preserveAspectRatio="none" aria-hidden="true">
   <defs><marker id="sw-tip" markerUnits="userSpaceOnUse" viewBox="0 0 6 8" refX="5" refY="4" markerWidth="5" markerHeight="8" orient="auto"><path d="M1 1 5 4 1 7" fill="none" stroke="#bbc8ff" stroke-width="1.4"/></marker></defs>
   <g fill="none" stroke="#7482b3" stroke-width="1.2">${mainLinks}<path d="M350 106V121Q350 133 362 133H638Q650 133 650 121V108" class="${['xsph','ff2x'].includes(s.id)?'is-lit':''}" marker-end="url(#sw-tip)"/>${extra}</g></svg>
   ${path.map(mapNode).join('')}<span class="sw-cross">原子截面</span>
   ${branches?side.map((k,i)=>mapNode(k,[1,2,4,5,6][i])).join(''):''}
  </div></div><div class="sw-jump">${btn('jump','prev',icon('ChevronLeft',16)+'上一模块')}<span>${titles[s.id]}</span>${btn('jump','next','下一模块'+icon('ChevronRight',16))}</div>`
 }
 function costMap(){
  const sorted=[...g.stages].sort((a,b)=>clock(b).seconds-clock(a).seconds)
  const peak=clock(sorted[0]).seconds
  return `<div class="sw-times">${sorted.map(t=>{
   const c=clock(t)
   return btn('stage',t.id,`<strong>${titles[t.id]}</strong><i><b style="width:${100*c.seconds/peak}%"></b></i><span>${seconds(c.seconds)}</span><span>${share(c.share)}</span>`,
    `aria-pressed="${s.id===t.id}" title="${t.state==='active'?'进程时间':t.state==='empty'?'空路径开销':'开关与启动开销'}"`)
  }).join('')}</div>`
 }
 function canvas(){
  return `<section class="sw-canvas" aria-label="FEFF 模块图">
   <div class="sw-bar"><div class="sw-mark">${icon('Workflow',20)} FEFF ${g.version}<span>${mat} · K 边</span></div>
   <div class="sw-tools">${view==='map'?btn('branch','toggle',icon('GitBranch',16)+(branches?'收起支线':'展开支线'),`aria-expanded="${branches}"`):''}
    ${segments('sw-view',[['map','计算流程'],['cost','耗时分布']],view)}</div></div>
   ${view==='map'?processMap():costMap()}
   <div class="sw-base"><span>${icon('Clock3',16)}全流程 <b>${seconds(v.stats[mat].seconds)}</b></span><span>实验 MAE <b>${fmt(v.stats[mat].error,4)}</b></span>
   ${btn('about','info','<span>'+g.counts.processes+' 个进程 · '+g.counts.routines+' 个函数</span>'+icon('Info',16),'aria-label="运行条件和源码依据" title="运行条件和源码依据"')}</div>
  </section>`
 }
 function routeTo(t,c){
  const chain=[]
  for(;c;c=t.calls.find(x=>x.id===c.parent))chain.unshift(c)
  return chain
 }
 function codeTree(){
  const chain=routeTo(s,focused)
  const rows=expanded?s.calls:chain
  const format=(c,i)=>{
   const depth=expanded?routeTo(s,c).length-1:i
   return btn('call',c.id,`<span>${depth?icon('CornerDownRight',14):icon('Box',15)}<code>${esc(c.name)}</code></span>${c.id===focused.id?icon('ChevronRight',15):''}`,
    `class="sw-line" title="${esc(c.role)}" style="--d:${depth}" aria-pressed="${focused.id===c.id}"`)
  }
  const bridge=impl.interface?btn('bridge','show',`<span>${icon('CornerDownRight',14)}<code>${impl.entry}</code></span><small>C++</small>`,`class="sw-line sw-native" style="--d:${routeTo(s,s.calls.find(c=>c.id==='gglu')).length}"`):''
  return `<div class="sw-tree">
   <div class="sw-bar"><h3>${expanded?'完整索引':'调用路径'}</h3>${btn('expand','tree',(expanded?'聚焦当前函数':'全部 '+s.calls.length+' 个函数')+icon(expanded?'ChevronLeft':'UnfoldVertical',15),'class="sw-link"')}</div>
   <label class="sw-search">${icon('Search',16)}<input id="sw-query" aria-label="在全部模块查找函数、文件或含义" placeholder="查找函数、源文件或含义" type="search" autocomplete="off"></label>
   <div id="sw-results" hidden></div><div class="sw-rows">${rows.map((c,i)=>format(c,i)+(c.id==='gglu'?bridge:'')).join('')}</div>
   <div class="sw-tip">${icon('Code2',15)} 静态调用关系 · 含可选分支</div></div>`
 }
 function findCalls(query){
  const search=query.toLowerCase().trim()
  const el=$('#sw-results')
  el.hidden=!search
  $('#sw .sw-rows').hidden=!!search
  if(!search)return
  const results=[]
  for(const t of g.stages){
   const matches=t.calls.filter(c=>[c.name,c.file,c.role].some(x=>x.toLowerCase().includes(search)))
   for(const c of matches)results.push(btn('result',t.id+'|'+c.id,`<code>${esc(c.name)}</code>${titles[t.id]}<span>${esc(c.role)}</span>`))
   const native=t.implementations.find(x=>x.interface)
   if(native&&[native.entry,native.source,native.name,native.language].some(x=>x.toLowerCase().includes(search))){
    results.push(btn('result',t.id+'|native',`<code>${native.entry}</code>C++17<span>${native.name}</span>`))
   }
  }
  el.innerHTML=results.join('')||'<p>没有匹配的函数</p>'
 }
 function bridge(){
  const j=impl.interface
  return `<div class="sw-bridge" id="sw-interface"><div class="sw-bar"><h3>Fortran → C++17</h3>${loc(impl.source,impl.line)}</div>
   <p>${esc(impl.summary)}</p>
   <div class="sw-steps">${j.steps.map(a=>`<div><span>${a.name}</span><code>${esc(a.equation)}</code>${publicLink(repo+'/blob/main/calculation/'+impl.source+'#L'+a.line,'L'+a.line)}</div>`).join('')}</div>
   <details><summary>调用约定与失败处理</summary><p>${j.link} · ${loc(j.bridge,j.line)}</p>
   ${fields([['布局',j.layout],['输入',j.inputs.join('。')],['返回',j.outputs.join('。')],['前提',j.guard],['异常',j.failure],['限制',j.limitations]])}
   <p>独立验算　${loc(j.test,25)}</p></details></div>`
 }
 function fields(pairs){
  return '<dl class="sw-fields">'+pairs.map(([key,value])=>`<div><dt>${esc(key)}</dt><dd>${esc(value)}</dd></div>`).join('')+'</dl>'
 }
 function actual(){
  if(s.state==='disabled')return '未启用，耗时仅含启动与检查'
  if(s.state==='empty')return '保留 0 条路径，仍有程序开销'
  if(s.id==='pot')return run.updates?run.updates+' 次更新 · '+run.restarts+' 次重启':'叠加原子势 · 未迭代'
  if(s.id==='fms')return run.atoms+' 个原子 · '+run.energies+' 个能点'+(run.solves?' · C++ 求解 '+run.solves+' 次':'')
  return impl.language
 }
 function principle(){
  const caller=s.calls.find(c=>c.id===focused.parent)
  const children=s.calls.filter(c=>c.parent===fn)
  const places=g.stages.filter(t=>t.id!==s.id&&t.calls.some(c=>c.file===focused.file&&c.line===focused.line))
  const loop=s.loop
  return `<div class="sw-source"><div class="sw-eq"><span>${s.id==='pot'&&!run.updates?'可选自洽方程':s.state==='active'?'关键关系':'支线方程'}</span><code>${esc(s.equation)}</code></div>
   <p>${esc(s.physics)}</p>
   ${loop?`<details><summary>密度反馈与收敛</summary><div class="sw-chips">${loop.feedback.map(k=>btn('call',k,k)).join(arrow)}</div><p>${loop.state}。${loop.stop}</p></details>`:''}
   <div class="sw-definition"><div class="sw-bar"><h3>${icon('Braces',17)}<code>${esc(focused.name)}</code></h3>${loc(focused.file,focused.line)}</div>
   <p>${esc(focused.role)}${caller?`<span>由 ${btn('call',caller.id,esc(caller.name),'class="sw-link"')} 在第 ${focused.via} 行调用</span>`:''}</p>
   ${children.length?`<div class="sw-chips"><span>调用</span>${children.map(c=>btn('call',c.id,esc(c.name),`title="${esc(c.role)}"`)).join('')}</div>`:''}
   ${places.length?`<div class="sw-chips"><span>还用于</span>${places.map(t=>btn('result',t.id+'|'+fn,titles[t.id])).join('')}</div>`:''}</div>
   ${impl.interface?bridge():`<div class="sw-bridge"><div class="sw-bar"><h3>${impl.name}</h3>${loc(impl.source,impl.line)}</div><p>${esc(impl.summary)}</p><p>${esc(s.condition)}</p></div>`}
   <details><summary>源码位置与版本</summary>${s.evidence.map(e=>`<div class="sw-bar sw-record"><span>${esc(e.role)}</span>${loc(e.file,e.line)}</div>`).join('')}
    ${fields([['构建产物',impl.binary],['SHA-256',impl.sha256]])}
    <p>${g.notes[1]}</p></details>
   </div>`
 }
 function dataFiles(){
  const row=(k)=>{
   const f=files[k],from=s.inputs.includes(k)
   const edges=g.edges.filter(e=>e.artifact===k&&(from?e.to:e.from)===s.id)
   const peer=e=>from?e.from:e.to
   const condition=e=>e.branch==='conditional'?'可选':e.branch==='paths'?'空路径':''
   return `<div class="sw-port">
    <div class="sw-bar"><code>${esc(f.name)}</code><div class="sw-chips">${edges.length?edges.map(e=>go(peer(e),titles[peer(e)]+(condition(e)?' · '+condition(e):''))).join(''):from?'用户输入':'终端输出'}</div></div>
    <p>${esc(f.description)}</p><div class="sw-bar"><span>${esc(f.units)} · ${esc(f.shape)}</span>${loc(f.file,f.line)}</div>
   </div>`
  }
  const control=k=>files[k].kind==='control'
  const groups=[['读入',s.inputs],['写出',s.outputs]]
  return groups.map(([label,list])=>`<h3>${label} · ${list.length}</h3>${list.filter(k=>!control(k)).map(row).join('')}
   ${list.some(control)?`<details><summary>控制文件 · ${list.filter(control).length}</summary>${list.filter(control).map(row).join('')}</details>`:''}`).join('')+`<p>${g.notes[2]}</p>`
 }
 function review(){
  const impact=s.impact
  return `<h3>替换入口</h3>${s.replace.map(r=>`<div class="sw-port"><div class="sw-bar">${btn('call',r.target.toLowerCase(),icon('Braces',16)+esc(r.target),'class="sw-link"')}<span>${esc(r.language)}${r.language.includes('已实现')?'':' · 方案'}</span></div><p>${esc(r.idea)}</p></div>`).join('')}
   <h3>验收要求</h3>${fields(s.checks.map(c=>[c.name,c.criterion]))}<p>${esc(impl.check)}</p><p>${esc(s.scope)}</p>
   <h3>改动输出后需检查</h3>
   ${[['直接下游',impact.direct],['间接下游',impact.downstream.filter(k=>!impact.direct.includes(k))],['可选分支',impact.conditional]].map(([label,list])=>list.length?`<div class="sw-chips"><span>${label}</span>${list.map(k=>go(k)).join('')}</div>`:'').join('')}
   <p>核对 ${esc(s.metrics.join('、'))}。共享例程还需检验其他调用方。</p>
   <div class="sw-actions"><a class="soft" href="#modules/${s.component}/${v.id}/${mat}">组件对比与维护 ${arrow}</a><a class="soft" href="#reviews">${icon('GitPullRequest',16)} 提交代码</a>${btn('agent','copy',icon('Copy',16)+'复制给 Agent')}</div>`
 }
 function metrics(){
  const pair=s.comparisons?.find(r=>r.system===mat&&r.model===v.id)
  const base=pair&&byId(pair.baseline)
  const report=run.flags[s.id]
  const variants=s.implementations.map(x=>models.filter(m=>x.models.includes(m.id)).find(comparable)).filter(Boolean)
  const asExp=x=>x===0?'0':x.toExponential(2)
  return `<div class="sw-bar"><h3>${s.name} · 进程耗时</h3><span>${mat} · 单线程</span></div>
   <div class="sw-trials">${measure.runs.map((n,i)=>`<div><span>第 ${i+1} 轮</span><b>${fmt(n,4)} s</b></div>`).join('')}</div>
   <p>${g.runtime}</p>
   ${pair?`<h3>同一物理模型下的求解器</h3><div class="sw-compare">
    <div><span>实现</span><span>进程时间</span><span>全流程</span><span>实验 MAE</span></div>
    ${variants.map(m=>btn('variant',m.id,`<span>${mName(m)}</span><span>${seconds(s.timing[m.id][mat].seconds)}</span><span>${seconds(m.stats[mat].seconds)}</span><span>${fmt(m.stats[mat].error,6)}</span>`,`aria-pressed="${m===v}"`)).join('')}
   </div>
   ${v===base?'<p>本实现是同条件的计时对照，可选择其他实现查看逐轮比值。</p>':fields([
    ['进程耗时比',fmt(s.timing[base.id][mat].seconds/clock(s).seconds)+'× · 加速 LU 与当前实现的中位数之比'],
    ['逐轮进程比',fmt(pair.ratio)+'×，范围 '+pair.range.map(t=>fmt(t)).join(' – ')+'×，三轮中 '+pair.fasterTrials+' 轮更快'],
    ['逐轮全程比',fmt(pair.wallRatio)+'× · 三次依次为 '+pair.wallRatios.map(x=>fmt(x)+'×').join('、')],
    ['最大谱差',asExp(pair.spectrumMax)+' · '+(pair.withinTolerance?'在':'超过')+' 2×10⁻⁵ 容差'+(pair.withinTolerance?'内':'')],
    ['实验 MAE',fmt(v.stats[mat].error,7)+'，加速 LU 为 '+fmt(base.stats[mat].error,7)]])}
    <p>${s.comparisonRule} 此处的最大谱差比较两种实现，实验 MAE 才反映整套方法与实验的偏差。</p>`:`<p>记录来自完整计算中的单进程。当前没有该模块独立的实验误差。</p>`}
   <h3>历史复放</h3><p>${esc(actual())}${run.solves&&s.id==='fms'?' · 状态数 '+run.dimensions[0]+'，中心维数 '+run.dimensions[1]:''}</p>
   ${report?`<div class="sw-alert">${icon('TriangleAlert',17)}<div>浮点告警 · ${warning(s.id)}<p>当前日志不能定位告警来源，提交前需独立排查。</p></div></div>`:'<p>这次分进程复放未记录浮点告警。</p>'}
   <details><summary>复放凭据</summary><p>${g.notes[0]}</p>${fields([['日志',run.log],['首轮光谱',run.xmu]])}</details>
   <div class="sw-actions"><a class="soft" href="#modules/${s.component}/${v.id}/${mat}">组件对比与维护 ${arrow}</a><a class="soft" href="#spectra/${v.id}/${mat}">光谱对比 ${arrow}</a><a class="soft" href="#front/${v.id}/${mat}">性能前沿 ${arrow}</a></div>`
 }
 function comparable(m){
  return Object.keys(v.components).every(k=>k===s.component||v.components[k]===m.components[k])
 }
 function switcher(){
  const list=s.implementations.map(x=>{
   const matched=models.filter(m=>x.models.includes(m.id)).find(comparable)
   return btn('variant',matched?.id||'',esc(x.name),`aria-pressed="${x===impl}" ${matched?'':'disabled title="缺少同条件的已测版本"'}`)
  }).join('')
  return s.implementations.length>1?`<div class="sw-switch"><span>同条件切换</span>${list}</div>`:''
 }
 function inspector(){
  const pending=!['fms','pot','xsph'].includes(s.id)
  const route=pending?'#join/component/'+v.id+'/'+s.component:'#submit/'+v.id+'/'+mat+'/'+s.component
  return `<section class="sw-panel" aria-label="模块详情">
   <div class="sw-head">
    <div><h2>${s.name}<span>${esc(impl.language)}</span></h2><p>${esc(s.summary)}</p></div>
    <div class="sw-actions">${btn('agent','copy',icon('Copy',16)+'复制给 Agent')}<a href="${route}" class="primary">${icon('GitFork',16)} ${pending?'提交组件':'分叉对照'}</a></div>
   </div>
   <div class="sw-status">${switcher()}
    ${btn('tab','cost',icon('Clock3',15)+seconds(measure.seconds)+' · 占全程 '+share(measure.share),'class="sw-speed"')}
    <span>${esc(actual())}</span>
    ${warning(s.id)?btn('tab','cost',icon('TriangleAlert',15)+' 浮点告警',`class="sw-flag" title="${warning(s.id)}"`):''}
   </div>
   <div class="sw-body">${codeTree()}<div class="sw-info"><div class="sw-tabs">${tabs.map(([k,label])=>btn('tab',k,label,`aria-pressed="${k===tab}"`)).join('')}</div>
    <div class="sw-article">${{source:principle,files:dataFiles,review,cost:metrics}[tab]()}</div>
    </div></div>
  </section>`
 }
 function describe(){
  const summary=[g.summary,g.scope,g.runtime,...g.notes]
  pop('FEFF '+g.version,`<div class="sw-dialog"><p>${g.counts.files} 个源文件 · ${g.counts.artifacts} 类输入输出 · ${g.counts.edges} 条数据依赖</p>
   ${summary.map(item=>`<p>${esc(item)}</p>`).join('')}<p>流程图仅画出主要物理依赖。查看每个模块的数据接口可追踪共享控制文件和条件性输入。</p>
   ${g.links.map(l=>publicLink(l.url,l.name)).join('')}</div>`)
 }
 function locate(value){
  const [file,line]=value.split('|'),item=g.sources.find(z=>z.file===file)
  if(!item)return
  const entries=g.stages.flatMap(t=>t.calls.filter(c=>c.file===file).map(c=>({sid:t.id,...c})))
  pop(esc(file),`<div class="sw-dialog"><p>FEFF ${g.version} · src/${esc(file)} · 第 ${+line} 行</p>
   <p>请在对应版本的本地授权副本中打开该文件。平台仅提供定位信息。</p>${fields([['总行数',item.lines],['SHA-256',item.sha256]])}
   ${entries.map(c=>`<a href="#software/${c.sid}/${v.id}/${mat}?fn=${c.id}">${titles[c.sid]} · ${c.name} · L${c.line}</a>`).join('')}
   ${publicLink(g.links[0].url,g.links[0].name)}</div>`)
  modal.querySelectorAll('a[href^="#software/"]').forEach(a=>a.onclick=()=>modal.close())
 }
 function handoff(){
  const p=[`基于 ${repo} 的 calculation 目录，检查 FEFF ${g.version} 的${s.name}。材料 ${mat} K 边，基线 ${display(v)}（${v.id}）。`,
   `用 python3 -B tools/software.py --stage ${s.id} 读接口。在合法授权的本地发行包核对 ${focused.file} 第 ${focused.line} 行 ${focused.name}，目标实现 ${impl.entry} 位于 ${impl.source} 第 ${impl.line} 行。`,
   s.physics,s.equation,s.scope,impl.check,...s.checks.map(c=>c.criterion),
   `复验下游 ${s.impact.downstream.join('、')||'最终谱'}。报告 ${s.metrics.join('、')}。同硬件同协议核对完整流程时间和两种材料的实验 MAE，保留失败与浮点告警。请分清方案与已测结果，不要提交受限源码、原始谱或样品。`,location.href].join('\n')
  const fallback=()=>pop('复制任务给 Agent',`<textarea aria-label="任务内容" readonly style="width:100%" rows="10">${esc(p)}</textarea>`)
  if(!navigator.clipboard)return fallback()
  navigator.clipboard.writeText(p).then(()=>msg('已复制当前模块的任务和验收要求'),fallback)
 }
 function selectStage(t,k){
  s=t
  if(!path.includes(t.id))branches=true
  fn=k||null
  expanded=false
  tab=view==='cost'?'cost':'source'
 }
 function refresh(keepLayout=false){
  trace()
  history.replaceState(null,'',routeURL())
  const nav=main.querySelector('.subnav')
  if(nav){
   const old=nav.scrollLeft
   nav.outerHTML=methodsNav('software')
   main.querySelector('.subnav').scrollLeft=old
  }
  $('#sw-model').value=v.id
  $$('[data-sw-mat]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.swMat===mat))
  const root=$('#sw')
  const offset=root.querySelector('.sw-scroll')?.scrollLeft||0
  const rowOffset=root.querySelector('.sw-rows')?.scrollTop||0
  root.innerHTML=canvas()+inspector()
  const scroller=root.querySelector('.sw-scroll')
  const sel=scroller?.querySelector('[data-sw-stage][aria-pressed=true]')
  if(sel&&scroller.scrollWidth>scroller.clientWidth)scroller.scrollLeft=keepLayout?offset:sel.offsetLeft+sel.offsetWidth/2-scroller.clientWidth/2
  if(expanded){
   const box=root.querySelector('.sw-rows')
   box.scrollTop=rowOffset
   const selected=box.querySelector('[aria-pressed=true]')
   const delta=selected.getBoundingClientRect().top-box.getBoundingClientRect().top
   if(delta<0||delta+selected.offsetHeight>box.clientHeight)box.scrollTop+=delta-box.clientHeight/2
  }
  $('#sw-query').oninput=e=>findCalls(e.target.value)
 }
 main.innerHTML=subtitle('软件架构',
  options('sw-model','已测算法版本',models.map(m=>[m.id,display(m)]),v.id)+segments('sw-mat',[['FeO','FeO'],['Pd','Pd']],mat)+btn('export','json',icon('Download',16)+'<span>导出</span>','class="soft" aria-label="导出当前软件架构" title="导出当前软件架构"'),'XAS　/　计算架构')+'<div id="sw"></div>'
 $('#sw-model').onchange=e=>{v=byId(e.target.value);fn=null;refresh(true)}
 $$('[data-sw-mat]').forEach(b=>b.onclick=()=>{mat=b.dataset.swMat;refresh(true)})
 bind('sw-export',()=>save({version:g.version,selected:s.id,variant:v.variant,material:mat,graph:g},'FEFF-'+s.id+'-'+mat))
 $('#sw').onclick=e=>{
  const b=e.target.closest('button')
  if(!b||b.disabled)return
  const attr=[...b.attributes].find(a=>a.name.startsWith('data-sw-'))
  if(!attr)return
  const action=attr.name.slice(8),key=attr.value
  const oldTab=tab
  let scroll=''
  switch(action){
   case 'about':return describe()
   case 'file':return locate(key)
   case 'agent':return handoff()
   case 'jump':{
    const list=branches?g.stages.map(t=>t.id):path
    selectStage(stages[list[(list.indexOf(s.id)+(key==='next'?1:-1)+list.length)%list.length]])
    break
   }
   case 'stage':selectStage(stages[key]);break
   case 'goto':selectStage(stages[key]);tab='files';scroll='.sw-panel';break
   case 'call':fn=key;tab='source';if(innerWidth<820||oldTab!=='source')scroll='.sw-definition';break
   case 'expand':expanded=!expanded;break
   case 'variant':v=byId(key);fn=null;break
   case 'view':view=key;if(view==='cost')tab='cost';else tab='source';break
   case 'branch':branches=!branches;if(!branches&&!path.includes(s.id))selectStage(stages.fms);break
   case 'tab':tab=key;if(!b.closest('.sw-tabs'))scroll='.sw-info';break
   case 'bridge':fn='gglu';tab='source';scroll='#sw-interface';break
   case 'result':{
    const [sid,symbol]=key.split('|')
    selectStage(stages[sid],symbol==='native'?'gglu':symbol)
    tab='source'
    if(symbol==='native'){
     v=models.find(m=>m.components.response==='schur'&&comparable(m))||byId('M06')
     scroll='#sw-interface'
    }else scroll='.sw-definition'
    break
   }
   default:return
  }
  refresh(!['goto','result','view','jump','stage','branch'].includes(action))
  const target=$('#sw').querySelector((b.closest('.sw-tabs')?'.sw-tabs ':'')+'['+attr.name+'="'+CSS.escape(key)+'"]')
  if(e.detail===0&&target)target.focus({preventScroll:true})
  if(scroll)$('#sw').querySelector(scroll)?.scrollIntoView({block:'nearest'})
 }
 refresh()
}
