'use strict'
// Static, shared material / edge / observable addresses. No private sample IDs.
const formulaURL=(name,a='',e='')=>'#materials/formula/'+encodeURIComponent(name)+'/'+encodeURIComponent(a+':'+e)
const channelsURL=(name,a,e,method='',obs='mu')=>'#tasks/find/'+new URLSearchParams({formula:name,absorber:a,edge:e,method,obs})
const mapRows=(f,a,e)=>materialsMap().materials.filter(x=>x.name.split(' / ').includes(f)&&(!a||x.element===a)&&(!e||x.edge===e))
const channelRank=g=>g.absorber&&g.edge?g.pairs?10:g.computed&&g.experiment?8:g.experiment?5:3:0
const edgeLabel=g=>esc((g.absorber||'未标元素')+' '+(g.edge?g.edge+' 边':'未标边'))
const standard=(f,a,e)=>e==='K'&&has(systems,f)&&systems[f].element===a
const methodsOf=(f,a,e,q)=>DB.catalog.methods.filter(m=>isPotentialMethod(m,f,a,e,q))
const safeNominal=source=>{
 const known=directory().rows.find(r=>r.id===source)
 if(known)return known
 if(!source?.startsWith('catalog?'))return null
 const v=new URLSearchParams(source.slice(8)),name=v.get('formula'),el=v.get('absorber')
 if(!/^[a-zA-Z0-9.·+()\[\]-]{1,120}$/.test(name)||!/^[A-Z][a-z]?$/.test(el))return null
 return {name,el,kind:'solid',label:name+' · '+el+' K',id:source,edge:el+' K'}
}
const labFor=(name,a,e)=>standard(name,a,e)?'#lab/'+S.active+'/'+name:'#lab/'+S.active+'/custom/catalog?'+new URLSearchParams({formula:name,absorber:a})
const catalogFilters=[['all','全部证据'],['experiment','有实测'],['simulation','有计算'],['both','同边均有'],['pairs','有配对'],['confirmed','高置信配对'],['unknown','未标注式'],['variants','有附加版本'],['metadata','有元数据'],['review','待复核']]
const edgeOptions=[['','全部吸收边'],...Object.keys(DB.index.facets.edge).filter(Boolean).sort().map(k=>[k,k+' 边']),['?','未标边']]
const absOptions=[['','吸收元素'],...Object.keys(DB.index.facets.absorber).filter(Boolean).sort().map(k=>[k,k]),['?','未标元素']]
function handoffMaterial(name,a,e,method,q){
 const question=DB.catalog.observables[q],m=DB.catalog.methods.find(t=>t.id===method)
 return `从 xiaruizhan/physics 的 calculation 取得同一提交的 catalog/index、catalog/methods.json 和 catalog/observables.json。\n体系 ${name} · ${a} ${e}，物理量 ${question[0]} ${question[1]}，方法 ${m?.name||'待选'}。\n在 calculation 运行 python3 -B tools/atlas_index.py --formula '${name}' 核对覆盖。${m?.inputs||''}。\n验收条件为 ${question[4]} ${m?.limits||''}\n同一名义式不保证同一实物。确认结构、边、样品、输入授权和计算预算，区分可评分记录、候选与缺失。缺实测或计时不可补零。按 CONTRIBUTING.md 输出 PR 准备清单，不提交私有谱或许可源码。`
}
function launchSearch(id,a,b){
 const q=new URLSearchParams(a),form=q.get('formula')
 if(form)return materialPage(form,q.get('absorber'),q.get('edge'),q.get('method'),q.get('obs'),true)
 return browseMaterials(a,true)
}
function materialLibrary(id,a,b){
 if(id==='map'&&/^\d+$/.test(a)&&materialsMap().materials[a])return pairPage(materialsMap().materials[a])
 if(id==='formula')return materialPage(decodeSafe(a),...decodeSafe(b).split(':'))
 return browseMaterials(id==='search'?a:'',false)
}
const benchNavigation=mode=>segments('browse',[['suite','题目'],['find','按体系查找'],['slice','方法矩阵']],mode)
function browseMaterials(args,tasksMode){
 const params=new URLSearchParams(args),get=k=>params.get(k)||''
 let start=Math.max(0,Math.min(100000,+get('offset')||0)),limit=18
 const summary=DB.index.totals
 const top=tasksMode?subtitle('基准任务',benchNavigation('find')):subtitle('材料库',`<a class="soft" href="#overview">${icon('ChartColumn')} 配对误差</a><a class="primary" href="#tasks/find">按材料找方法 ${arrow}</a>`)
 main.innerHTML=top+`<section class="panel catalogWrap">
 <div id="composition"><div><b>${nfmt(summary.formulas)}</b> 名义化学式</div><div><b>${nfmt(summary.experiment)}</b> 实验记录</div><div><b>${nfmt(summary.computed)}</b> 计算记录</div><div><b>${nfmt(summary.pairs)}</b> 配对引用</div><button class="plain" id="coverage">统计口径 ${icon('Info')}</button></div>
 <div class="row facetline"><div class="finder">${icon('Search')}<input type="search" id="formulaQuery" aria-label="搜索全库" value="${esc(get('q'))}" maxlength="100" placeholder="搜索化学式，如 Co₃O₄"></div>
 ${options('absFilter','吸收元素',absOptions,get('absorber'))}${options('edgeFilter','吸收边',edgeOptions,get('edge'))}
 ${options('kindFilter','证据类型',catalogFilters,get('kind'))}<button id="elements" class="soft">${icon('Grid2X2')} 组成元素</button></div>
 <div id="periodic" hidden></div><div class="tools" id="tokens"></div>
 <div id="filterbar" class="row"><div aria-live="polite" id="matchesCount"></div>
 ${options('matSort','排序',[['relevance','相关性'],['formula','化学式'],['pairs','配对数'],['experiment','实验数'],['simulation','计算数']],get('sort'))}</div>
 <div id="materialTable"></div><div class="row pager" id="materialPager"></div></section>`
 if(tasksMode)setBenchNavigation()
 const el=$('#materialTable')
 let seq=0,timer
 const composition=new Set(get('element').split(',').filter(t=>/^[A-Z][a-z]?$/.test(t)))
 const drawElements=()=>{
  const grid=['H . . . . . . . . . . . . . . . . He','Li Be . . . . . . . . . . B C N O F Ne','Na Mg . . . . . . . . . . Al Si P S Cl Ar','K Ca Sc Ti V Cr Mn Fe Co Ni Cu Zn Ga Ge As Se Br Kr','Rb Sr Y Zr Nb Mo Tc Ru Rh Pd Ag Cd In Sn Sb Te I Xe','Cs Ba La Hf Ta W Re Os Ir Pt Au Hg Tl Pb Bi Po At Rn','Fr Ra Ac Rf Db Sg Bh Hs Mt Ds Rg Cn Nh Fl Mc Lv Ts Og','. . . Ce Pr Nd Pm Sm Eu Gd Tb Dy Ho Er Tm Yb Lu .','. . . Th Pa U Np Pu Am Cm Bk Cf Es Fm Md No Lr .']
  const available=DB.index.facets.element
  $('#periodic').innerHTML=`<div class="row"><b>同时包含选中元素</b><button class="plain" id="resetAtoms">清除组成</button></div><div class="scroll"><div class="elementGrid">${grid.flatMap(t=>t.split(' ')).map(k=>k==='.'?'<span></span>':`<button data-atom="${k}" aria-pressed="${composition.has(k)}" title="${nfmt(available[k]||0)} 个名义式" ${available[k]?'':'disabled'}>${k}</button>`).join('')}</div></div>`
  bind('atom',k=>{if(composition.has(k))composition.delete(k);else composition.add(k);drawElements();reset()})
  $('#resetAtoms').onclick=()=>{composition.clear();drawElements();reset()}
 }
 const reset=()=>{start=0;refresh()}
 $('#elements').onclick=()=>{const box=$('#periodic');box.hidden=!box.hidden;if(!box.hidden)drawElements();$('#elements').setAttribute('aria-expanded',String(!box.hidden))}
 $('#coverage').onclick=()=>pop('材料覆盖',`<p>主目录与 MP 共索引 ${nfmt(summary.indexed)} 条记录，包含重复与重叠视图。按化学式汇总，不能推断晶相或样品数量。</p><p>${nfmt(summary.unknown)} 条没有可用的名义式。${nfmt(summary.derived)} 条由结构等信息补全组成。配对及附加版本是引用，不与实测或计算数相加。“高置信配对”沿用 Atlas 的 A 类标记，仍需独立核实晶相和实验条件。</p><a class="cmd" href="#materials/search/kind=unknown">查看未标注项 ${arrow}</a><a class="cmd" href="${docs}data.md">数据与授权 ${out}</a>`)
 $('#formulaQuery').oninput=()=>{clearTimeout(timer);timer=setTimeout(reset,160)}
 for(const id of ['absFilter','edgeFilter','kindFilter','matSort'])$('#'+id).onchange=reset
 async function refresh(){
  if(!el.isConnected)return
  const version=++seq
  const data={q:$('#formulaQuery').value,absorber:$('#absFilter').value,edge:$('#edgeFilter').value,kind:$('#kindFilter').value,sort:$('#matSort').value,element:[...composition].join(','),offset:start}
  const query=new URLSearchParams(Object.entries(data).filter(([k,v])=>v&&v!=='all'&&v!=='relevance'))
  history.replaceState(null,'',(tasksMode?'#tasks/find/':'#materials/search/')+query)
  $('#matchesCount').textContent='正在匹配材料…'
  $('#tokens').innerHTML=[...composition].map(k=>`<button class="plain" data-removeatom="${k}">${k} ${icon('X')}</button>`).join('')+(query.size?'<button class="plain" id="clearFilters">清除全部条件</button>':'')
  bind('removeatom',k=>{composition.delete(k);drawElements();reset()})
  if($('#clearFilters'))$('#clearFilters').onclick=()=>browseMaterials('',tasksMode)
  try{
   const res=await atlasQuery({...data,limit})
   if(!el.isConnected||version!==seq)return
   if(start>=res.total&&start){start=0;return refresh()}
   const unknown=data.kind==='unknown'
   $('#matchesCount').innerHTML=unknown?nfmt(res.totals.unknown)+' 条未标式索引':`<strong>${nfmt(res.total)}</strong> 个化学式`
   const ordered=x=>[...x.groups].sort((a,b)=>channelRank(b)-channelRank(a))
   const route=x=>{const g=ordered(x)[0];return (tasksMode?channelsURL:formulaURL)(x.formula,g.absorber,g.edge)}
   const group=x=>ordered(x).slice(0,3).map(c=>`<span class="edgeName">${edgeLabel(c)}</span>`).join('　')+(x.groups.length>3?'　+'+(x.groups.length-3):'')
   const val=n=>n?nfmt(n):'—'
   el.innerHTML=unknown?`<div class="scroll"><table class="clean"><thead><tr><th>通道</th><th>总索引</th><th>实测</th><th>计算</th><th>待复核</th></tr></thead><tbody>${(res.rows[0]?.groups||[]).map(x=>`<tr><td>${edgeLabel(x)}</td><td>${val(x.indexed)}</td><td>${val(x.experiment)}</td><td>${val(x.computed)}</td><td>${val(x.review)}</td></tr>`).join('')}</tbody></table></div>`:
   res.rows.length?`<div class="scroll"><table class="clean materialResults"><thead><tr><th>材料</th><th>吸收边</th><th>实验</th><th>计算</th><th>配对</th><th>证据</th><th></th></tr></thead><tbody>${res.rows.map(x=>`<tr><td><a data-formula="${esc(x.formula)}" href="${route(x)}">${esc(x.formula)}</a></td><td>${group(x)}</td><td>${val(x.experiment)}</td><td>${val(x.computed)}</td><td>${val(x.pairs)}</td><td>${x.confirmed?tag('高置信配对','green'):x.pairs?tag('候选配对','light'):x.groups.some(t=>t.absorber&&t.edge&&t.computed&&t.experiment)?tag('同边均有'):x.experiment?tag('实测'):x.computed?tag('计算'):tag('待核')}</td><td><a href="${route(x)}">${tasksMode?'选方法':'详情'} ${out}</a></td></tr>`).join('')}</tbody></table></div>`:
   `<div class="empty"><h2>没有匹配的材料</h2><p>可以放宽吸收边或组成限制。</p><a href="#join/benchmark">补充题目 ${arrow}</a></div>`
   $$('a[data-formula]').forEach(a=>a.closest('tr').onclick=e=>{if(!e.target.closest('a'))a.click()})
   pager($('#materialPager'),start,res.total,limit,n=>{start=n;refresh();$('.catalogWrap').scrollIntoView()})
  }catch(ex){if(el.isConnected){$('#matchesCount').textContent='无法读取索引';el.innerHTML='<button id="retryIndex">重新载入</button>';$('#retryIndex').onclick=reset}}
 }
 refresh()
}
async function materialPage(name,absorber,edge,picked,quantity,inTasks=false){
 const q=has(DB.catalog.observables,quantity)?quantity:'mu'
 main.innerHTML=subtitle(esc(name),`<a href="#materials" class="soft">${icon('Database')} 材料库</a><button id="shareSample" class="soft">${icon('Link2')} 分享</button>`)+`<div id="sampleEntry"><p>读取吸收边和配对证据…</p></div>`
 const area=$('#sampleEntry')
 $('#shareSample').onclick=copyLink
 let res
 try{res=await atlasQuery({formula:name})}catch{}
 if(!area.isConnected)return
 if(quantity&&!has(DB.catalog.observables,quantity)){area.innerHTML=`<p>未登记这个物理量。</p><a href="${formulaURL(name,absorber,edge)}">重新选择物理量 ${arrow}</a>`;return}
 const row=res?.rows?.find(t=>t.formula===name)
 if(!row){
  const items=DB.contributions.items.filter(t=>t.tags.systems.includes(name))
  area.innerHTML=`<section class="panel"><p>${res?'Atlas 尚无匹配名义式。':'无法载入材料索引，请重试。'}</p>${items.length?'<h2>社区登记</h2>'+items.map(rowItem).join(''):''}<a class="cmd" href="#materials">返回材料库 ${arrow}</a></section>`
  return
 }
 const explicit=Boolean(absorber||edge)
 const g=explicit?row.groups.find(x=>x.absorber===absorber&&x.edge===edge):[...row.groups].sort((a,b)=>channelRank(b)-channelRank(a))[0]
 if(!g){area.innerHTML=`<section class="panel"><h2>找不到 ${esc(absorber||'')} ${esc(edge||'')} 通道</h2><p>此名义式下有以下记录，请明确选择。</p>${row.groups.map(t=>`<a class="cmd" href="${inTasks?channelsURL(name,t.absorber,t.edge,picked||'',q):formulaURL(name,t.absorber,t.edge)}">${edgeLabel(t)} ${arrow}</a>`).join('')}</section>`;return}
 const groupURL=t=>!inTasks?formulaURL(name,t.absorber,t.edge):channelsURL(name,t.absorber,t.edge,picked||'',q)
 const pairs=mapRows(name,g.absorber,g.edge).filter(t=>t.edge===g.edge&&t.element===g.absorber)
 const judged=standard(name,g.absorber,g.edge)
 const available=methodsOf(name,g.absorber,g.edge,q)
 const selected=available.find(t=>t.id===picked)||(!picked?available[0]:null)
 const method=selected?.id
 const info=DB.catalog.observables[q]
 const taskHref=channelsURL(name,g.absorber,g.edge,picked||'',q)
 history.replaceState(null,'',inTasks?taskHref:formulaURL(name,g.absorber,g.edge))
 const ready=judged&&method==='feff'&&q==='mu'
 const offer=selected&&g.absorber&&g.edge
 const registered=DB.contributions.items.filter(x=>x.tags.systems.includes(name)&&['system','task'].includes(x.kind))
 const actions=offer?`<div class="tools">
 ${ready?`<a class="primary" href="#front/${S.active}/${name}/variant">同机前沿 ${arrow}</a>`:''}
 ${method==='feff'&&g.edge==='K'&&q==='mu'?`<a class="${ready?'soft':'primary'}" href="${labFor(name,g.absorber,g.edge)}">打开光谱工作台 ${arrow}</a>`:''}
 <a class="soft" href="#baselines/${method}">标准基线</a>
 <button id="toAgent" class="plain">${icon('Copy')} 复制给 Agent</button></div>`:''
 area.innerHTML=`<div class="channelStrip">${row.groups.map(t=>`<a class="${g===t?'here':''}" href="${groupURL(t)}">${edgeLabel(t)}</a>`).join('')}</div>
 <div class="sampleCols"><section class="panel"><div class="row"><h2>${edgeLabel(g)}</h2>${g.confirmed?tag('高置信配对','green'):g.pairs?tag('候选配对','light'):tag('缺配对证据')}</div>
 <div class="statswell">${[['实验',g.experiment],['计算',g.computed],['配对',g.pairs]].map(([k,v])=>`<div>${k}<b>${v?nfmt(v):'—'}</b></div>`).join('')}</div>
 <h3>可核对的实验</h3>${pairs.map(t=>`<a class="cmd" href="${mapLink(t)}">${pairs.length>1?esc(groupTitle(t))+' · ':''}${t.count} 条训练配对　${stripe(t)} ${arrow}</a>`).join('')}
 ${judged?`<a href="#samples/${name}/${S.active}" class="cmd">固定能轴 · ${systems[name].scans.length} 条参考谱 ${arrow}</a>`:''}
 ${!pairs.length&&!judged?'<p>当前没有可公开的逐组开发结果。</p>':''}
 <details><summary>证据边界</summary><p>按化学式归集。结构、价态、相与实验条件仍需独立确认。目录含 ${g.confirmed} 条高置信配对（Atlas 原标记 A），${g.variants} 个附加版本，${g.derived} 条补全组成记录。未开放留出集的谱形。</p></details></section>
 <section class="panel"><h2>选择计算方法</h2><div class="methodSelect"><label>目标物理量${options('targetProperty','目标物理量',Object.entries(DB.catalog.observables).map(([k,v])=>[k,v[0]]),q)}</label><label>候选方法${options('matchedMethod','候选方法',[[ '', '请选择方法'],...available.map(m=>[m.id,m.name])],method||'')}</label></div>
 ${selected?`<div class="evidenceTitle"><h3>${esc(selected.method)}</h3><p>${esc(selected.summary)}</p><p>${esc(selected.limits)}</p></div>`:'<p>请重新选择与物理量匹配的方法。</p>'}
 <p>仅按目标物理量初筛。${g.edge!=='K'?'该吸收边的支持范围待核实。':''}请确认样品属于${selected?.classes.map(x=>({solid:'固体',shell:'局域壳层',molecule:'分子',mixture:'混合物',foil:'金属箔'})[x]).join('或')||'相应体系'}。</p>
 ${actions}<details><summary>验收与投稿</summary><p>${esc(info[4])}</p>
 <a class="cmd" href="${issueUrl('task',{algorithm:selected?.name||'待选',systems:name+' · '+g.absorber+' '+g.edge,observable:info[0],title:'[benchmark] '+name+' '+info[0],target:name})}">提议这项基准 ${out}</a>
 </details>${selected?`<a href="${methodDiscoveryURL(method,name,g.absorber,g.edge,q)}" class="cmd">查看方法与输入 ${arrow}</a>`:''}</section></div>
 ${registered.length?`<section class="panel related"><h2>同名体系的公开贡献</h2>${registered.map(rowItem).join('')}</section>`:''}`
 $('#targetProperty').onchange=e=>location.hash=channelsURL(name,g.absorber,g.edge,'',e.target.value)
 $('#matchedMethod').onchange=e=>location.hash=channelsURL(name,g.absorber,g.edge,e.target.value,q)
 if($('#toAgent'))$('#toAgent').onclick=()=>copyToAgent(handoffMaterial(name,g.absorber,g.edge,method,q))
}

function pairPage(t){
 const o=materialsMap(),name=t.name.split(' / ')[0]
 const flat=t.flat-t.mae,peak=Math.max(...t.bands.map(Math.abs))
 const repeats=(k,v)=>`<div class="obrow"><span>${k}</span><span>${v[0]?v[0]+' 对':'没有可比记录'}</span><b>${v[1]===null?'—':fmt(v[1],5)}</b></div>`
 main.innerHTML=subtitle(esc(groupTitle(t))+' · '+t.element+' '+t.edge,`<a class="soft" href="#overview/error/all/group=${materialKey(t)}">返回分项</a><a class="primary" href="${channelsURL(name,t.element,t.edge)}">查找方法 ${arrow}</a>`)+
 `<div class="sampleCols"><section class="panel ocean"><div class="oceanhead"><h2>理论减实验</h2><span>首峰对齐 · ${t.count} 条配对</span></div>
 <div class="bandsigned">${t.bands.map((b,i)=>`<div><span>${o.bands[i]} 至 ${o.bands[i+1]} eV</span><div><i style="width:${Math.abs(b)*49/(peak||1)}%;${b<0?'right:50%;background:#6ad2ee':'left:50%'}"></i></div><b>${b>0?'+':''}${fmt(b,4)}</b></div>`).join('')}</div>
 <p>按能区平均带符号偏差。正负误差可能抵消。</p></section>
 <section class="panel"><h2>谱形误差</h2>
 <div class="statswell"><div>配对 MAE<b>${fmt(t.mae,4)}</b></div><div>恒定谱<b>${fmt(t.flat,4)}</b></div></div>
 <div class="callout ${flat>0?'':'warn'}">比恒定谱${flat>0?'低':'高'} ${fmt(Math.abs(flat),5)}</div>
 <h3>能辨认材料吗？</h3><p>${t.hit===null?'同元素同边下只有一个候选，无法判断识别能力。':`${t.candidates} 种候选中，首选命中率 ${barPct(t.hit)}。最接近的其他材料是 ${esc(t.near)}。`}</p><a href="#research/atlas-map" class="cmd">查看检索方法 ${arrow}</a></section></div>
 <div class="sampleCols related"><section class="panel"><h2>重复实验 · 成对 MAE 中位数</h2>
 ${repeats('同来源',t.same)}${repeats('跨来源',t.cross)}
 <p>排除相同数组。相同材料标识无法证明是同一件实物。来源不同也可能包含制样差异。</p>
 <a class="cmd" href="#research/facility-repeat">查看按线站的检验 ${arrow}</a></section>
 <section class="panel"><h2>材料证据</h2><p>训练组内有 ${t.confirmed} 条高置信配对（Atlas 原标记 A），${t.variants} 种不同理论谱。验证和测试组未用于此处评分。</p>
 <a href="${formulaURL(name,t.element,t.edge)}" class="cmd">查看全库同名材料 ${arrow}</a>
 ${t.edge==='K'?`<a href="${labFor(name,t.element,t.edge)}" class="cmd">在工作台分析自己的光谱 ${arrow}</a>`:''}
 <a href="#research/atlas-residuals" class="cmd">检查对齐与留出划分 ${arrow}</a></section></div>`
}
function setBenchNavigation(){
 bind('browse',v=>location.hash=v==='suite'?'#tasks':'#tasks/'+v)
}
function taskHub(id,a,b){
 if(id==='find')return launchSearch(id,a,b)
 const {rows,methods,obs}=directory()
 const hit=rows.find(x=>x.id===id)
 if(id==='slice'||hit||id==='auto')return matrixView(hit,a,b)
 const lab=materialsMap()
 const track=[
  ['atlas-map','材料谱形误差',lab.materials.length+' 个配对组','谱形 MAE','相对首峰 · 训练组','#overview','已评测','ChartSpline'],
  ['cross-source','跨来源材料检索','301 条查询','首选命中率','同元素、同边 · 来源留出','#overview/identify','已评测','ScanSearch'],
  ['xas-k','近边谱精度与速度',models.length+' 种实现','误差与耗时','FEFF10 · 固定能轴','#front','开发集','Gauge'],
  ['facility-repeat','实验重复性','8 个对照组','成对 MAE','同光源与跨光源','#research/facility-repeat','已评测','Microscope'],
  ['ti-o','Ti 氧化物光谱一致性','13 个位点','Spearman 相关性','OCEAN、exciting、XSpectra','#literature','文献对照','Layers'],
  ...DB.contributions.items.filter(t=>t.kind==='task').map(t=>['open-'+t.id,t.title,t.tags.systems.join(' · '),t.tags.observable,t.summary,entryLink(t),DB.contributions.results.some(r=>r.task===t.id&&r.status==='replayed')?'已重算':'征集中','GitPullRequest']),
  ...Object.values(tasks).filter(t=>t.id!=='xas-k').map(t=>[t.id,t.title,t.systems.join(' · '),t.observable,t.summary,'#join/benchmark/'+t.id,'征集中','CircleDashed'])
 ]
 const current=track.find(r=>r[0]===id)
 main.innerHTML=subtitle('基准任务',benchNavigation('suite'))+`<div class="taskCols"><section class="panel listbox">
 <div class="row searchTasks"><div class="finder">${icon('Search')}<input id="taskSearch" type="search" aria-label="搜索基准任务" placeholder="搜索任务、物理量、方法"></div>
 ${options('taskState','任务状态',[['','全部任务'],['open','可查看结果'],['new','征集中']],'')}</div><div id="benchRows"></div></section>
 <aside class="panel" id="question"></aside></div>`
 setBenchNavigation()
 let choice=current||track[0]
 function render(){
  const state=$('#taskState').value,s=cleanName($('#taskSearch').value)
  const subset=track.filter(t=>(!state||(state==='new')===(t[6]==='征集中'))&&cleanName(t.join(' ')).includes(s))
  if(!subset.includes(choice))choice=subset[0]
  $('#benchRows').innerHTML=subset.map(t=>`<button class="benchRow" data-task="${t[0]}" aria-pressed="${choice===t}"><span class="sqic">${icon(t[7],21)}</span><span><b>${esc(t[1])}</b><small>${esc(t[2])}　·　${esc(t[3])}</small></span>${tag(t[6],t[6]==='已评测'?'green':t[6]==='开发集'?'light':'')}${icon('ChevronRight')}</button>`).join('')||'<div class="empty">没有匹配的任务</div>'
  bind('task',k=>{choice=track.find(t=>t[0]===k);render();if(innerWidth<860)$('#question').scrollIntoView({block:'start'})})
  if(!choice){$('#question').innerHTML='<a href="#join/benchmark">提出新的评测任务 →</a>';return}
  const [key,title,scope,target,desc,url,stateName,ico]=choice,open=key.startsWith('open-')&&entryById(key.slice(5)),t=tasks[key],p=studiesDB().plans[key]||(key==='xas-k'?studiesDB().plans['window-control']:null)
  history.replaceState(null,'','#tasks/'+key)
  $('#question').innerHTML=`<div class="row"><span class="sqic">${icon(ico,22)}</span>${tag(stateName)}</div><h2>${esc(title)}</h2>
   <p>${esc(t?.summary||p?.hypothesis||desc)}</p>
   <div class="taskmetrics"><div>范围<b>${esc(scope)}</b></div><div>指标<b>${esc(target)}</b></div></div>
   <h3>验收条件</h3><p>${esc(t?.requirement||p?.condition||(open&&Object.values(open.contract.conditions).join(' · '))||'同一吸收位点，对比三种程序。程序间一致性不能说明实验精度。')}</p>
   <div class="actionstack"><a class="primary" href="${url}">${stateName==='征集中'?'参与出题':'查看评测'} ${arrow}</a>
   ${p?`<div class="tools"><button class="soft" id="getTask">${icon('Download')} 任务包</button><button class="plain" id="taskAgent">${icon('Copy')} 复制给 Agent</button></div>`:''}
   ${key==='xas-k'?'<a class="soft" href="#submit">创建计算分支 →</a>':''}
   ${open?`<a class="soft" href="#reviews/measure/${open.id}">提交计算结果 ${arrow}</a>`:t?`<a href="${tree}tasks/${t.id}.json">任务定义 ${out}</a>`:p?`<a href="#research/${p.id}">查看研究与复算 ${arrow}</a>`:`<a href="${DB.catalog.ti.url}">原始论文 ${out}</a>`}</div>`
  if(p){$('#getTask').onclick=()=>save({plan:p,task:t||null,command:agentText(p),reference:key==='xas-k'?reference:undefined,files:recordOf(p.id)?.files},p.id+'-task');$('#taskAgent').onclick=()=>copyStudy(p)}
 }
 $('#taskSearch').oninput=render;$('#taskState').onchange=render;render()
}
function matrixView(initial,selected,which){
 const {rows,methods,obs}=directory()
 let q=has(obs,selected)?selected:'mu',s=initial||rows[0],m=methods.find(k=>k.id===which?.split('?')[0])||methods[0],kind='all'
 main.innerHTML=subtitle('基准任务',benchNavigation('slice'))+`<div class="row facetline matrixfilters">${systemSearch('筛选矩阵内的参考体系')}
 ${options('method','算法或方法',methods.map(x=>[x.id,x.name]),m.id)}${options('observable','物理量',Object.entries(obs).map(([k,v])=>[k,v[0]]),q)}
 ${options('cellfilter','评测证据',[['all','全部状态'],['score','有实验分数'],['paper','有文献对照'],['pending','待评测']],kind)}</div>
 <div class="maplayout"><section class="panel maparea"><div class="row"><h2>参考体系与方法</h2><a href="#tasks/find">查询全库 ${arrow}</a></div>
 <div class="matrixclip scroll" id="matCells"></div><div class="row maplegend">数值为实测 MAE，文献为程序间对照，圆点为候选，空白为未关联。</div></section><aside id="question" class="panel"></aside></div>`
 setBenchNavigation()
 function render(){
  const optionsList=methods.filter(t=>t.targets.includes(q))
  const visible=rows.filter(r=>kind==='all'||optionsList.some(t=>evidence(t,r,q)===kind))
  const state=evidence(m,s,q),scored=state==='score'
  history.replaceState(null,'','#tasks/'+s.id+'/'+q+'/'+m.id)
  $('#matCells').innerHTML=`<table class="maptable"><thead><tr><th>材料 · 边</th>${optionsList.map(t=>`<th class="${m===t?'focus':''}">${esc(t.name)}</th>`).join('')}</tr></thead><tbody>${visible.map(r=>`<tr><th>${esc(r.label)}</th>${optionsList.map(t=>{
   const st=evidence(t,r,q),on=m===t&&s===r
   if(st==='na')return '<td></td>'
   return `<td><button data-grid="${r.id}/${t.id}" class="${st} ${on?'is':''}" title="${esc(r.label+' · '+t.name+' · '+stateName[st])}">${st==='score'?fmt(Math.min(...models.map(x=>stat(x,r.name).error)),4):st==='paper'?'文献':'·'}</button></td>`
  }).join('')}</tr>`).join('')}</tbody></table>`
  const area=$('#matCells'),cell=area.querySelector('.is')
  if(cell){area.scrollTop=Math.max(0,cell.offsetTop-120);area.scrollLeft=Math.max(0,cell.offsetLeft-180)}
  area.onclick=e=>{const el=e.target.closest('[data-grid]');if(!el)return
   const [a,b]=el.dataset.grid.split('/');s=rows.find(x=>x.id===a);m=methods.find(t=>t.id===b);$('#method').value=m.id;render()
   if(innerWidth<820)$('#question').scrollIntoView()
  }
  $('#question').innerHTML=`${tag(stateName[state],scored?'green':'light')}<h2>${esc(s.name)}</h2><p>${s.edge}　·　${obs[q][0]}</p><div class="insight"><b>${m.name}</b><p>${m.method}</p></div>
  ${state==='na'?'<p>该组合缺少适用证据，请更换方法或物理量。</p>':baselineLink(m,s,q)}
  <div class="actionstack">${scored?`<a href="#front/${S.active}/${s.name}/variant" class="primary">查看同机结果 ${arrow}</a>`:state==='paper'?`<a class="primary" href="#literature/${s.id}">查看文献对照 ${arrow}</a>`:''}
  ${m.id==='feff'&&q==='mu'&&s.kind==='solid'?`<a class="soft" href="${scored?'#lab/'+S.active+'/'+s.name:'#lab/'+S.active+'/custom/'+s.id}">打开工作台 ${arrow}</a>`:''}
  <a class="soft" href="#methods/${m.id}/${s.id}">查看方法 ${arrow}</a>
  <a href="${issueUrl('task',{algorithm:m.name,systems:s.label,observable:obs[q][0],title:'[benchmark] '+s.label})}">贡献新证据 ${out}</a></div>`
 }
 $('#method').onchange=e=>{m=methods.find(x=>x.id===e.target.value);render()}
 $('#observable').onchange=e=>{q=e.target.value;render()}
 $('#cellfilter').onchange=e=>{kind=e.target.value;render()}
 findSystem(rows,k=>{s=rows.find(r=>r.id===k);render()})
 render()
}
