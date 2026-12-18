'use strict'

function directory(){
 const {systems:materials,methods,observables:obs,ti}=DB.catalog
 const priority=['FeO','Pd','NiO','Cr2O3','Cu2O','Co3O4','Fe2O3','SrTiO3','Ni','Cu','Zn','V','Fe','TiO2']
 const nominal=materials.map(([name,el])=>({id:name+'-'+el,name,el,kind:'solid',edge:el+' K',label:name+' · '+el+' K'}))
 const first=priority.map(f=>nominal.find(s=>s.name===f)).filter(Boolean)
 const crystals=ti.samples.map(([code,name],i)=>({id:'ti'+i,name,el:'Ti',edge:'Ti K',kind:'solid',label:name+' · Ti K',code}))
 const more=[['foilcu','Cu 箔','Cu','foil'],['foilpd','Pd 箔','Pd','foil'],['complex','铁氧化物混相','Fe','mixture'],
 ['aqua','H₂O','O','molecule'],['carbon','CO','C','molecule'],['ammonia','NH₃','N','molecule'],['nitrogen','N₂','N','molecule'],
 ['nio','NiO','Ni','shell'],['feo','FeO','Fe','shell'],['coo','CoO','Co','shell'],['cuo','CuO','Cu','shell'],['metalfe','Fe','Fe','shell']].map(([id,name,el,kind])=>{
  const edge=el+(kind==='shell'?' L₂,₃':' K')
  return {id,name,el,kind,edge,label:name+' · '+edge}
 })
 const rows=[...first.slice(0,2),...crystals.slice(0,3),...first.slice(2,6),...more,...first.slice(6),...crystals.slice(3),...nominal.filter(s=>!first.includes(s))]
 return {rows,methods,obs,ti}
}
function cleanName(x){return String(x).normalize('NFKC').toLowerCase().replace(/[\s·-]/g,'')}
function evidence(m,s,o){
 if(!m.targets.includes(o)||!m.classes.includes(s.kind))return 'na'
 if(o==='mu'&&m.id==='feff'&&['FeO-Fe','Pd-Pd'].includes(s.id))return 'score'
 if(o==='mu'&&s.code&&['ocean','xspectra','exciting'].includes(m.id))return 'paper'
 return 'pending'
}
const stateName={score:'实验评分',paper:'文献对照',pending:'待评测',na:'未关联'}
function searchAll(){
 const {rows,methods,obs}=directory()
 const tools=methods.map(m=>[m.name,m.category,'#methods/'+m.id,[m.name,m.method,m.category,m.id]])
 const resources=[
  ...Object.entries(pages).map(([id,name])=>[name,'页面','#'+id]),
  ...(DB.software?.stages||[]).map(t=>[t.name+' '+t.id,'代码','#software/'+t.id]),
  ...DB.branches.records.map(t=>[t.request.title,'计算对照','#runs/'+t.id]),
  ...planList().map(p=>[p.title+' '+p.tags.algorithm,'研究','#research/'+p.id]),
  ...Object.keys(studiesDB().people).map(k=>[k,'研究者','#researchers/'+k]),
  ...Object.entries(obs).map(([k,v])=>[v[0]+' '+v[1],'物理量','#tasks/auto/'+k]),
  ...models.map(v=>[display(v),'计算图','#architectures/'+v.architecture+'/'+v.id])
 ]
 const standards=rows.map(s=>[s.label,'参考体系','#tasks/'+s.id+'/auto'])
 const community=(DB.contributions?.items||[]).map(t=>{
  const what=categoryName[t.kind]||'投稿'
  const language=[...new Set((t.source||[]).map(f=>f.language).filter(Boolean))]
  const aliases=[t.title,t.id,t.author,what,t.tags.algorithm,...t.tags.systems,t.tags.observable,...language]
  return [t.title,[what,...language].join(' · '),entryLink(t),aliases]
 })
 pop('搜索',`<div class="finder">${icon('Search')}<input id="global" type="search" autocomplete="off" maxlength="100" aria-label="全站搜索" placeholder="搜索材料、工具、研究或编程语言"></div><div id="matches" class="searchGroups"></div>`)
 const el=$('#global'),matches=$('#matches')
 let nonce=0
 const group=(head,entries)=>entries.length?`<section><h3>${head}</h3>${entries.map(([name,what,url])=>`<a class="cmd" href="${esc(url)}"><span>${esc(name)}</span><small>${esc(what)} ${arrow}</small></a>`).join('')}</section>`:''
 matches.onclick=e=>{if(e.target.closest('a'))modal.close()}
 const search=async()=>{
  const seq=++nonce,q=cleanName(el.value)
  const tokens=el.value.trim().split(/\s+/).map(cleanName)
  const select=items=>items.filter(([name,,,aliases])=>{
   const text=cleanName((aliases||[name]).join(' '))
   return text.includes(q)||tokens.every(t=>text.includes(t))
  }).sort((a,b)=>Number(cleanName(b[0])===q)-Number(cleanName(a[0])===q))
  const standardTools=group('标准方法',select(tools).slice(0,q?16:3))
  const links=group('页面与研究',select(resources).slice(0,q?8:6))
  const registrations=group('社区贡献',select(community).slice(0,q?12:3))
  const prepared=group('参考体系',select(standards).slice(0,4))
  matches.innerHTML=standardTools+(q?'<div id="formulaMatches"></div>'+registrations+links+prepared:links+registrations)
  matches.scrollTop=0
  if(!q)return
  let materials=''
  try{
   const info=await atlasQuery({...discoveryQuery(el.value),limit:5})
   materials=group('材料库',info.rows.map(x=>{
    const g=x.groups.find(t=>t.absorber&&t.edge&&t.experiment)||x.groups.find(t=>t.absorber&&t.edge)||x.groups[0]
    return [x.formula,[g.absorber,g.edge].filter(Boolean).join(' ')||'未标边',formulaURL(x.formula,g.absorber,g.edge)]
   }))
  }catch{materials='<p>材料索引未载入，仍可打开方法和研究记录。</p>'}
  if(!el.isConnected||nonce!==seq)return
  matches.querySelector('#formulaMatches').innerHTML=materials
  if(!matches.textContent)matches.innerHTML='<p>未找到匹配项。可以尝试化学式、计算程序或登记语言。</p>'
 }
 el.oninput=search
 matches.parentElement.onkeydown=e=>{
  if(e.isComposing||!matches.isConnected)return
  const list=[...matches.querySelectorAll('.cmd')]
  if(e.key==='Enter'&&e.target===el){e.preventDefault();list[0]?.click()}
  if(e.key==='ArrowDown'||e.key==='ArrowUp'){
   e.preventDefault()
   const i=list.indexOf(document.activeElement)+(e.key==='ArrowDown'?1:-1)
   if(list[i])list[i].focus()
   else el.focus()
  }
 }
 el.focus();search()
}
function systemSearch(label='搜索化学式、吸收元素或晶相'){
 return `<div class="finder">${icon('Search',17)}<input aria-label="${esc(label)}" placeholder="${esc(label)}" type="search" id="materialQuery" autocomplete="off" maxlength="100" aria-controls="suggest" aria-expanded="false"><div id="suggest" hidden></div></div>`
}

// "Fe2O3 Fe K", "NiO L3" and "Ti K" retain the selected absorber and edge.
// Do not turn the nominal formula into a phase, a station or a sample ID.
function discoveryQuery(value){
 const tokens=value.trim().normalize('NFKC').replace(/L2，3/ig,'L2,3').split(/\s+/)
 const query={}
 if((tokens.length>1||tokens[0]!=='K')&&/^(K|L(?:[123]|2,3)?)$/i.test(tokens.at(-1)))query.edge=tokens.pop().toUpperCase()
 if((tokens.length>1||query.edge)&&/^[A-Za-z]{1,2}$/.test(tokens.at(-1)))query.absorber=tokens.pop()
 query.q=tokens.join(' ')
 return query
}

function findSystem(rows,onPick,onFormula){
 const el=$('#materialQuery'),box=$('#suggest')
 let seq=0,timer,enter=false
 const close=()=>{seq++;clearTimeout(timer);enter=false;box.hidden=true;el.setAttribute('aria-expanded','false')}
 const finish=()=>{el.value='';close()}
 const items=()=>[...box.querySelectorAll('.cmd:not(:disabled)')]
 const run=async(cur,offset=0)=>{
  if(!box.isConnected||cur!==seq)return
  const term=cleanName(el.value),query=discoveryQuery(el.value)
  const matching=rows.filter(t=>cleanName(t.label+' '+(t.code||'')).includes(term))
   .sort((a,b)=>Number(cleanName(b.name)===term)-Number(cleanName(a.name)===term))
  const exact=matching.filter(t=>cleanName(t.name)===term)
  const curated=exact.length?exact:matching.slice(0,term?3:4)
  const group=curated.length?`<div class="suggestTitle">参考体系</div>${curated.map(r=>`<button class="cmd" data-hit="${esc(r.id)}">${esc(r.label)} ${arrow}</button>`).join('')}`:''
  let page
  try{page=await atlasQuery({...query,limit:6,offset})}catch{}
  if(!box.isConnected||cur!==seq)return
  const priority=g=>g.absorber&&g.edge?(g.experiment?0:1):2
  const channels=page?.rows.flatMap(r=>[...r.groups].sort((a,b)=>priority(a)-priority(b)).map(g=>({r,g})))||[]
  const atlas=page&&channels.length?`<div class="suggestTitle">材料库 · ${nfmt(page.total)} 个名义式</div>${channels.map(({r,g},i)=>{
   const key=formulaURL(r.formula,g.absorber,g.edge)
   const tag=`<b>${esc(r.formula)} · ${edgeLabel(g)}</b><span>${g.experiment?nfmt(g.experiment)+' 条实测索引':g.computed?nfmt(g.computed)+' 条计算索引':'待核对'} ${arrow}</span>`
   return onFormula?`<button class="cmd" data-indexhit="${i}" data-name="${esc(r.formula)}" data-absorber="${esc(g.absorber)}" data-edge="${esc(g.edge)}">${tag}</button>`:`<a href="${key}" class="cmd">${tag}</a>`
  }).join('')}<div class="suggestPages">${offset?'<button class="plain" id="earlierMatches">上一页</button>':''}${offset+page.limit<page.total?'<button class="plain" id="laterMatches">下一页</button>':''}
  <a href="#materials/search/${new URLSearchParams(query)}">浏览材料库 ${arrow}</a></div>`:page?'':'<button id="retryMatches" class="plain">材料索引加载失败，点击重试</button>'
  box.innerHTML=(offset?'':group)+atlas||'<a href="#join/benchmark" class="cmd">暂无匹配，提议新体系 →</a>'
  box.scrollTop=0
  for(const b of box.querySelectorAll('[data-hit]'))b.onclick=()=>{finish();onPick(b.dataset.hit)}
  for(const b of box.querySelectorAll('[data-indexhit]'))b.onclick=async()=>{
   const {r,g}=channels[+b.dataset.indexhit]
   // Search may contain an edge or an absorber. The detail selector still
   // needs the other channels for this formula, just like a page reload.
   if(query.edge||query.absorber){
    const token=++seq
    try{
     const result=await atlasQuery({formula:r.formula})
     if(!box.isConnected||token!==seq)return
     const row=result.rows.find(t=>t.formula===r.formula)
     const channel=row?.groups.find(t=>t.absorber===g.absorber&&t.edge===g.edge)
     if(!channel)throw Error('channel')
     finish();onFormula(row,channel)
    }catch{if(token===seq)msg('无法读取完整吸收边列表，请重新选择。')}
   }else{finish();onFormula(r,g)}
  }
  for(const [key,step] of [['earlierMatches',-6],['laterMatches',6],['retryMatches',0]]){
   const b=$('#'+key)
   if(b)b.onclick=()=>{el.focus();const task=++seq;run(task,offset+step)}
  }
  if(enter){enter=false;items()[0]?.click()}
 }
 const update=()=>{
  const cur=++seq
  clearTimeout(timer);enter=false
  el.setAttribute('aria-expanded','true')
  box.hidden=false
  box.innerHTML='<div class="suggestTitle" role="status">正在查询材料与参考体系…</div>'
  timer=setTimeout(()=>run(cur),el.value?100:0)
 }
 el.oninput=update
 el.onfocus=()=>{if(box.hidden)update()}
 el.onclick=()=>{if(box.hidden)update()}
 el.parentElement.onkeydown=e=>{
  if(e.isComposing)return
  if(e.key==='Escape'){e.preventDefault();el.focus();close();return}
  if(e.key==='Enter'&&e.target===el){
   e.preventDefault()
   if(box.hidden)update()
   const first=items()[0]
   if(first)first.click();else enter=true
  }
  if(e.key==='ArrowDown'||e.key==='ArrowUp'){
   e.preventDefault()
   if(box.hidden){update();return}
   const list=items(),index=list.indexOf(document.activeElement),next=index+(e.key==='ArrowDown'?1:-1)
   if(next<0||!list[next])el.focus()
   else list[next].focus()
  }
 }
 el.parentElement.onfocusout=e=>{if(!el.parentElement.contains(e.relatedTarget))close()}
 return close
}
const methodDiscoveryURL=(method,f,a,e,obs='',family='')=>{
 const p=new URLSearchParams({formula:f,absorber:a,edge:e})
 if(obs)p.set('obs',obs)
 if(family)p.set('family',family)
 return '#methods/'+(method||'all')+'/catalog?'+p
}
const methodKinds={solid:'晶体',molecule:'分子',shell:'局域多重态',mixture:'混相',foil:'金属箔'}
function isPotentialMethod(method,formula,el,edge,obs){
 // These are registered use cases, not a claim about the whole code.
 if(!method||!formula||!el||obs&&!method.targets.includes(obs))return false
 if(edge==='K')return method.classes.some(c=>c!=='shell')
 if(['L2','L3','L2,3'].includes(edge))return method.classes.includes('shell')
 return false
}
function methodMatches(m,s,q){
 if(q&&!m.targets.includes(q))return false
 if(!s)return true
 if(!s.row)return m.classes.includes(s.kind)
 return isPotentialMethod(m,s.name,s.el,s.channel,q)
}
function syncMethodNav(container,section,url){
 // The router inserts this second level after the page function has returned.
 queueMicrotask(()=>{
  if(!container.isConnected)return
  const a=$('main>.subnav a[href^="#'+section+'"]')
  if(a)a.href=url
  const active=$('main>.subnav a.selected')
  if(active)active.href=location.hash
 })
}
function library(id,siteId=''){
 const {rows,methods,obs}=directory(),params=new URLSearchParams(siteId.split('?')[1])
 const source=siteId.split('?')[0]
 const catalog=source==='catalog'
 const groups=[...new Set(methods.map(m=>m.category))]
 let site=rows.find(t=>t.id===source),choice=methods.find(m=>m.id===id)
 let target=has(obs,params.get('obs'))?params.get('obs'):''
 let resolving=catalog,problem='',queryVersion=0
 const family=groups.includes(params.get('family'))?params.get('family'):''
 main.innerHTML=subtitle('方法库',`<a href="#join/method" class="primary">${icon('Plus')} 提交方法</a>`)+
 `<div class="tasktools methodFilters">${systemSearch('搜索材料或吸收边，如 NiO L3')}${options('observable','目标物理量',[['','全部物理量'],...Object.entries(obs).map(([k,t])=>[k,t[0]])],target)}${options('family','方法类别',[['','全部类别'],...groups.map(n=>[n,n])],family)}<button id="allmethods" class="soft">清除筛选</button></div>
 <div id="methodContext"></div>
 <div class="methodlayout methodDiscovery">
 <section class="methodShelf panel"><div class="row" id="filterfeedback"></div>
 <div class="finder toolQuery">${icon('Search',16)}<input type="search" id="toolQuery" aria-label="查找工具名称或方法" maxlength="80" autocomplete="off" placeholder="查找工具或算法" value="${esc((params.get('tool')||'').slice(0,80))}"></div>
 <div class="results" id="methodrows"></div></section>
 <div id="methodcard"></div></div>`
 const context=$('#methodContext'),card=$('#methodcard'),shelf=$('#methodrows'),feedback=$('#filterfeedback')
 const setChannel=(row,g)=>{
  const channel=g.edge,el=g.absorber
  site={row,g,name:row.formula,el,channel,label:row.formula+' · '+(el||'未标元素')+' '+(channel||'未标边')}
 }
 const show=(row,g)=>{
  queryVersion++;resolving=false;problem=''
  setChannel(row,g);render()
 }
 function clearSite(){
  queryVersion++;resolving=false;problem='';site=null;render()
 }
 function currentAddress(group){
  if(site?.row)return methodDiscoveryURL(choice?.id,site.name,site.el,site.channel,target,group)
  const p=new URLSearchParams()
  if(target)p.set('obs',target)
  if(group)p.set('family',group)
  return '#methods/'+(choice?.id||'all')+(site||p.size?'/'+(site?.id||'all')+(p.size?'?'+p:''):'')
 }
 function scope(){
  if(!site){context.innerHTML='';return}
  const row=site.row
  const optionsList=row?.groups.map((g,k)=>[String(k),(g.absorber||'未标元素')+' '+(g.edge||'未标边')])
  context.innerHTML=`<div class="focusSample">
   <div class="tools"><button id="dropSite" class="plain" aria-label="移除选中材料">${icon('X',16)}</button><strong>${esc(row?site.name:site.label)}</strong>
    ${row?options('methodChannel','选择吸收边',optionsList,String(row.groups.indexOf(site.g))):''}</div>
   ${row?`<span>仅按名义式与吸收边初筛，物相和适用性待核对</span><a id="selectedFormula" href="${formulaURL(site.name,site.el,site.channel)}">材料详情 ${arrow}</a>`:
     `<span>参考体系 · ${esc(methodKinds[site.kind])}</span>`}
   </div>`
  $('#dropSite').onclick=clearSite
  if(row)$('#methodChannel').onchange=e=>show(row,row.groups[+e.target.value])
 }
 function placeholder(title,action=''){
  shelf.innerHTML='';feedback.textContent='方法筛选'
  syncMethodNav(card,'baselines','#baselines')
  card.innerHTML=`<section class="panel discoveryBlank"><h2>${esc(title)}</h2>${action}</section>`
 }
 function render(){
  if(!card.isConnected||resolving||problem)return
  const group=$('#family').value
  const needle=cleanName($('#toolQuery').value)
  const matches=methods.filter(m=>(!group||m.category===group)&&methodMatches(m,site,target)&&cleanName([m.name,m.method,m.category,m.id].join(' ')).includes(needle))
  const previous=choice
  if(!matches.includes(choice))choice=matches[0]
  scope()
  const base=currentAddress(group)
  const uri=base+(needle?(base.includes('?')?'&':base.split('/').length<3?'/all?':'?')+new URLSearchParams({tool:$('#toolQuery').value}):'')
  const baselineURL=choice?'#baselines/'+choice.id+(uri.split('/').length>2?'/'+uri.split('/').slice(2).join('/'):''):'#baselines'
  if(location.hash!==uri)history.replaceState(null,'',uri)
  if(!matches.length){
   const channelGap=site?.row&&(!site.el||!['K','L2','L3','L2,3'].includes(site.channel))
   placeholder('当前组合没有登记候选',`<p>${channelGap?'缺少该吸收边的明确登记，不能直接套用其他壳层。':'可修改目标物理量或方法类别。目录未收录的能力仍可提交核对。'}</p>
   <div class="tools"><button class="soft" id="clearProperties">清除方法与物理量限制</button><a href="#join/method">补充方法 ${arrow}</a></div>`)
   $('#clearProperties').onclick=()=>{$('#observable').value=target='';$('#family').value='';$('#toolQuery').value='';render()}
   return
  }
  syncMethodNav(card,'baselines',baselineURL)
  feedback.innerHTML=`<h2>${matches.length} 种${site||target||group||needle?'候选方法':'登记方法'}</h2><a href="${baselineURL}">工具基线 ${arrow}</a>`
  shelf.innerHTML=matches.map(m=>{
   const ic=({'机器学习':'Network','数据分析':'Activity','多体响应':'Orbit','多重态':'Layers','芯空穴 DFT':'Grid2X2'})[m.category]||'Atom'
   return `<button data-tool="${m.id}" class="toolitem ${choice===m?'active':''}" aria-pressed="${choice===m}"><div class="symbol">${icon(ic,18)}</div><div><strong>${esc(m.name)}</strong><span>${esc(m.method)}</span></div>${icon('ChevronRight',16)}</button>`
  }).join('')
  const m=choice,b=DB.catalog.baselines[m.id],q=target||b.observable
  const nominal=!!site?.row
  const sys=site||rows.find(s=>s.id===b.target&&evidence(m,s,q)!=='na')||rows.find(s=>s.code&&evidence(m,s,q)==='paper')||rows.find(s=>evidence(m,s,q)!=='na')
  const state=nominal?'pending':sys?evidence(m,sys,q):'na'
  const explicit=site||target&&target!==b.observable
  const scopedName=explicit?sys?.label||'待选体系':b.system
  const measured=state==='score',paper=state==='paper'
  const metric=measured?stat(byId(b.model),explicit?sys.name:'all').error:null
  const next=k=>nominal?channelsURL(sys.name,sys.el,sys.channel,m.id,k):'#tasks/'+sys.id+'/'+k+'/'+m.id
  const task=next(q)
  const lab=m.id==='feff'&&q==='mu'&&(nominal?site.channel==='K':sys.kind==='solid')
  const workspace=lab?'#lab/'+(measured?b.model:S.active)+'/'+(nominal?'custom/catalog?'+new URLSearchParams({formula:site.name,absorber:site.el}):measured?sys.name:'custom/'+sys.id):''
  const badge=measured?'实测对照':paper?'程序间文献对照':nominal?'适用性待核对':'待复算'
  const partial=nominal&&['L2','L3'].includes(site.channel)&&q==='multiplet'
  const status=measured?'固定能轴 MAE '+fmt(metric,5):paper?'同位点谱形相关性':'暂无同任务分数'
  const warning=previous&&previous!==choice&&!matches.includes(previous)?`<p class="methodChange">${esc(previous.name)} 不在当前筛选范围，已展示 ${esc(choice.name)}。</p>`:''
  card.innerHTML=`<section class="panel toolcard">
   ${warning}<div class="row"><div class="tools"><h2>${esc(m.name)}</h2>${tag(m.category,'light')}</div><a href="${esc(m.url)}" target="_blank" rel="noopener">方法文档 ${out}</a></div>
   <p>${esc(m.summary)}</p>
   <div class="pathgraph" aria-label="方法步骤">${m.chain.map((stage,i)=>`<span>${esc(stage)}</span>${i===m.chain.length-1?'':icon('ArrowRight',16)}`).join('')}</div>
   <div class="methodReadout"><div class="row"><b>${esc(scopedName)}</b>${tag(badge,measured?'green':paper?'light':'')}</div>
    <div class="row"><span>${esc(obs[q][0])}　${status}</span><a href="${baselineURL}">标准基线 ${arrow}</a></div>
    ${partial?'<p>当前只选了一条边。评价 L₂,₃ 分支比需同时核对两条吸收边及其标定。</p>':measured?'<p>基线误差高于恒定谱。成绩仅限选定标准样和固定窗口。</p>':paper?'<p>文献比较计算结果的一致性，未评价实验误差。</p>':''}
   </div>
   <div class="inforow"><b>登记场景</b><span>${m.classes.map(c=>esc(methodKinds[c])).join('、')}</span></div>
   <div class="inforow"><b>所需输入</b><span>${esc(m.inputs)}</span></div>
   <div class="inforow"><b>需要核对</b><span>${esc(m.limits)}</span></div>
   <div class="inforow"><b>目标物理量</b><div class="tools">${m.targets.map(k=>`<a class="pill" href="${next(k)}">${esc(obs[k][0])} ${out}</a>`).join('')}</div></div>
   <div class="tools footactions"><a id="methodNext" class="primary" href="${task}">${site?'查看任务条件':'查看示例任务'} ${arrow}</a>
   ${lab?`<a class="soft" id="methodLab" href="${workspace}">光谱工作台</a>`:''}
   ${paper?`<a class="soft" href="#literature/${sys.id}">逐位点对照</a>`:''}
   ${m.id!=='feff'?'':measured?`<a href="#architectures/${byId(b.model).architecture}/${b.model}/response?${sys.name}">计算图 ${arrow}</a>`:`<a href="#software">软件结构 ${arrow}</a>`}
   ${nominal?`<button class="plain" id="methodAgent">${icon('Copy',16)} 复制给 Agent</button>`:''}</div></section>`
  if($('#methodAgent'))$('#methodAgent').onclick=()=>copyToAgent(handoffMaterial(site.name,site.el,site.channel,m.id,q))
  bind('tool',key=>{
   choice=methods.find(t=>t.id===key)
   render()
   shelf.querySelector('.active')?.focus({preventScroll:true})
  })
  const active=shelf.querySelector('.active')
  if(active){
   const pos=active.getBoundingClientRect(),frame=shelf.getBoundingClientRect()
   if(pos.bottom>frame.bottom||pos.top<frame.top)shelf.scrollTop+=pos.top-frame.top-8
   if(pos.left<frame.left||pos.right>frame.right)shelf.scrollLeft+=pos.left-frame.left-8
  }
 }
 async function recover(){
  const version=++queryVersion
  resolving=true;problem=''
  placeholder('正在核对材料与吸收边…')
  const name=params.get('formula')
  let row,g
  try{
   if(name){
    const response=await atlasQuery({formula:name})
    row=response.rows.find(r=>r.formula===name)
    g=row?.groups.find(c=>c.absorber===params.get('absorber')&&c.edge===params.get('edge'))
   }
  }catch{if(version===queryVersion)problem='材料索引暂不可用'}
  if(!context.isConnected||version!==queryVersion)return
  resolving=false
  if(!g){
   problem=problem||'未找到对应材料与吸收边'
   placeholder(problem,'<button class="soft" id="retryMaterial">重新核对</button><a href="#materials">浏览材料库 →</a>')
   $('#retryMaterial').onclick=recover
   return
  }
  show(row,g)
 }
 const hide=findSystem(rows,key=>{queryVersion++;resolving=false;problem='';site=rows.find(t=>t.id===key);render()},show)
 $('#toolQuery').oninput=render
 $('#family').onchange=render
 $('#observable').onchange=e=>{target=e.target.value;render()}
 $('#allmethods').onclick=()=>{hide();$('#materialQuery').value='';$('#observable').value=target='';$('#family').value='';$('#toolQuery').value='';clearSite()}
 if(catalog)recover()
 else if(source&&source!=='all'&&!site){problem='未找到参考体系';placeholder(problem,'<a href="#materials">从材料库重新选择 →</a>')}
 else render()
}
function literature(id,mode='interaction'){
 const {ti,methods}=directory()
 const names=ti.pairs.map(pair=>pair.map(id=>methods.find(m=>id===m.id).name).join(' × '))
 let site=ti.samples.find((_,i)=>id==='ti'+i),metric='rho',sort=null
 main.innerHTML=subtitle('Ti–O–10 对照',`<a class="soft" href="${ti.url}">原文表 V ${out}</a><a class="primary" href="#tasks/ti1/mu/ocean">打开任务地图 ${arrow}</a>`,'Ti K 边　/　文献数据')+
 `<section class="panel literature"><div class="row"><h2>程序间谱形一致性</h2>${segments('particle',[['interaction','考虑相互作用'],['independent','独立粒子']],mode)}</div>
 <div class="row toolbar">${options('litSite','晶体与位点',[['','全部 13 个位点'],...ti.samples.map(([k,name])=>[k,name])],site?.[0]||'')}
 ${options('litMetric','指标',[['rho','Spearman 相关系数 ↑'],['raw','原文对数差异 ↓']],metric)}</div>
 <div id="paperTable"></div><p>来自 Ti–O–10 研究。相关系数按原文 s = log₁₀(1 − ρ) 反算，受舍入影响。每格比较两份理论谱，不代表实验准确性。</p></section>`
 function paint(){
  const index=i=>2+2*i+(mode==='independent'?0:1)
  const score=(t,i)=>metric==='raw'?fmt(t[index(i)],2):fmt(1-10**t[index(i)],4)
  let list=site?[site]:[...ti.samples]
  if(sort!==null)list.sort((a,b)=>a[index(sort)]-b[index(sort)])
  $('#paperTable').innerHTML=`<div class="scroll"><table><thead><tr><th>晶体 · 位点</th>${names.map((n,i)=>`<th><button data-pair="${i}" class="plain">${n} ${sort===i?'↓':''}</button></th>`).join('')}</tr></thead><tbody>
  ${list.map(t=>`<tr><td><a href="#tasks/ti${ti.samples.indexOf(t)}/mu/ocean">${t[1]} ${out}</a></td>${names.map((_,i)=>`<td style="background:rgba(50,111,248,${.02+Math.max(0,-t[index(i)]-1)*.092})">${score(t,i)}</td>`).join('')}</tr>`).join('')}</tbody></table></div>`
  bind('pair',id=>{sort=+id;paint()})
  history.replaceState(null,'','#literature/'+(site?'ti'+ti.samples.indexOf(site):'all')+'/'+mode)
 }
 $('#litSite').onchange=e=>{site=ti.samples.find(t=>t[0]===e.target.value);paint()}
 $('#litMetric').onchange=e=>{metric=e.target.value;paint()}
 bind('particle',key=>{mode=key;togglePress('particle',key);paint()})
 paint()
}
function baselineLink(method,site,obs){
 const item=DB.catalog.baselines[method.id]
 const state=evidence(method,site,obs)
 const value=state==='score'?`MAE ${fmt(stat(byId(item.model),site.name).error,5)}`:
   state==='paper'?'文献对照':item.kind==='pending'?'待复算':'当前任务待复算'
 return `<a class="baselineLink" href="#baselines/${method.id}"><span>工具基线</span><b>${value} ${arrow}</b></a>`
}
function baselines(id){
 const context=location.hash.split('/')[2]||''
 const suffix=context?'/'+context:''
 const scopeQuery=new URLSearchParams(context.split('?')[1])
 const scoped=!!context&&(context.split('?')[0]!=='all'||scopeQuery.has('obs'))
 const {methods,ti,obs,rows}=directory(),refs=DB.catalog.baselines
 const names={measured:'实验实测',paper:'文献对照',pending:'待复算'}
 const pick=methods.find(t=>t.id===id)||methods[0]
 let selected=pick,mode='all',filter='all',text=''
 main.innerHTML=subtitle('工具基线',`<a class="soft" href="${docs}baselines.md">基线规则 ${out}</a>`)+
 `<div class="row basefilters"><div class="finder">${icon('Search')}<input id="baseQuery" type="search" aria-label="查找基线" placeholder="搜索工具或材料"></div>
 ${segments('basefilter',[['all','全部'],['measured','实验实测'],['paper','文献对照'],['pending','待复算']],'all')}</div>
 <div class="basegrid"><div id="baseTools" aria-label="工具"></div><section class="panel" id="baseInspect"></section></div>`
 const bar=(title,value,top,units,n,colour)=>`<div class="measure"><span>${esc(title)}</span><div><i style="width:${Math.min(100,value/top*100)}%;background:${colour}"></i></div><b>${fmt(value,n)}${units}</b></div>`
 function paint(){
  const list=methods.filter(t=>(filter==='all'||refs[t.id].kind===filter)&&cleanName([t.name,t.category,refs[t.id].system,t.method,obs[refs[t.id].observable][0]].join(' ')).includes(text))
  if(!list.includes(selected))selected=list[0]
  $('#baseTools').innerHTML=list.map(m=>`<button data-baseid="${m.id}" aria-pressed="${selected===m}"><span>${esc(m.name)}</span><span class="baseState ${refs[m.id].kind}">${names[refs[m.id].kind]}</span></button>`).join('')
  if(innerWidth<830&&selected)$('#baseTools').scrollLeft=Math.max(0,$('#baseTools button[aria-pressed=true]').offsetLeft-55)
  const pane=$('#baseInspect')
  if(!selected){pane.innerHTML='<h2>未找到基线</h2><p>换一个材料或状态试试。</p>';return}
  bind('baseid',k=>{selected=methods.find(t=>t.id===k);mode='all';paint();if(innerWidth<800)pane.scrollIntoView({block:'nearest'})})
  const m=selected,b=refs[m.id],measured=b.kind==='measured',paper=b.kind==='paper'
  history.replaceState(null,'','#baselines/'+m.id+suffix)
  syncMethodNav(pane,'methods','#methods/'+m.id+suffix)
  const sys=measured?'FeO-Fe':paper?'ti1':b.target
  const parameters={algorithm:m.name,systems:b.system,observable:obs[b.observable][0],target:b.protocol,title:'[baseline] '+m.name}
  pane.innerHTML=`<div class="row"><h2>${esc(m.name)}</h2>${tag(names[b.kind],measured?'green':paper?'light':'')}</div>
  ${scoped?`<div class="methodNotice"><span>本页展示工具的固定基线，适用范围见下方条件。</span><a href="#methods/${m.id}${esc(suffix)}">返回方法筛选 ${arrow}</a></div>`:''}
  <div class="baseintro"><h3>${esc(b.protocol)}</h3><p>${esc(b.system)}　·　${esc(obs[b.observable][0])}</p></div>
  <div id="baseCompare"></div>
  <details><summary>基线条件与来源</summary><p>${esc(b.conditions)}</p><a href="${esc(paper?ti.url:m.url)}">${paper?'论文表 V':'工具文档'} ${out}</a></details>
  <div class="tools footactions"><a class="primary" id="baselineNext" href="${measured?'#front/M05/all/variant?ref='+b.model:paper?'#literature':issueUrl('task',parameters)}">${measured?'在前沿图对比':paper?'逐位点对比':'提出复算'} ${measured||paper?arrow:out}</a>
  <a href="#tasks/${sys}/${b.observable}/${m.id}" class="soft">对应任务 ${arrow}</a>
  <button class="plain" id="copyBase">${icon('Copy')} 复制给 Agent</button></div>`
  $('#copyBase').onclick=()=>copyToAgent([`为 ${m.name} 复核基线版本 ${b.version}。读取 ${tree}catalog/baselines.json 中的 ${m.id}。`,
   b.protocol,b.system,obs[b.observable][0],b.conditions,
   measured?agentText(studiesDB().plans['window-control']):paper?`核对 ${ti.url} 中各位点与同一程序对的数据，不换算为实验精度。`:
   '先确认授权、软件版本、输入、独立参考和环境。缺失条件请明确报告，不要用其他工具代跑或编造耗时。',
   '回传版本、输入摘要、实验误差与重复计时，保留失败记录。不得上传私有输入。'].join('\n'))
  const body=$('#baseCompare')
  if(measured){
   body.innerHTML=`<div class="row">${segments('basescope',[['all','全部材料'],['FeO','FeO'],['Pd','Pd']],mode)}
   ${options('baselineCandidate','对比计算方法',models.map(modelChoice),'M05')}</div><div id="baselineValues"></div>`
   function compare(){
    const ref=byId(b.model),v=byId($('#baselineCandidate').value)
    const a=stat(ref,mode),c=stat(v,mode)
    $('#baselineValues').innerHTML=[['error','谱形 MAE','',6],['seconds','运行时间',' s',3]].map(([k,title,u,n])=>
     `<div class="row baseMetric"><h3>${title}</h3><b>${relativeDelta(k==='error'?sortKey(c[k]):c[k],k==='error'?sortKey(a[k]):a[k])}</b></div>`+
     bar('基线',a[k],Math.max(a[k],c[k]),u,n,'#b57221')+bar('当前方法',c[k],Math.max(a[k],c[k]),u,n,'#215ade')).join('')+
     `<p>同一实验窗口和硬件，数值越低越好。该基线仍未通过恒定谱检验。</p>`
    $('#baselineNext').href=`#front/${v.id}/${mode}/variant?ref=${b.model}`
   }
   bind('basescope',s=>{mode=s;togglePress('basescope',s);compare()})
   $('#baselineCandidate').onchange=compare;compare()
  }else if(paper){
   body.innerHTML=`<h3>与其他程序的谱形相关性</h3><div class="row paperControls">${segments('basephysics',[['3','相互作用'],['2','独立粒子']],'3')}
   ${options('baseSite','吸收位点',[['all','13 个位点中位数'],...ti.samples.map((s,i)=>[String(i),s[1]])],'all')}</div><div id="baselineValues"></div>
   <p>Spearman 相关系数由论文表 V 反算。只能读出程序间一致性，实验误差和统一计时均待复算。</p>`
   let which=3
   function show(){
    const site=$('#baseSite').value
    $('#baselineValues').innerHTML=b.pairs.map(i=>{
     const other=ti.pairs[i].find(t=>t!==m.id)
     const rho=t=>1-10**t[which+2*i]
     const score=site==='all'?num(ti.samples.map(rho)):rho(ti.samples[+site])
     return bar('与 '+methods.find(x=>x.id===other).name,score,1,'',4,'#3471de')
    }).join('')
    $('#baselineNext').href='#literature/'+(site==='all'?'all':'ti'+site)+'/'+(which===3?'interaction':'independent')
   }
   bind('basephysics',k=>{which=+k;togglePress('basephysics',k);show()})
   $('#baseSite').onchange=show;show()
  }else{
   body.innerHTML=`<div class="pendingChart"><div><b>${esc(obs[b.observable][3])}</b><span>待复算</span></div><div><b>运行时间</b><span>待计时</span></div></div><p>${esc(b.conditions)} 需固定版本、输入与参考后再计分。</p>`
  }
 }
 bind('basefilter',k=>{filter=k;mode='all';togglePress('basefilter',k);paint()})
 $('#baseQuery').oninput=e=>{text=cleanName(e.target.value);mode='all';paint()}
 paint()
}
