'use strict'
const navigation=[
 ['评测',[['overview','评测总览','ChartNoAxesCombined'],['tasks','基准任务','ClipboardCheck'],['materials','材料库','Database'],['methods','方法库','Layers']]],
 ['工作区',[['software','计算架构','Workflow'],['lab','光谱工作台','Activity'],['runs','计算任务','Terminal'],['research','研究项目','FlaskConical']]],
 ['社区',[['researchers','研究者','UserRound'],['community','研究社区','MessagesSquare'],['reviews','投稿与评审','GitPullRequest']]]
]
const nfmt=n=>Number(n).toLocaleString('en-US')
const recordOf=id=>Object.values(studiesDB().records).find(t=>t.plan===id)
const materialsMap=()=>recordOf('atlas-map').output
const materialKey=t=>materialsMap().materials.indexOf(t)
const mapLink=t=>'#materials/map/'+materialKey(t)
const groupTitle=t=>{
 const groups=materialsMap().materials.filter(x=>x.element===t.element&&x.edge===t.edge&&t.name===x.name)
 return groups.length>1?t.name+' · 配对组 '+(groups.indexOf(t)+1):t.name
}
const barPct=v=>fmt(v*100,1)+'%'
const lane=(value,max,color='var(--blue)')=>`<div class="lane"><i style="width:${100*Math.min(1,Math.max(0,value/(max||1)))}%;background:${color}"></i></div>`
const personIcon=(name='xiaruizhan')=>name!=='xiaruizhan'?`<span class="portrait monogram" aria-hidden="true">${esc(name.slice(0,1).toUpperCase())}</span>`:`<span class="portrait" aria-hidden="true"><svg viewBox="0 0 60 60"><path fill="#c9fbef" d="M8 60Q11 36 22 38H38Q51 38 54 60Z"/><path fill="#112446" d="M19 41L30 60 40 40 30 46Z"/><path fill="#ffc795" d="M19 16H41V28Q40 38 30 40 19 38 19 27"/><path fill="#181c49" d="M17 26Q8 7 26 9 43 1 44 16L41 26 37 17Q31 22 22 20L18 28Z"/><g fill="none" stroke="#26324c" stroke-width="1.6"><circle cx="25" cy="26" r="4"/><circle cx="36" cy="26" r="4"/><path d="M29 26H32M28 33Q31 35 33 32"/></g><path d="M6 16H14M10 12V20M46 35H54M50 31V39" stroke="#fff" stroke-width="1.65"/></svg></span>`
function shell(){
 $('nav').innerHTML=navigation.map(([group,items])=>`<div class="navgroup"><b>${group}</b>${items.map(([k,label,i])=>`<a href="#${k}">${icon(i,18)}${label}</a>`).join('')}</div>`).join('')
 $('#railend').innerHTML=`<a href="${tree}" rel="noopener">${icon('Code2')} GitHub ${out}</a><a id="workspaceMode" href="#runs">${icon(runner?'Monitor':'Compass')}${runner?'本地工作区':'公开工作区'}<i></i></a>`
 $('#veil').onclick=()=>railToggle(false)
 document.addEventListener('keydown',e=>{if(e.key==='Escape')railToggle(false)})
}
function railToggle(show){
 document.body.classList.toggle('railopen',show)
 $('#veil').hidden=!show
 $('#menu')?.setAttribute('aria-expanded',String(show))
}
function contextRoute(tab,id,parent){
 const section=({front:'overview',spectra:'lab',reality:'overview',controls:'overview',literature:'overview',samples:'materials',architectures:'software',design:'software',modules:'software',history:'software',join:'reviews',submit:'runs',baselines:'methods'})[tab]||tab
 const group=navigation.find(([,links])=>links.some(([key])=>key===section))
 $$('nav a').forEach(a=>a.setAttribute('aria-current',a.hash==='#'+section?'page':'false'))
 $('#crumb').innerHTML=`<button class="plain" id="menu" aria-label="主导航" aria-expanded="false" aria-controls="rail">${icon('Menu')}</button><a href="#overview">${icon('Atom',18)} XAS</a>${icon('ChevronRight',15)}<span>${esc(group?.[1].find(x=>x[0]===section)?.[1]||'评测')}</span>`
 $('#menu').onclick=()=>railToggle(true)
 if(tab==='join')$('.title').insertAdjacentHTML('afterend',`<div class="callout">${icon('GitBranch')}<span>保存提案草稿后，前往 GitHub 发起评审。</span><a href="#reviews/prepare">代码与结果投稿 ${arrow}</a></div>`)
 if(tab==='community'&&!id)$('#feed')?.insertAdjacentHTML('afterbegin',`<a href="#researchers/xiaruizhan" class="byAuthor">${personIcon()}<span>项目研究者<b>xiaruizhan</b></span>${arrow}</a>`)
}
function labTabs(tab){
 return subnav([['lab','谱图分析'],['spectra/'+S.active+'/'+S.material,'版本对照'],['samples/'+S.material+'/'+S.active,'样品验证'],['materials','从材料库选择']],tab)
}
function beginWork(){
 const choices=[['submit/'+S.active+'/'+S.material,'GitBranch','设计分支对照','在固定样本上更换实现或组合两个改动'],['lab/'+S.active+'/'+S.material,'Activity','分析实验谱','叠加实验和理论谱，查看残差或导数'],['reviews/design','Workflow','设计计算架构','选择节点、连接输入输出、定义新实现'],['reviews/prepare','GitPullRequest','提交贡献','上传实现、评测结果与复验记录'],['join','ClipboardCheck','提议研究','提出假设、架构或评测任务'],['community/write','SquarePen','撰写研究记录','引用实际结果并保存研究笔记']]
 pop('新建',choices.map(([route,ic,t,desc])=>`<a href="#${route}" class="beginItem">${icon(ic,22)}<div><b>${t}</b><p>${desc}</p></div>${arrow}</a>`).join(''))
 $$('.beginItem').forEach(el=>el.onclick=()=>modal.close())
}
const suiteTabs=key=>subnav([['overview','谱形误差'],['overview/identify','材料识别'],['front','精度与速度'],['overview/compare','投稿对照'],['literature','程序间对照'],['researchers','研究者']],key).replace('class="selected"','class="selected"')
const suiteTitle=actions=>subtitle('XAS 评测',actions)
function markSuite(ident){
 const items=$$('.subnav a')
 items.forEach(t=>t.classList.toggle('selected',t.hash==='#'+ident))
}
function overview(page,edge,chosen){
 if(page==='identify')return retrievalHub(edge)
 if(page==='compare')return contributionBoard(edge,chosen)
 const o=materialsMap()
 const all=o.materials
 const edgeKey=['K','L2','L3'].includes(edge)?edge:'all'
 const filtered=all.filter(t=>edgeKey==='all'||t.edge===edgeKey)
 const query=new URLSearchParams(chosen)
 let sort=['mae','delta','name','count'].includes(query.get('order'))?query.get('order'):'count'
 let selection=all[Number(query.get('group')??-1)]
 let search=query.get('q')||'',flat=query.get('set')||'all'
 main.innerHTML=suiteTitle(`<a class="soft" href="#baselines">${icon('Layers')} 标准基线</a><a href="#tasks" class="primary">选择任务 ${arrow}</a>`)+suiteTabs('overview')+
 `<div class="panel ocean"><div class="oceanhead"><div><h2>理论谱与实验谱的偏差</h2><span>Atlas 训练组 · 相对首峰能量</span></div>
 ${segments('absedge',[['all','全部边'],['K','K'],['L2','L₂'],['L3','L₃']],edgeKey)}</div>
 <div class="vislayout"><div class="oceanviz"><div class="row" id="sizelegend"></div><canvas id="mapdraw" role="slider" tabindex="0" aria-label="各材料的能区残差，左右键切换材料" aria-valuemin="1"></canvas>
 <div class="oceanaxis"><span>理论偏低</span><i></i><span>偏高</span><span>每列一组 · ±0.48 截色</span></div></div>
 <aside id="nowmat"></aside></div></div>
 <div class="anbar" id="compareFlat"></div>
 <section class="panel listbox"><div class="row"><h2>材料分项</h2><div class="tools"><button class="plain" id="mapCSV">${icon('Download')} 导出</button><a href="#materials">全部材料 ${arrow}</a></div></div>
 <div class="row facetline"><div class="finder">${icon('Search')}<input type="search" id="groupQuery" aria-label="搜索配对组" value="${esc(search)}" placeholder="化学式或吸收元素"></div>
 ${options('filterFlat','对照结果',[['all','全部结果'],['win','优于恒定谱'],['loss','未胜过恒定谱'],['repeat','有跨来源对照']],flat)}
 ${options('sortMap','材料排序',[['count','实验条数最多'],['mae','误差最大'],['delta','改进最大'],['name','按化学式']],sort)}</div><div id="mapgrid"></div><div class="row pager" id="mapPages"></div></section>
 <div class="row morelinks"><a href="#research/atlas-map">复算方法与统计区间 ${out}</a><a href="#research/facility-repeat">实验重复性 ${arrow}</a><a href="#research/atlas-residuals">数据覆盖与留出 ${arrow}</a></div>`
 markSuite('overview')
 bind('absedge',k=>location.hash='#overview/error/'+k+'/'+new URLSearchParams({order:sort,q:search,set:flat}))
 let list=[],start=0,h=0,w=0,ctx
 const c=$('#mapdraw')
 const send=()=>history.replaceState(null,'','#overview/error/'+edgeKey+'/'+new URLSearchParams({order:sort,group:selection?materialKey(selection):'',q:search,set:flat}))
 function displayItem(v,lock){
  if(!v)return
  if(lock){selection=v;start=12*Math.floor(list.indexOf(v)/12);send();table()}
  const peak=Math.max(...v.bands.map(Math.abs)),b=v.bands.findIndex(x=>Math.abs(x)===peak)
  $('#nowmat').innerHTML=`<div class="row"><strong>${esc(groupTitle(v))}</strong><span>${v.element} ${v.edge} 边</span></div>
   <div class="focusnums"><div>配对 MAE<b>${fmt(v.mae,4)}</b></div><div>恒定谱 MAE<b>${fmt(v.flat,4)}</b></div></div>
   <div class="peaklabel">偏差最大　${o.bands[b]} 至 ${o.bands[b+1]} eV</div>
   <a href="${mapLink(v)}">查看材料与对照 ${arrow}</a>`
  c.setAttribute('aria-valuenow',list.indexOf(v)+1)
  c.setAttribute('aria-valuetext',v.name+' '+v.edge+' 边，MAE '+fmt(v.mae,4))
  paint(v)
 }
 function paint(v=selection){
  if(!c.isConnected||!list.length)return
  const ratio=Math.min(devicePixelRatio||1,2)
  w=c.clientWidth;h=c.clientHeight
  c.width=w*ratio;c.height=h*ratio
  ctx=c.getContext('2d');ctx.scale(ratio,ratio)
  const left=66,step=(w-left-4)/list.length,bh=(h-12)/6
  ctx.font='12px -apple-system,system-ui';ctx.textAlign='right'
  for(let k=0;k<6;k++){
   ctx.fillStyle='#bec8e1';ctx.fillText(o.bands[k]+'–'+o.bands[k+1],left-11,9+bh*(k+.5))
  }
  list.forEach((r,i)=>{
   const x=left+i*step
   r.bands.forEach((a,j)=>{
    const pct=Math.min(1,Math.sqrt(Math.abs(a)/.48))
    const rgb=a<0?[85,216,250]:[255,154,108]
    ctx.fillStyle='rgb('+[41,52,88].map((t,k)=>Math.round(t+(rgb[k]-t)*pct)).join(',')+')'
    ctx.fillRect(x,5+j*bh,step>5?step-1:step+.15,bh-3)
   })
  })
  const x=left+step*list.indexOf(v)
  ctx.strokeStyle='#fff';ctx.lineWidth=1.5
  ctx.strokeRect(x-2,2,step+4,h-5)
 }
 function fromPoint(e){return list[Math.max(0,Math.min(list.length-1,Math.floor((e.clientX-c.getBoundingClientRect().left-66)/(w-70)*list.length)))]}
 c.onpointermove=e=>{if(e.pointerType==='mouse')displayItem(fromPoint(e),false)}
 c.onclick=e=>displayItem(fromPoint(e),true)
 c.onpointerleave=()=>displayItem(selection,false)
 c.onkeydown=e=>{if(['ArrowLeft','ArrowRight','Home','End'].includes(e.key)){e.preventDefault();const i=e.key==='Home'?0:e.key==='End'?list.length-1:list.indexOf(selection)+(e.key==='ArrowRight'?1:-1);displayItem(list[i],true)}}
 draw=()=>paint()
 function table(){
  const part=list.slice(start,start+12)
  $('#mapgrid').innerHTML=`<div class="scroll"><table class="clean"><thead><tr><th>体系</th><th>吸收边</th><th>实验谱</th><th>分段残差</th><th>谱形 MAE ↓</th><th>恒定谱 MAE</th><th>对照</th></tr></thead><tbody>${part.map(t=>`<tr class="${t===selection?'chosen':''}"><td><a href="${mapLink(t)}">${esc(groupTitle(t))}</a></td><td>${t.element} ${t.edge}</td><td>${t.count}</td><td>${stripe(t)}</td><td>${fmt(t.mae,5)}</td><td>${fmt(t.flat,5)}</td><td><a href="${mapLink(t)}">分析 ${out}</a></td></tr>`).join('')}</tbody></table></div>`
  $('#mapgrid tbody').querySelectorAll('tr').forEach((row,i)=>{row.onmouseenter=()=>displayItem(part[i],false);row.onmouseleave=()=>displayItem(selection,false);row.onclick=e=>{if(!e.target.closest('a'))displayItem(part[i],true)}})
  pager($('#mapPages'),start,list.length,12,n=>{start=n;table();$('.listbox').scrollIntoView({block:'start'})})
 }
 function refresh(){
  const q=cleanName(search)
  const sorter={count:(a,b)=>b.count-a.count,mae:(a,b)=>b.mae-a.mae,delta:(a,b)=>b.flat-b.mae-a.flat+a.mae,name:(a,b)=>a.name.localeCompare(b.name)}
  list=filtered.filter(t=>cleanName(t.name+' '+t.element).includes(q)&&(flat==='win'?t.mae<t.flat:flat==='loss'?t.mae>=t.flat:flat==='repeat'?t.cross[0]:true)).sort(sorter[sort])
  if(!list.includes(selection))selection=list[0]
  start=selection?12*Math.floor(list.indexOf(selection)/12):0
  const total=list.reduce((s,t)=>s+t.count,0)
  $('#sizelegend').innerHTML=`<b>${list.length} 组材料　·　${total} 条配对</b><span>能区 (eV)</span>`
  c.setAttribute('aria-valuemax',Math.max(1,list.length));send()
  if(!list.length){$('#nowmat').innerHTML='没有匹配项，请更换条件';$('#compareFlat').innerHTML='';c.width=c.width;table();return}
  const score=mean(list.map(t=>t.mae)),base=mean(list.map(t=>t.flat)),wins=list.filter(t=>t.mae<t.flat).length
  $('#compareFlat').innerHTML=`<div><b>${fmt(score,4)}</b>配对 MAE</div><div><b>${fmt(base,4)}</b>恒定谱 MAE</div><div><b>${wins} / ${list.length}</b>改善组数</div>
   <p>按材料、元素和边组合等权。谱图已分别平移，不能检验绝对边位。</p>${previewFront()}`
  displayItem(selection,false);table()
 }
 $('#groupQuery').oninput=e=>{search=e.target.value;refresh()}
 $('#filterFlat').onchange=e=>{flat=e.target.value;refresh()}
 $('#sortMap').onchange=e=>{sort=e.target.value;selection=null;refresh()}
 $('#mapCSV').onclick=()=>dlText('XAS-Atlas.csv','\ufeff'+[['名义化学式','配对组','元素','边','训练配对数','配对MAE','恒定谱MAE','-3:0','0:3','3:6','6:12','12:20','20:30'],...list.map(t=>[t.name,groupTitle(t),t.element,t.edge,t.count,t.mae,t.flat,...t.bands])].map(x=>x.join(',')).join('\n'),'text/csv')
 refresh()
}
function stripe(t){return `<span class="colorstrip">${t.bands.map(b=>`<i title="${fmt(b,4)}" style="background:color-mix(in srgb,${b<0?'#0b7bb2':'#de6632'} ${Math.min(100,Math.sqrt(Math.abs(b)/.5)*100)}%,#f2f3f8)"></i>`).join('')}</span>`}
function pager(el,start,total,step,fn){
 el.innerHTML=`<span>${total?start+1:0}–${nfmt(Math.min(start+step,total))} / ${nfmt(total)}</span><div class="tools"><button data-pg="0" ${start===0?'disabled':''}>首页</button><button aria-label="上一页" data-pg="${start-step}" ${start===0?'disabled':''}>${icon('ChevronLeft')}</button><button aria-label="下一页" data-pg="${start+step}" ${start+step>=total?'disabled':''}>${icon('ChevronRight')}</button><button data-pg="${Math.max(0,step*Math.floor((total-1)/step))}" ${start+step>=total?'disabled':''}>末页</button></div>`
 el.querySelectorAll('button').forEach(b=>b.onclick=()=>fn(+b.dataset.pg))
}

function retrievalHub(source){
 const r=recordOf('cross-source'),o=r.output,t=materialsMap()
 const idx=Math.max(0,o.tables[0].rows.findIndex(row=>row[0]===decodeSafe(source)))
 const row=o.tables[0].rows[idx],d=o.tables[1].rows[0]
 main.innerHTML=suiteTitle(`<a class="soft" href="#research/cross-source">查看研究 ${arrow}</a>`)+suiteTabs('overview/identify')+
 `<section class="panel ocean"><div class="oceanhead"><div><h2>跨来源识别材料</h2><span>固定候选集 · 排除同来源和完全相同的谱</span></div>${options('retrievalSource','实验来源',o.tables[0].rows.map(x=>[x[0],x[0]+' 来源']),row[0])}</div>
 <div class="vislayout"><div class="ratebars">${row.slice(4).map((v,i)=>`<div><span>${['均匀随机','理论谱检索','实验谱检索'][i]}</span>${lane(v,1,['#8d9bbf','#afa7ff','#56dbcc'][i])}<b>${barPct(v)}</b></div>`).join('')}</div>
 <aside class="rateNotes"><strong>${row[1]} 条查询</strong><p>${row[2]} 种材料。候选数中位数为 ${row[3]}，真实标签已在候选中。</p></aside></div></section>
 <div class="duo related"><section class="panel"><h2>同元素、同吸收边</h2><p>${esc(t.finding.split('。')[0])}。此处不要求跨来源。</p>
 ${t.tables.map(evidenceTable).join('')}<a class="cmd" href="#research/atlas-map">检索规则与复算 ${arrow}</a></section>
 <section class="panel"><h2>跨来源 · 材料等权</h2><p>实验谱对理论谱的首选命中率优势为 ${fmt(d[3]*100,1)} 个百分点，材料重采样 95% 区间为 ${fmt(100*d[4],1)} 至 ${fmt(100*d[5],1)}。</p><p>这是训练分组内的候选识别。不能据此判断未知结构的反演精度。</p><a class="cmd" href="#research/facility-repeat">实验重复性 ${arrow}</a></section></div>`
 markSuite('overview/identify')
 $('#retrievalSource').onchange=e=>location.hash='#overview/identify/'+encodeURIComponent(e.target.value)
}
const decodeSafe=s=>{try{return decodeURIComponent(s||'')}catch{return ''}}
function scienceGate(){
 const set=S.scope==='all'?Object.values(systems):[systems[S.scope]]
 const refs=set.map(m=>mean(m.scans.map(t=>mean(t.mu.map(n=>Math.abs(n-1))))))
 const x=mean(refs),best=Math.min(...models.map(t=>stat(t).error))
 return `<div class="callout warn">${icon('TriangleAlert',18)}<span>固定能轴 · ${set.length} 个体系，${set.reduce((s,m)=>s+m.scans.length,0)} 条扫描。最低谱形 MAE ${fmt(best,4)}，恒定谱 ${fmt(x,4)}。${best>=x?'所有方案均未胜过恒定谱。':''}</span><a href="#controls/${S.material}/${S.active}">核对残差 ${arrow}</a></div>`
}
function timingBars(v){
 const times=stat(v).times
 return `<details class="timing"><summary>三轮耗时　${fmt(Math.min(...times),2)} – ${fmt(Math.max(...times),2)} s</summary>${times.map((n,i)=>`<div class="trialline">第 ${i+1} 轮 ${lane(n,Math.max(...times))} ${fmt(n,3)} s</div>`).join('')}<p>三轮取中位数。此范围仅描述运行波动。</p></details>`
}

// A preview is always computed on the same controlled subtask, never the Atlas subset.
function previewFront(){
 const pts=models.map(v=>({v,x:stat(v,'all').seconds,y:sortKey(stat(v,'all').error)}))
 const range=k=>[Math.min(...pts.map(t=>t[k])),Math.max(...pts.map(t=>t[k]))]
 const [x0,x1]=range('x'),[y0,y1]=range('y')
 const px=t=>5+106*(t.x-x0)/(x1-x0||1),py=t=>4+32*(t.y-y0)/(y1-y0||1)
 const tops=pts.filter(t=>stat(t.v,'all').front).sort((a,b)=>a.x-b.x)
 return `<a class="fastview" href="#front" aria-label="打开 FEFF10 双样本精度与速度前沿"><svg viewBox="0 0 116 40" width="116" height="40" aria-hidden="true">
 <path d="M5 4V36H111" fill="none" stroke="#ccd7e6"/><path d="${tops.map((p,i)=>(i?'H':'M')+px(p)+(i?'V':' ')+py(p)).join(' ')}" fill="none" stroke="currentColor" stroke-width="1.6"/>
 ${[...pts].sort((a,b)=>Number(tops.includes(a))-Number(tops.includes(b))).map(p=>`<circle cx="${px(p)}" cy="${py(p)}" r="3.2" fill="${tops.includes(p)?'currentColor':'#a3adc8'}" stroke="white"><title>${esc(display(p.v))} · ${fmt(p.x,2)} s · MAE ${fmt(p.y,5)}</title></circle>`).join('')}</svg><span>帕累托前沿 ${arrow}<small>FEFF10 · 两个体系</small></span></a>`
}
function contributionBoard(id,query){
 const c=DB.contributions,taskList=c.items.filter(t=>t.kind==='task')
 const task=taskList.find(t=>t.id===id)||taskList.find(t=>t.id==='xas-window')||taskList[0]
 if(!task)return reviewHub()
 const p=new URLSearchParams(query),names=task.tags.systems
 const scope=names.includes(p.get('sample'))?p.get('sample'):''
 const rows=c.results.filter(t=>t.task===task.id),withTime=rows.filter(t=>t.timingStatus==='archived'&&t.status==='replayed')
 const cohorts=[...new Set(withTime.map(t=>t.environment))]
 const hardware=cohorts.includes(p.get('machine'))?p.get('machine'):cohorts[0]
 const entries=withTime.filter(t=>t.environment===hardware)
 const val=t=>scope?t.bySystem[scope]:t.metrics
 const units=[['seconds','耗时 / s'],['memoryMiB','内存 / MiB']]
 const key=p.get('metric')==='memoryMiB'?'memoryMiB':'seconds'
 const baseline=entries.find(t=>t.id===p.get('base'))||entries[0]
 const top=entries.filter(t=>!entries.some(u=>{
  const x=val(t),y=val(u)
  return sortKey(y.mae)<=sortKey(x.mae)&&y[key]<=x[key]&&(sortKey(y.mae)<sortKey(x.mae)||y[key]<x[key])
 }))
 const controls=entries.length?`<div class="tools">${options('compBase','对照实现',entries.map(t=>[t.id,'基线 · '+t.title]),baseline.id)}${options('compResource','计算资源',units,key)}</div>`:''
 const rowsHtml=entries.map(t=>`<tr><td><a href="${entryLink(t)}">${esc(t.title)}</a></td><td>${fmt(val(t).mae,6)}</td><td>${fmt(val(t)[key])}</td><td>${t===baseline?'基线':fmt(100*(val(t)[key]/val(baseline)[key]-1),2)+' %'}</td><td>${top.includes(t)?tag('前沿','light'):tag('已测')}</td></tr>`).join('')
 const others=rows.filter(t=>!withTime.includes(t))
 main.innerHTML=suiteTitle(`<a class="soft" href="${entryLink(task)}">验收协议 ${out}</a><a class="primary" href="#reviews/measure/${task.id}">提交结果 ${arrow}</a>`)+suiteTabs('overview/compare')+
 `<section class="panel entrybox">
 <div class="row"><h2>同题评测</h2><div class="tools">${options('compTask','评测任务',taskList.map(t=>[t.id,t.title]),task.id)}${options('compSystem','材料范围',[['','全部体系'],...names.map(t=>[t,t])],scope)}
 ${cohorts.length>1?options('compEnv','运行环境',cohorts.map((h,i)=>[h,'同机批次 '+(i+1)]),hardware):''}</div></div>
 <p>${esc(task.summary)}</p>
 <div class="row related"><h3>误差与${key==='seconds'?'耗时':'峰值内存'}</h3>${controls}</div>
 ${entries.length?`<div class="scroll"><table class="clean"><thead><tr><th>实现与证据</th><th>MAE ↓</th><th>${units.find(([k])=>k===key)[1]} ↓</th><th>较基线成本</th><th>相对位置</th></tr></thead><tbody>${rowsHtml}</tbody></table></div>
 <div class="costCompare">${entries.map(t=>`<a href="${entryLink(t)}"><span>${esc(t.title)}</span>${lane(val(t)[key],Math.max(...entries.map(x=>val(x)[key])),top.includes(t)?'var(--brand,#5754ee)':'#a3adc8')}<b>${fmt(val(t)[key])}</b></a>`).join('')}</div>
 <p>仅比较此任务、同批硬件的归档记录。MAE 四舍五入到六位后判定支配。前沿不代表差异显著或已获独立认可。</p>`:'<p>尚无同批可比的计时记录，暂不绘制前沿。</p>'}
 </section>${others.length?`<section class="panel related"><h2>其他结果 · 不参与性能排名</h2>${others.map(t=>`<a class="cmd" href="${entryLink(t)}">${esc(t.title)} <span>${t.status==='replayed'?'MAE '+fmt(val(t).mae,6)+' · 自报计时':'待核实'} ${arrow}</span></a>`).join('')}</section>`:''}
 <section class="panel related"><h2>可提交的实现</h2>${c.matches.filter(x=>x.task===task.id).map(x=>rowItem(entryById(x.implementation))).join('')||'<a href="#reviews/prepare">登记兼容的计算实现 →</a>'}</section>`
 markSuite('overview/compare')
 const change=()=>location.hash='#overview/compare/'+$('#compTask').value+'/'+new URLSearchParams({sample:$('#compSystem').value,metric:$('#compResource')?.value||key,base:$('#compBase')?.value||'',machine:$('#compEnv')?.value||''})
 $('#compTask').onchange=e=>location.hash='#overview/compare/'+e.target.value
 for(const id of ['compSystem','compResource','compBase','compEnv'])if($('#'+id))$('#'+id).onchange=change
}
