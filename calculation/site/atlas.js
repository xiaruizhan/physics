'use strict'
const $=s=>document.querySelector(s), $$=s=>[...document.querySelectorAll(s)]
const main=$('#main'),modal=$('#modal'),repo='https://github.com/xiaruizhan/physics'
const tree=repo+'/tree/main/calculation/',docs=repo+'/blob/main/calculation/docs/'
const local=document.body.hasAttribute('data-local')
const {models,components,architectures,tasks,reference}=DB,systems=reference.systems
const anchor=()=>byId(S.baseline||DB.catalog.baselines.feff.model)
const anchorIDs=()=>Object.keys(DB.catalog.baselines.feff.references).map(v=>models.find(m=>m.variant===v))
const byId=id=>models.find(v=>v.id===id),cmp=(a,b)=>a-b,fmt=(n,d=3)=>Number(n).toFixed(d)
const mean=a=>a.reduce((s,x)=>s+x,0)/a.length
const esc=x=>String(x).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;').replaceAll("'",'&#39;')
const sortKey=x=>+fmt(x,6)
const stat=(v,s=S.scope)=>v.stats[s]
const accurate=(a,b)=>sortKey(stat(a).error)-sortKey(stat(b).error)||stat(a).seconds-stat(b).seconds
const fast=(a,b)=>stat(a).seconds-stat(b).seconds||accurate(a,b)
const S={tier:'research',active:'M05',scope:'all',material:'FeO',group:'variant',sort:'front',full:false,cut:true,limit:null,tolerance:null,weight:70,gate:false,allow:0,metric:'mae',pick:['M05','M07']}
const mName=v=>({stock:'原版 LU',blas:'加速 LU',schur:'Schur 分块'})[v.components.response]||v.variant
const field=v=>v.components.potential==='scf'?'自洽势 · FSR':v.components.hole==='none'?'无芯空穴':'终态芯空穴'
const tag=(s,kind='')=>'<span class="tag '+kind+'">'+esc(s)+'</span>'
const panel=(name,html)=>'<div class="panel"><h2>'+name+'</h2>'+html+'</div>'
const segments=(name,list,pick)=>'<div class="segments">'+list.map(([key,t])=>'<button data-'+name+'="'+esc(key)+'" aria-pressed="'+(key===pick)+'">'+esc(t)+'</button>').join('')+'</div>'
const options=(id,name,list,val)=>'<select aria-label="'+name+'" id="'+id+'">'+list.map(([k,t])=>'<option value="'+esc(k)+'" '+(val===k?'selected':'')+'>'+esc(t)+'</option>').join('')+'</select>'
const subtitle=(title,actions='',label='XAS　/　K 边近边谱')=>'<div class="title"><div><div class="kicker">'+label+'</div><h1>'+title+'</h1></div><div class="tools">'+actions+'</div></div>'
function bind(name,fn){$$('[data-'+name+']').forEach(el=>el.onclick=()=>fn(el.dataset[name],el))}
function pop(title,content){
 modal.innerHTML='<div class="row"><h2>'+title+'</h2><button id="close" aria-label="关闭">×</button></div>'+content
 $('#close').onclick=()=>modal.close()
 if(!modal.open)modal.showModal()
}
modal.onclick=e=>{if(e.target===modal&&(!e.target.getBoundingClientRect().toJSON||e.clientX<modal.getBoundingClientRect().left||e.clientX>modal.getBoundingClientRect().right))modal.close()}
function save(data,name){
 const a=document.createElement('a');a.download=name+'.json'
 a.href=URL.createObjectURL(new Blob([JSON.stringify(data,null,2)],{type:'application/json'}))
 a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2000)
}

function icon(name,size=19){
 return `<svg width="${size}" height="${size}" class="ic" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.85" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${ICONS[name]||ICONS.CircleDot}</svg>`
}
const targetName=v=>v.components.potential==='scf'?'自洽势':v.components.hole==='none'?'无芯空穴':'终态芯空穴'
const display=v=>mName(v)+' · '+targetName(v)
const titleOf=id=>display(byId(id))
const arrow=icon('ArrowRight',17),out=icon('ArrowUpRight',17)
const num=(xs)=>[...xs].sort(cmp)[Math.floor(xs.length/2)]
const pages={overview:'综合评测',materials:'材料库',software:'软件架构',runs:'计算任务',submit:'新建计算',reviews:'评审',baselines:'工具基线',research:'研究项目',researchers:'研究者榜',controls:'基准检验',samples:'样品对照',front:'性能前沿',literature:'文献对照',modules:'模块排行',reality:'实验验证',spectra:'光谱对比',tasks:'基准任务',methods:'方法库',architectures:'计算图',design:'架构设计',history:'版本历史',lab:'工作台',community:'社区',join:'提交贡献'}
function subnav(keys,selected){
 return '<div class="subnav">'+keys.map(([url,name])=>`<a href="#${url}" class="${url.split('/')[0]===selected?'selected':''}">${name}</a>`).join('')+'</div>'
}
const stageProcess={geometry:'rdinp',potential:'pot',hole:'xsph',response:'fms',spectrum:'ff2x'}
function methodsNav(key){
 const [_path,id,a,b]=location.hash.slice(1).split('/')
 if(['methods','baselines'].includes(key)){
  const method=DB.catalog.methods.find(t=>t.id===id)?.id
  return subnav([['methods'+(method?'/'+method:''),'方法目录'],['baselines'+(method?'/'+method:''),'标准基线'],['reviews/registry/implementation','社区实现']],key)
 }
 const proc=id,terms=b?.split('?')[0]
 const v=(key==='software'&&byId(a))||byId(S.active),m=key==='software'&&has(systems,terms)?terms:S.material
 const k=(key==='software'&&stageKeys.find(x=>stagesInfo[x][2].includes(proc)))||(key==='modules'&&has(stagesInfo,id)&&id)||(key==='architectures'&&has(stagesInfo,terms)&&terms)||'response'
 return subnav([['software/'+stageProcess[k]+'/'+v.id+'/'+m,'源码与调用'],['architectures/'+v.architecture+'/'+v.id+'/'+k+'?'+m,'物理模型'],['history/'+v.id,'版本与合并'],['modules/'+k+'/'+v.id+'/'+m,'组件性能'],['design/'+v.architecture,'架构编辑器'],['reviews/registry/architecture','社区架构']],key)
}
const rankNav=key=>subnav([['overview','综合评测'],['front/'+S.active+'/'+S.scope+'/'+S.group,'精度与速度'],['reality/'+S.active+'/'+anchor().id+'/'+S.material,'逐项检验'],['spectra/'+S.active+'/'+S.material,'谱形分析'],['controls/'+S.material+'/'+S.active,'负对照'],['overview/compare','投稿对照']],key)
function dlText(name,body,type='text/plain'){
 const link=document.createElement('a')
 link.href=URL.createObjectURL(new Blob([body],{type}));link.download=name;link.click();setTimeout(()=>URL.revokeObjectURL(link.href),1200)
}
function togglePress(name,key){$$('[data-'+name+']').forEach(e=>e.setAttribute('aria-pressed',e.dataset[name]===key))}
function msg(message){
 $('.snack')?.remove()
 const el=document.createElement('div');el.className='snack';el.role='status';el.textContent=message;document.body.append(el)
 setTimeout(()=>el.remove(),3200)
}
function copyLink(){
 if(location.hash.startsWith('#lab/project/'))return msg('此项目保存在当前浏览器。请在“复算与投稿”中导出项目。')
 if(!navigator.clipboard)return msg('可复制浏览器地址分享当前视图')
 navigator.clipboard.writeText(location.href).then(()=>msg('已复制当前视图的链接'),()=>msg('可复制浏览器地址分享当前视图'))
}
const scoreTypes={mae:'谱形 MAE',centroid_eV:'谱重心误差 (eV)',area_10_20:'10–20 eV 面积误差',area_20_30:'20–30 eV 面积误差',area_30_40:'30–40 eV 面积误差'}
function valueFor(v){
 if(S.metric==='mae')return stat(v).error
 const q=(S.scope==='all'?Object.keys(systems):[S.scope]).map(m=>v.experiment[m].errors[S.metric])
 return mean(q)*(S.metric.startsWith('area')?100:1)
}
const err=v=>sortKey(valueFor(v)),secs=v=>stat(v).seconds
const byErr=(v,w)=>err(v)-err(w)||secs(v)-secs(w)
const byTime=(v,w)=>secs(v)-secs(w)||err(v)-err(w)
const nonDominated=list=>list.filter(v=>!list.some(w=>secs(w)<=secs(v)&&err(w)<=err(v)&&byErr(w,v)<0)).sort(byTime)
function rated(v){
 const r=anchor(),w=S.weight/100
 return S.gate&&(secs(v)>secs(r)||err(v)>err(r)*(1+S.allow/100))?null:100*(err(r)/Math.max(err(v),1e-10))**w*(secs(r)/secs(v))**(1-w)
}
function poolRank(){
 const eligible=models.filter(v=>(S.limit===null||secs(v)<=S.limit)&&(S.tolerance===null||err(v)<=S.tolerance))
 const rankers={front:(a,b)=>Number(S.fronts.includes(b))-Number(S.fronts.includes(a))||byTime(a,b),time:byTime,error:byErr,
  score:(a,b)=>(rated(b)??-1)-(rated(a)??-1)||byErr(a,b)}
 const field=S.group==='arch'?Object.keys(architectures).map(id=>eligible.filter(v=>v.architecture===id).sort(S.sort==='front'?byErr:rankers[S.sort])[0]).filter(Boolean):eligible
 return field.sort(rankers[S.sort])
}
function frontURL(){
 const query=new URLSearchParams({metric:S.metric,sort:S.sort})
 if(S.baseline)query.set('ref',S.baseline)
 if(S.limit!==null)query.set('budget',S.limit)
 if(S.tolerance!==null)query.set('tol',S.tolerance)
 if(S.sort==='score'){query.set('w',S.weight);query.set('gate',S.gate?'1':'0');query.set('allow',S.allow)}
 if(!S.cut)query.set('axis','linear')
 if(S.full)query.set('all','1')
 return '#front/'+S.active+'/'+S.scope+'/'+(S.tier==='production'?'production':S.group)+'?'+query
}
function frontStart(id,a,b){
 const [grp,qs]=(b||'').split('?'),q=new URLSearchParams(qs)
 S.active=byId(id)?.id||S.active
 S.baseline=anchorIDs().some(m=>m.id===q.get('ref'))?q.get('ref'):DB.catalog.baselines.feff.model
 S.scope=['all','FeO','Pd'].includes(a)?a:'all'
 if(S.scope!=='all')S.material=S.scope
 S.tier=grp==='production'?'production':'research'
 S.group=grp==='arch'?'arch':'variant'
 S.limit=q.has('budget')&&Number.isFinite(+q.get('budget'))&&+q.get('budget')>=0?+q.get('budget'):null
 S.tolerance=q.has('tol')&&Number.isFinite(+q.get('tol'))&&+q.get('tol')>=0?+q.get('tol'):null
 S.sort=['time','score','error','front'].includes(q.get('sort'))?q.get('sort'):S.group==='arch'?'error':'front'
 S.metric=has(scoreTypes,q.get('metric'))?q.get('metric'):'mae'
 S.cut=q.get('axis')!=='linear';S.full=q.get('all')==='1';S.weight=q.has('w')&&+q.get('w')>=0&&+q.get('w')<=100?+q.get('w'):70
 S.allow=[0,1,5].includes(+q.get('allow'))?+q.get('allow'):0;S.gate=q.get('gate')==='1'
 renderFront()
}
function selectPoint(id){
 S.active=id;renderFront()
 if(innerWidth<840)$('#selection').scrollIntoView({block:'nearest',behavior:'smooth'})
}
function relativeDelta(candidate,base){
 if(candidate===base)return '持平'
 if(!base)return '基线为零'
 const pct=(candidate/base-1)*100
 return Math.abs(pct)<.005?'≈ 持平':(pct>0?'+':'−')+fmt(Math.abs(pct),2)+'%'
}
function frontPanel(){
 const v=byId(S.active),m=S.material
 const heading=S.group==='arch'?architectures[v.architecture].title:mName(v)
 const b=v===anchor()?(v.id==='M05'?'M07':'M05'):anchor().id
 const best=S.fronts.includes(v)
 return `<aside id="selection" class="focusbox"><div class="row"><span class="status"><i></i>${best?'本任务前沿':'对照方案'}</span><a class="openarrow" aria-label="查看计算图" href="#architectures/${v.architecture}/${v.id}/response?${m}">${icon('Workflow',21)}</a></div>
 <a class="selectname" href="#architectures/${v.architecture}/${v.id}/response?${m}">${heading}</a>
 <div class="byline">FEFF10　/　${S.group==='arch'?display(v):field(v)}</div>
 <div class="scorepair"><div><span>${scoreTypes[S.metric]}</span><strong>${fmt(valueFor(v),4)}</strong></div><div><span>运行时间</span><strong>${fmt(secs(v),2)} <small>s</small></strong></div></div>
 <div class="baseDelta" id="baseDelta"><a href="#baselines/feff" title="查看工具基线">相对基线 ${out}</a>
 <span>误差 <b>${relativeDelta(err(v),err(anchor()))}</b></span><span>耗时 <b>${relativeDelta(secs(v),secs(anchor()))}</b></span></div>
 ${timingBars(v)}<div class="spark"><div class="row"><b>${m} · ${systems[m].element} K</b><div class="key"><span>理论</span><span>实验</span></div></div><svg id="spark" role="img" aria-label="实验均值与理论预测"></svg></div>
 <div class="actions"><a href="#spectra/${v.id}/${m}/vs=${b}">${icon('Activity')} 对比光谱</a><a href="#submit/${v.id}/${m}">派生分支 ${arrow}</a></div></aside>`
}
function renderFront(){
 const production=S.tier==='production',v=byId(S.active)
 const toolbar=`<div class="heroactions"><a class="soft" href="#methods">${icon('Library')} 查找方法</a><a class="primary" href="#lab/${v.id}/${S.material}">${icon('Plus')} 新建实验</a></div>`
 const hero=subtitle('FEFF10 · K 边性能评测',toolbar,'X 射线吸收谱　/　K 边近边谱')
 const tiers=segments('tier',[['research','开发集'],['production','应用准入']],S.tier)
 S.fronts=nonDominated(models)
 if(production){
  main.innerHTML=hero+`<div class="row ranknav">${rankNav('front')}${tiers}</div><section class="panel empty">${icon('ShieldCheck',42)}<h2>暂无方案通过独立验证</h2><p>${models.length} 个开发方案仍需独立样品、关键物理量与多尺度性能复验。</p><a class="primary" href="#reality/${v.id}">查看验收条件 ${arrow}</a></section>`
  draw=null
 }else{
  main.innerHTML=hero+`<div class="row ranknav">${rankNav('front')}${tiers}</div>
  ${scienceGate()}<div class="shelf"><section class="canvaspanel">
  <div class="row cap"><h2>帕累托前沿</h2>${segments('scope',[['all','双样本'],['FeO','FeO'],['Pd','Pd']],S.scope)}</div>
  <div class="drawing"><svg id="pareto" role="group" aria-label="误差与时间的帕累托前沿，越靠左下越好"></svg><div id="hint" hidden></div></div>
  <div class="row baselineRow"><label for="frontBaseline"><i></i> FEFF10 基线</label>${options('frontBaseline','切换参考实现',anchorIDs().map(t=>[t.id,display(t)]),anchor().id)}</div>
  <div class="row legendbar"><span>${S.group==='arch'?'<i></i>单程势 <i class="gold"></i>自洽势':'<i></i>非支配方案 <i class="hollow"></i>其他方案'}</span>
  <button class="plain" id="scale">${icon('ChartSpline',17)} ${S.cut?'分段时间轴':'连续时间轴'}</button></div>
  </section>${frontPanel()}</div>
  <section class="panel scores"><div class="row"><h2>评测结果</h2><div class="tools">${segments('group',[['variant','按方法'],['arch','按架构']],S.group)}<a class="soft" href="#modules/response/${v.id}/${S.material}">${icon('Boxes')} 模块排行</a></div></div>
  <div id="board"></div></section>`
  bind('group',g=>{S.group=g;S.sort=g==='variant'?'front':'error';S.full=false;renderFront()})
  bind('scope',k=>{S.scope=k;S.limit=null;S.tolerance=null;if(k!=='all')S.material=k;renderFront()})
  $('#frontBaseline').onchange=e=>{S.baseline=e.target.value;renderFront();$('#frontBaseline').focus()}
  $('#scale').onclick=()=>{S.cut=!S.cut;renderFront()}
  draw=()=>{
   pareto(S.fronts,v)
   const m=S.material
   mini($('#spark'),[v.systems[m].mu,average(systems[m].scans.map(c=>c.mu))])
  }
  draw()
  board()
  $('#selection .actions').insertAdjacentHTML('afterend',`<a class="prooflink" href="#software/fms/${v.id}/${S.material}">查看代码与实现 ${arrow}</a>`)
  main.insertAdjacentHTML('beforeend',homeActivity())
 }
 bind('tier',t=>{S.tier=t;renderFront()})
 history.replaceState(null,'',frontURL())
}
function board(){
 const w=S.weight
 $('#board').innerHTML=`<div class="row toolbar"><div class="tools">${options('sort','排序方式',[['front','前沿优先'],['error','准确性'],['time','速度'],['score','加权评分']],S.sort)}
 ${options('metric','准确性指标',Object.entries(scoreTypes),S.metric)}</div>
 <form class="tools" id="budget"><label for="tol">误差上限</label><input id="tol" type="number" min="0" step="any" placeholder="不限" value="${S.tolerance??''}"><label for="limit">时间预算</label><input id="limit" type="number" min="0" step="any" placeholder="不限" value="${S.limit??''}">秒<button>应用</button>${S.limit===null&&S.tolerance===null?'':'<button type="button" id="clear" class="plain">重置</button>'}</form></div>
 ${S.sort==='score'?`<div class="weight"><label for="weight" id="weightLabel">准确性 ${w}%　速度 ${100-w}%</label><input id="weight" type="range" min="0" max="100" value="${w}"><label><input type="checkbox" id="gate" ${S.gate?'checked':''}> 限于基线耗时</label>${S.gate?options('allow','允许误差增幅',[[0,'误差不增'],[1,'误差上限 +1%'],[5,'误差上限 +5%']],S.allow):''}<a href="${docs}protocol.md">评分公式 ${out}</a></div>`:''}
 <div id="tabledata"></div><div class="row boardfoot"><div class="tools"><button class="plain" id="exportRank">${icon('Download')} 导出排名</button><button class="plain" id="share">${icon('Link2')} 复制链接</button></div><a href="${docs}protocol.md">评分规则 ${out}</a></div>`
 $('#sort').onchange=e=>{S.sort=e.target.value;board()}
 $('#metric').onchange=e=>{S.metric=e.target.value;S.tolerance=null;renderFront()}
 $('#budget').onsubmit=e=>{e.preventDefault();const val=$('#limit').value;S.limit=val===''?null:+val
  const bound=$('#tol').value
  S.tolerance=bound===''?null:+bound
  if(S.tolerance!==null&&S.limit===null)S.sort='time'
  board()}
 if($('#clear'))$('#clear').onclick=()=>{S.limit=null;S.tolerance=null;board()}
 if($('#weight')){
  $('#weight').oninput=e=>{S.weight=+e.target.value;$('#weightLabel').textContent='准确性 '+S.weight+'%　速度 '+(100-S.weight)+'%';ranking()}
  $('#gate').onchange=e=>{S.gate=e.target.checked;board()}
  if($('#allow'))$('#allow').onchange=e=>{S.allow=+e.target.value;ranking()}
 }
 $('#exportRank').onclick=()=>dlText('XAS-ranking.csv','\ufeff'+[['方法','架构','体系',scoreTypes[S.metric],'耗时 (s)','加权分数','精度权重','基线','误差相对基线','时间相对基线'],...poolRank().map(v=>[display(v),architectures[v.architecture].title,S.scope,err(v),secs(v),rated(v)??'未达标',S.weight/100,display(anchor()),relativeDelta(err(v),err(anchor())),relativeDelta(secs(v),secs(anchor()))])].map(r=>r.join(',')).join('\n'),'text/csv')
 $('#share').onclick=copyLink
 ranking()
}
function ranking(){
 const all=poolRank(),arch=S.group==='arch',score=S.sort==='score'
 const list=!S.full&&!arch&&S.sort==='front'?all.filter(v=>nonDominated(all).includes(v)):all
 const best=all.slice().sort(byErr)[0]
 const fastest=all.slice().sort(byTime)[0]
 const winner=S.limit===null&&S.tolerance===null?'':`<div class="notice">${best?(S.tolerance===null?'预算内误差最低　'+display(best)+'　'+fmt(err(best),6):'误差上限内最快　'+display(fastest)+'　'+fmt(secs(fastest),3)+' s'):'没有满足两个条件的完整计算'}<span> · 筛选下表，图中保留全部对照</span></div>`
 const label=S.metric.startsWith('area')?scoreTypes[S.metric]+' (百分点)':scoreTypes[S.metric]
 $('#tabledata').innerHTML=winner+`<div class="scoreline head"><span>${arch?'计算架构':'计算方法'}</span><span>${arch?'代表实现':'物理模型'}</span><button data-order="error">${label} ↓</button><button data-order="time">运行时间 ↓</button><span>${score?'综合分':'详情'}</span></div>`+
 list.map((v,i)=>`<div class="scoreline ${v.id===S.active?'chosen':''}"><button class="rowpick" data-pick="${v.id}"><i>${i+1}</i>${arch?architectures[v.architecture].title:mName(v)}</button>
 <span>${arch?display(v):field(v)}</span><strong>${fmt(err(v),6)}</strong><strong>${fmt(secs(v),3)} s</strong>
 ${score?'<b>'+(rated(v)===null?'未达标':fmt(rated(v),2))+'</b>':`<a href="#software/fms/${v.id}/${S.material}">查源码 ${out}</a>`}</div>`).join('')+
 (!arch&&S.sort==='front'&&all.length>nonDominated(all).length?`<button class="more" id="more">${S.full?'仅显示前沿':'展开全部 '+all.length+' 个方案'} ${icon('ChevronDown',16)}</button>`:'')+
 (arch?Object.values(architectures).filter(a=>!all.some(v=>v.architecture===a.id)).map(a=>`<a class="subline" href="#architectures/${a.id}">${esc(a.title)} · ${models.some(v=>v.architecture===a.id)?'超出预算':'待评测'}</a>`).join(''):'')
 bind('pick',k=>{selectPoint(k);if(innerWidth>=840)$('.shelf').scrollIntoView({block:'nearest'})})
 $$('.scoreline:not(.head)').forEach(el=>{el.onclick=e=>{if(!e.target.closest('button,a'))el.querySelector('.rowpick').click()}})
 bind('order',k=>{S.sort=k;board()})
 if($('#more'))$('#more').onclick=()=>{S.full=!S.full;ranking()}
 history.replaceState(null,'',frontURL())
}


let draw=null
function route(){
 draw=null;railToggle(false)
 if(modal.open)modal.close()
 const [path,id,a,b]=location.hash.slice(1).split('/')
 const tab=({chain:'architectures',evidence:'spectra'})[path]||path||'overview'
 const parent=({baselines:'methods',controls:'front',samples:'tasks',research:'research',researchers:'front',architectures:'methods',design:'methods',modules:'methods',history:'methods',join:'community',reality:'front',spectra:'front',literature:'front'})[tab]||tab
 const previous=main.dataset.tab
 main.dataset.tab=tab
 if(tab==='overview')overview(id,a,b)
 else if(tab==='materials')materialLibrary(id,a,b)
 else if(tab==='software')softwarePage(id,a,b)
 else if(tab==='submit')launchPage(id,a,b)
 else if(tab==='runs')runPage(id,a,b)
 else if(tab==='reviews')reviewHub(id,a,b)
 else if(tab==='research')studies(id,a)
 else if(tab==='researchers')peopleBoard(id,a)
 else if(tab==='controls'||tab==='samples')controlsView(id,a,tab)
 else if(tab==='reality')reality(id,a,b)
 else if(tab==='history')historyView(id,a)
 else if(tab==='spectra')spectra(id,a,b)
 else if(tab==='architectures')architecture(id,a,b)
 else if(tab==='design')designGraph(id)
 else if(tab==='modules')moduleBoard(id,a,b)
 else if(tab==='tasks')taskHub(id,a,b)
 else if(tab==='baselines')baselines(id)
 else if(tab==='methods')library(id,a)
 else if(tab==='lab')studio(id,a,b)
 else if(tab==='community')community(id)
 else if(tab==='literature')literature(id,a)
 else if(tab==='join')proposalPage(id,a,b)
 else frontStart(id,a,b)
 if(['reality','spectra','literature','controls'].includes(tab))$('.title').insertAdjacentHTML('afterend',tab==='spectra'?labTabs(tab):tab==='literature'?suiteTabs(tab):rankNav(tab))
 if(['architectures','history','modules','methods','baselines','design','software'].includes(tab))$('.title').insertAdjacentHTML('afterend',methodsNav(tab))
 contextRoute(tab,id,parent)
 document.title=($('h1')?.textContent||pages[tab])+' · Open First Principles'
 const current=$('.subnav .selected')
 if(current&&current.parentElement.scrollWidth>current.parentElement.clientWidth)current.parentElement.scrollLeft=Math.max(0,current.offsetLeft-current.parentElement.clientWidth/2)
 if(tab!==previous||tab==='research'||(tab==='runs'&&id))window.scrollTo(0,0)
}
shell()
$('#quick').innerHTML=`<button class="searchbtn" aria-label="全站搜索" id="search">${icon('Search',18)}<span>搜索</span> <kbd>⌘ K</kbd></button><button class="plain" aria-label="分享当前视图" id="shareView">${icon('Link2')}</button><button class="primary" id="create" aria-label="新建或提交">${icon('Plus',18)} 新建</button>`
$('#shareView').onclick=copyLink
$('#create').onclick=beginWork
$('#links').innerHTML=`<a href="${docs}design.md">研究设计</a><a href="${docs}protocol.md">评分规则</a><a href="${docs}data.md">数据来源</a><a href="${tree}">GitHub ${out}</a>`+(local?'<a href="workbench.html#spectra">跨站实验</a><a href="workbench.html#issues">复核</a>':'')
$('.skip').onclick=e=>{e.preventDefault();main.focus()}
$('#search').onclick=()=>searchAll()
addEventListener('keydown',e=>{if((e.metaKey||e.ctrlKey)&&e.key.toLowerCase()==='k'){e.preventDefault();searchAll()}})
addEventListener('resize',()=>draw?.())
addEventListener('hashchange',route)
route()
