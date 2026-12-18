'use strict'
const $=s=>document.querySelector(s), $$=s=>[...document.querySelectorAll(s)]
const main=$('#main'),modal=$('#modal'),repo='https://github.com/xiaruizhan/physics'
const tree=repo+'/tree/main/calculation/',docs=repo+'/blob/main/calculation/docs/'
const local=document.body.hasAttribute('data-local')
const {models,components,architectures,tasks,reference}=DB,systems=reference.systems
const byId=id=>models.find(v=>v.id===id),cmp=(a,b)=>a-b,fmt=(n,d=3)=>Number(n).toFixed(d)
const mean=a=>a.reduce((s,x)=>s+x,0)/a.length
const esc=x=>String(x).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;').replaceAll("'",'&#39;')
const sortKey=x=>+fmt(x,6)
const stat=(v,s=S.scope)=>v.stats[s]
const accurate=(a,b)=>sortKey(stat(a).error)-sortKey(stat(b).error)||stat(a).seconds-stat(b).seconds
const fast=(a,b)=>stat(a).seconds-stat(b).seconds||accurate(a,b)
const S={tier:'research',active:'M05',scope:'all',material:'FeO',group:'variant',sort:'front',full:false,cut:true,limit:null,weight:70,gate:true,allow:0}
const mName=v=>components[v.components.response]?.name||v.variant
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
function switchScope(s){
 S.scope=s;S.limit=null
 if(s!=='all')S.material=s
 renderFront()
}
function selectPoint(id){
 S.active=id
 renderFront()
 if(innerWidth<920)$('#selection').scrollIntoView({block:'nearest'})
}
function renderFront(){
 const v=byId(S.active),s=S.scope,p=stat(v),m=S.material
 const ranked=models.filter(r=>stat(r).front).sort(fast)
 const archMode=S.group==='arch'
 const tiers=segments('tier',[['research','研究前沿'],['production','应用准入']],S.tier)
 if(S.tier==='production'){
   main.innerHTML=subtitle('应用准入',tiers,'XAS　/　K 边近边谱')+
   '<section class="panel empty"><span class="code">'+models.filter(t=>t.admission.production).length+' / '+models.length+'</span><h2>尚无可部署方案</h2><p>本批数据可用于改进开发方案。应用准入还需独立样品、关键物理量达标、同机跨规模不减速和资源复核。</p><a class="primary" href="#reality/'+v.id+'">查看实验缺口 ↗</a></section>'
   bind('tier',t=>{S.tier=t;renderFront()})
   history.replaceState(null,'','#front/'+v.id+'/'+s+'/production')
   draw=null
   return
 }
 const budget=S.limit===null?Infinity:S.limit
 const winner=models.filter(r=>stat(r).seconds<=budget).sort(accurate)[0]
 main.innerHTML=subtitle('帕累托前沿',tiers,'XAS　/　K 边近边谱　'+tag('开发集','light'))+
 '<div class="feature"><section class="panel graph"><div class="row"><h2>实验误差与耗时</h2>'+segments('scope',[['all','综合'],['FeO','FeO'],['Pd','Pd']],s)+'</div>'+
 '<div class="drawing"><svg id="pareto" aria-label="误差与时间的帕累托前沿，左下角更优" role="group"></svg><div id="hint" hidden></div></div>'+
 '<div class="graphfoot">'+(archMode?'<span class="legend"><i></i>A01 · 单程 <i class="alt"></i>A02 · 自洽</span>':'<span class="legend"><i></i>前沿 <b></b>其他方案</span>')+'<button class="plain" id="scale">'+(S.cut?'分段时间轴':'连续时间轴')+' ⇄</button></div></section>'+
 '<aside id="selection"><div class="row"><span class="code">'+v.id+'</span>'+tag(p.front?'前沿方案':'对照方案','mint')+'</div>'+
 '<h2>'+esc(mName(v))+'</h2><div class="muted">'+esc(field(v))+'　·　'+v.architecture+'</div>'+
 '<div class="numbers"><div>实验 MAE<strong>'+fmt(p.error,4)+'</strong></div><div>总耗时<strong>'+fmt(p.seconds,2)+' <small>s</small></strong></div></div>'+
 '<div class="spark"><div class="row"><strong>'+m+' · '+systems[m].element+' K</strong><span class="legend"><i></i>计算 <b></b>实验</span></div><svg id="spark" role="img" aria-label="计算谱和实验均值"></svg></div>'+
 '<div class="pair"><a href="#spectra/'+v.id+'/'+m+'">光谱对照 ↗</a><a href="#reality/'+v.id+'/'+(v.id==='M05'?'M07':'M05')+'/'+m+'">实验验收 ↗</a></div></aside></div>'+
 '<section class="panel rankings"><div class="row"><h2>结果排名</h2>'+segments('group',[['variant','按方案'],['arch','按架构']],S.group)+'</div>'+
 '<div id="board"></div></section>'
 bind('scope',switchScope)
 bind('tier',t=>{S.tier=t;renderFront()})
 bind('group',x=>{S.group=x;S.sort=x==='arch'?'error':'front';S.full=false;renderFront()})
 $('#scale').onclick=()=>{S.cut=!S.cut;renderFront()}
 draw=()=>{
   pareto(ranked,v)
   mini($('#spark'),[v.systems[m].mu,average(systems[m].scans.map(c=>c.mu))])
 }
 draw()
 function board(){
   const arch=S.group==='arch',w=S.weight/100,base=stat(models[0]),pool=models.filter(v=>stat(v).seconds<=budget)
   let rows=arch?Object.values(architectures).map(a=>pool.filter(v=>v.architecture===a.id).sort(accurate)[0]).filter(Boolean):[...pool]
   const score=v=>{
    const t=stat(v),e=sortKey(t.error),r=sortKey(base.error)
    if(S.gate&&(t.seconds>base.seconds||e>r*(1+S.allow/100)))return -1
    return 100*(r/e)**w*(base.seconds/t.seconds)**(1-w)
   }
   const sorters={front:(a,b)=>Number(stat(b).front)-Number(stat(a).front)||fast(a,b),error:accurate,time:fast,score:(a,b)=>score(b)-score(a)||fast(a,b)}
   rows.sort(sorters[S.sort])
   const shown=S.sort==='front'&&!S.full?rows.filter(r=>stat(r).front):rows
   $('#board').innerHTML='<div class="toolbar"><div class="tools">'+(arch?'<span>各架构在预算内的最低误差 · A01 六种实现，A02 两种</span>':options('sort','排序',[['front','前沿优先'],['error','准确性'],['time','速度'],['score','综合试算']],S.sort))+
   '</div><form id="budget" class="tools"><label for="limit">时间预算</label><input id="limit" type="number" step="any" min="0" placeholder="不限" value="'+(S.limit??'')+'"> 秒<button class="soft">应用</button>'+(S.limit!==null?'<button type="button" class="plain" id="clear">重置</button>':'')+'</form></div>'+
   (S.limit===null?'':'<div class="notice">'+(winner?'预算内误差最低　'+winner.id+' · MAE '+fmt(stat(winner).error,6):'没有满足这一预算的实测方案。')+'</div>')+
   (S.sort==='score'?'<div class="weight"><label for="weight">准确性 '+S.weight+'%　速度 '+(100-S.weight)+'%</label><input id="weight" type="range" min="0" max="100" value="'+S.weight+'"><label><input type="checkbox" id="gate" '+(S.gate?'checked':'')+'> 不慢于 M01</label>'+(S.gate?options('allow','允许 MAE 增幅',[[0,'误差不增'],[1,'误差上限 +1%'],[5,'误差上限 +5%']],S.allow):'')+'<a href="'+docs+'protocol.md">公式 ↗</a></div>':'')+
   (shown.length?'<div class="result head"><span>'+(arch?'架构':'方案')+'</span><span>'+(arch?'代表方案':'物理模型')+'</span><span>MAE ↓</span><span>耗时 ↓</span><span>'+(S.sort==='score'?'综合分':'')+'</span></div>':'')+
   shown.map(r=>'<div class="result '+(r.id===v.id?'chosen':'')+'"><button class="rowpick" data-pick="'+r.id+'"><span class="code">'+(arch?r.architecture:r.id)+'</span>'+esc(arch?architectures[r.architecture].title:mName(r))+'</button><span>'+esc(arch?r.id+' · '+mName(r):field(r))+'</span><strong>'+fmt(stat(r).error,6)+'</strong><strong>'+fmt(stat(r).seconds)+' s</strong>'+(S.sort==='score'?'<span>'+(score(r)<0?'未达标':fmt(score(r),2))+'</span>':'<a class="action" href="#'+(arch?'architectures/'+r.architecture+'/'+r.id:'spectra/'+r.id+'/'+m)+'">'+(arch?'架构':'对照')+' ↗</a>')+'</div>').join('')+
   (S.sort==='front'&&rows.some(r=>!stat(r).front)?'<button id="more" class="more">'+(S.full?'只看前沿 ↑':'查看全部 '+rows.length+' 个方案 ↓')+'</button>':'')+
   (arch?Object.values(architectures).filter(a=>!rows.some(r=>r.architecture===a.id)).map(a=>'<p class="subline"><a href="#architectures/'+a.id+'">'+esc(a.title)+' ↗</a>　'+(models.some(r=>r.architecture===a.id)?'超出预算':'尚无可比结果')+'</p>').join(''):'')
   if($('#more'))$('#more').onclick=()=>{S.full=!S.full;board()}
   if($('#sort'))$('#sort').onchange=e=>{S.sort=e.target.value;board()}
   if($('#weight')){
    $('#weight').oninput=e=>{S.weight=+e.target.value;$('.weight label').textContent='准确性 '+S.weight+'%　速度 '+(100-S.weight)+'%'}
    $('#weight').onchange=()=>{board();$('#weight').focus({preventScroll:true})}
    $('#gate').onchange=e=>{S.gate=e.target.checked;board()}
    if($('#allow'))$('#allow').onchange=e=>{S.allow=+e.target.value;board()}
   }
   $('#budget').onsubmit=e=>{e.preventDefault();S.limit=$('#limit').value===''?null:+$('#limit').value;renderFront()}
   if($('#clear'))$('#clear').onclick=()=>{S.limit=null;renderFront()}
   bind('pick',id=>{if(arch)location.hash='#architectures/'+byId(id).architecture+'/'+id
                   else{selectPoint(id);$('.feature').scrollIntoView({block:'start'})}})
 }
 board()
 history.replaceState(null,'','#front/'+v.id+'/'+s+'/'+S.group)
}
let draw=null
function route(){
 const previous=$('nav a[aria-current="page"], .join[aria-current="page"]')?.hash
 draw=null
 if(modal.open)modal.close()
 const [path,id,a,b]=location.hash.slice(1).split('/')
 const tab=({chain:'architectures',evidence:'spectra'})[path]||path
 if(tab==='reality')reality(id,a,b)
 else if(tab==='history')historyView(id,a)
 else if(tab==='spectra')spectra(id,a,b)
 else if(tab==='architectures')architecture(id,a,b)
 else if(tab==='tasks')catalog(id,a)
 else if(tab==='join')proposalPage(id,a,b)
 else{
  S.tier=b==='production'?'production':'research'
  if(byId(id))S.active=id
  if(['all','FeO','Pd'].includes(a)&&a!==S.scope){S.scope=a;S.limit=null;if(a!=='all')S.material=a}
  if(['arch','variant'].includes(b)&&b!==S.group){S.group=b;S.sort=b==='arch'?'error':'front'}
  renderFront()
 }
 $$('nav a,.join').forEach(link=>link.setAttribute('aria-current',link.hash.slice(1)===(tab||'front')?'page':'false'))
 document.title=$('h1').textContent+' · Open First Principles'
 if(previous!=='#'+tab)window.scrollTo(0,0)
}
$('#links').innerHTML='<a href="'+docs+'protocol.md">评测规则 ↗</a><a href="'+docs+'data.md">数据与引用 ↗</a><a href="'+tree+'">GitHub ↗</a>'+(local?'<a href="workbench.html#spectra">跨站实验 ↗</a><a href="workbench.html#issues">复核 ↗</a>':'')
addEventListener('resize',()=>draw?.())
addEventListener('hashchange',route)
route()
