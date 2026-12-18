'use strict'
// Every displayed comparison is keyed to a reviewed implementation and its physical inputs.
function issueUrl(kind, fields={}) {
 const args=new URLSearchParams({template:kind+'.yml',...fields})
 return repo+'/issues/new?'+args
}
function comparePair(first,second){
 const v=byId(first)||byId(S.active)
 const b=byId(second)
 return [v,b&&b!==v?b:byId(v.id==='M05'?'M07':'M05')]
}
function choosePair(v,b,base,m=''){
 const suffix=m?'/'+m:''
 $('#leftRun').onchange=e=>location.hash='#'+base+'/'+e.target.value+'/'+(e.target.value===b.id?v.id:b.id)+suffix
 $('#rightRun').onchange=e=>location.hash='#'+base+'/'+v.id+'/'+e.target.value+suffix
}
const pairChoices=(v,b)=>'<div class="tools compare">'+options('leftRun','评测方案',models.map(modelChoice),v.id)+'<span>对照</span>'+options('rightRun','基线方案',models.filter(t=>t!==v).map(modelChoice),b.id)+'</div>'
function moveMetric(x,unit='',d=4){
 const q=+fmt(x,d)
 return '<span class="delta '+(q>0?'up':q<0?'down':'')+'">'+(q>0?'+':'')+fmt(q,d)+unit+'</span>'
}
function reality(first,second,material){
 const [v,b]=comparePair(first||'M07',second)
 const m=has(systems,material)?material:S.material
 S.active=v.id;S.material=m
 if(S.scope!=='all'&&S.scope!==m){S.scope=m;S.limit=null}
 const a=v.experiment[m],ctrl=b.experiment[m]
 const metrics=[
   ['mae','固定能轴 MAE','',6],['centroid_eV','谱重心 (eV)',' eV',3],
   ['area_10_20','+10 至 20 eV',' 个百分点',2],
   ['area_20_30','+20 至 30 eV',' 个百分点',2],
   ['area_30_40','+30 至 40 eV',' 个百分点',2]
 ]
 const count=Object.values(v.experiment).reduce((s,e)=>s+e.scans.length,0)
 const better=Object.entries(v.experiment).reduce((s,[mat,e])=>s+e.scans.filter((t,i)=>sortKey(t.mae)<sortKey(b.experiment[mat].scans[i].mae)).length,0)
 const diff=stat(v,'all').error-stat(b,'all').error
 const comp=metrics.map(([k,title,unit,n])=>{
  const scale=k.startsWith('area')?100:1
  const aa=a.errors[k]*scale,bb=ctrl.errors[k]*scale
  return '<div class="metric"><span>'+title+'</span><strong>'+fmt(aa,n)+'</strong><span>'+fmt(bb,n)+'</span>'+moveMetric(aa-bb,unit,n)+'</div>'
 }).join('')
 const limit=Math.max(...Object.values(v.experiment).flatMap(e=>[e.spread,e.errors.mae]),...Object.values(b.experiment).map(e=>e.errors.mae))*1.04
 const bars=Object.entries(v.experiment).map(([mat,info])=>{
  const bar=(x,k)=>'<div class="meter '+k+'"><span>'+esc(mat)+'</span><div><i style="width:'+100*x/limit+'%"></i></div><b>'+fmt(x,4)+'</b></div>'
  return '<button class="samplebars '+(mat===m?'select':'')+'" data-systembar="'+mat+'"><span class="row"><strong>'+mat+'</strong><span>'+info.scans.length+' 条实验 · '+info.pairs+' 对</span></span>'+
   bar(info.errors.mae,'pred').replace('<span>'+mat+'</span>','<span>当前</span>')+bar(b.experiment[mat].errors.mae,'base').replace('<span>'+mat+'</span>','<span>基准</span>')+
   bar(info.spread,'obs').replace('<span>'+mat+'</span>','<span>实验间</span>')+'</button>'
 }).join('')
 const scanName=id=>{const s=a.scans.find(x=>x.id===id);return esc(s.station+' '+s.date.slice(0,4))}
 const pairTable=a.comparisons.map(p=>'<div class="row scanpair"><span>'+scanName(p.a)+'　/　'+scanName(p.b)+'</span><span>'+ (p.sameFacility?'同光源':'跨光源')+'　'+fmt(p.mae,5)+'</span></div>').join('')
 const loss=metrics.filter(([k])=>sortKey(a.errors[k])>sortKey(ctrl.errors[k]))
 const status=loss.length?'有 '+loss.length+' 项误差增大':'未发现分项退化'
 const url='#reality/'+v.id+'/'+b.id+'/'
 history.replaceState(null,'',url+m)
 main.innerHTML=subtitle('实验验证','<a href="'+docs+'reality.md" class="soft">判定规则 ↗</a><a class="primary" href="#spectra/'+v.id+'/'+m+'/vs='+b.id+'">查看光谱 ↗</a>','XAS　/　实验与计算')+
 '<section class="panel pairbar">'+pairChoices(v,b)+tag('开发集 · 尚未独立验收','amber')+'</section>'+
 '<div class="realgrid"><section class="panel truth"><div class="row"><h2>离实验还有多远</h2><span>MAE ↓</span></div>'+bars+
 '<p class="detailnote">计算与各条实验比较后取平均。实验间取两两差异的中位数，样品批次可能不同。</p><details><summary>'+m+' · 同光源与跨光源实验差异</summary>'+pairTable+'<p>仅按标称材料分组，不能据此确定仪器漂移或精度下限。</p></details></section>'+
 '<aside class="panel midnight"><h2>对比'+display(b)+'</h2><span class="leadnum">'+better+'<em> / '+count+'</em></span><p>条实测谱的 MAE 降低</p><div class="resultline"><span>两材料等权 MAE 变化</span>'+moveMetric(diff,'',6)+'</div><div class="resultline"><span>两材料耗时变化</span>'+moveMetric(stat(v,'all').seconds-stat(b,'all').seconds,' s',3)+'</div><a class="ghost" href="#history/'+v.id+'/'+b.id+'">追溯算法改动 →</a></aside></div>'+
 '<section class="panel truth"><div class="row"><h2>'+m+' · 关键特征误差</h2>'+segments('truthmat',[['FeO','FeO'],['Pd','Pd']],m)+'</div>'+
 '<div class="metric thead"><span>误差指标</span><span>当前</span><span>基准</span><span>变化 ↓</span></div>'+comp+
 '<div class="notice '+(loss.length?'warnbox':'')+'">'+status+'。后三项为各能段面积占比的绝对误差，单位为百分点。谱重心只覆盖窗口内，不能代替边位。</div>'+
 '<details><summary>逐条查看 '+m+' 的实验偏差</summary>'+a.scans.map((r,i)=>'<div class="scanrow"><a href="#spectra/'+v.id+'/'+m+'/vs='+b.id+'&amp;scan='+r.id+'&amp;view=diff">'+esc(r.station)+' · '+esc(r.date)+' ↗</a><span>MAE '+fmt(r.mae,6)+'</span>'+moveMetric(r.mae-ctrl.scans[i].mae,'',6)+'</div>').join('')+'</details></section>'+
 '<section class="panel truth"><h2>怎样才算准确</h2><p class="threshold">在独立盲测中，每种材料的每个关键指标都要满足预先规定的容差。判定采用同时覆盖的单侧 95% 误差上界。当前仍缺以下证据。</p><div class="evidencegrid">'+
 [['样品与仪器','候选结构待独立确认，缺同批复扫、同步参考箔与仪器响应。'],['绝对物理量','只覆盖标称边后 10–40 eV，不能验收绝对边位和完整预边。'],['独立泛化','缺未见样品、跨站留出和预先冻结的绝对容差。浮点标记仍待排查。']].map(([h,p])=>'<div><strong>'+h+'</strong><p>'+p+'</p></div>').join('')+'</div></section>'
 choosePair(v,b,'reality',m)
 bind('truthmat',val=>location.hash=url+val)
 bind('systembar',val=>{if(val!==m)location.hash=url+val;else $$('.truth')[1].scrollIntoView({block:'start'})})
}
function evolution(v,b){
 const narrow=innerWidth<=700
 const coords=narrow?{M01:[150,43],M02:[77,136],M03:[77,229],M04:[223,136],M05:[223,229],M06:[77,322],M07:[223,322],M08:[150,415]}:{M01:[66,142],M02:[220,61],M03:[378,61],M04:[220,230],M05:[378,230],M06:[538,61],M07:[538,230],M08:[693,142]}
 let edges='',nodes=''
 for(const model of models){
  const [x,y]=coords[model.id],branch=DB.lineage[model.id]
  const css=model===v?'hot':model===b?'vs':''
  for(const p of branch.parents){
   const [xp,yp]=coords[p]
   const path=narrow?'M'+xp+' '+(yp+32)+'C'+xp+' '+(yp+56)+' '+x+' '+(y-56)+' '+x+' '+(y-32):'M'+(xp+55)+' '+yp+'C'+(xp+86)+' '+yp+' '+(x-86)+' '+y+' '+(x-55)+' '+y
   edges+='<path class="edge '+(model===v?'live':'')+'" d="'+path+'" marker-end="url(#edgehead)"/>'
  }
  nodes+='<g tabindex="0" role="button" aria-label="'+display(model)+'" class="rev '+css+'" data-rev="'+model.id+'" transform="translate('+x+' '+y+')"><rect x="-55" y="-32" width="110" height="64" rx="14"/>'+label(0,-5,mName(model),'middle','revnum')+label(0,18,targetName(model),'middle','revtitle')+'</g>'
 }
 return '<div class="scroll"><svg class="network revisions" viewBox="0 0 '+(narrow?'300 458':'760 294')+'" role="group" aria-label="根据组件差异重建的版本关系"><defs><marker id="edgehead" markerWidth="5" markerHeight="5" refX="5" refY="2.5" orient="auto"><path fill="#7286ac" d="M0 0L5 2.5L0 5Z"/></marker></defs>'+edges+nodes+'</svg></div>'
}
function historyView(first,second){
 const [v,b]=comparePair(first||'M08',second||(!first?'M05':null))
 S.active=v.id
 const families=Object.keys(DB.groups)
 const gId=families.includes(v.id)?v.id:'M08'
 const branch=DB.lineage[v.id]
 const change=Object.keys(v.components).filter(k=>v.components[k]!==b.components[k])
 const stageName=id=>architectures[v.architecture].stages.find(s=>s.id===id).title
 const diff=change.map(id=>'<div class="difflink"><span>'+esc(stageName(id))+'</span><del>'+esc(components[b.components[id]].name)+'</del><span>→</span><a href="#architectures/'+v.architecture+'/'+v.id+'/'+id+'">'+esc(components[v.components[id]].name)+' ↗</a></div>').join('')
 history.replaceState(null,'','#history/'+v.id+'/'+b.id)
 main.innerHTML=subtitle('版本历史','<a href="#architectures/'+v.architecture+'/'+v.id+'" class="soft">计算图 ↗</a><a class="soft" href="#join/component/'+v.id+'">起草提案</a><a class="primary" href="#submit/'+v.id+'/all">创建对照分支</a>','XAS　/　FEFF10')+
 '<div class="feature"><section class="panel"><div class="row"><h2>组件组合</h2><div class="tools">'+tag('当前方案','light')+tag('基准方案','green')+'</div></div>'+
 evolution(v,b)+'<p class="detailnote">按已测组件差异重建的关系图，箭头表示改动依赖。选择节点切换方案。</p></section>'+
 '<aside class="panel midnight"><span class="code">FEFF10</span><h2>'+mName(v)+'</h2><p>'+targetName(v)+' · '+esc(architectures[v.architecture].title)+'</p><div class="resultline"><span>实验 MAE</span><b>'+fmt(stat(v,'all').error,6)+'</b></div><div class="resultline"><span>耗时</span><b>'+fmt(stat(v,'all').seconds)+' s</b></div><div class="resultline"><span>父版本</span><span>'+(branch.parents.map(titleOf).join(' + ')||'参考实现')+'</span></div><a class="ghost" href="#reality/'+v.id+'/'+b.id+'/'+S.material+'">核对实验变化 →</a></aside></div>'+
 '<section class="panel branch"><div class="row"><h2>比较分支</h2>'+pairChoices(v,b)+'</div><div class="comparison">'+diff+'</div>'+
 '<div class="row"><span>等权 MAE　'+moveMetric(stat(v,'all').error-stat(b,'all').error,'',6)+'</span><span>耗时　'+moveMetric(stat(v,'all').seconds-stat(b,'all').seconds,' s',3)+'</span>'+
 '<a href="#spectra/'+v.id+'/'+S.material+'/vs='+b.id+'">比较光谱 ↗</a></div>'+
 '<details><summary>源代码和版本</summary>'+[v,b].map(t=>'<p><a href="'+tree+'submissions/'+t.id+'.json">'+display(t)+' ↗</a>　<code>'+t.sha256+'</code></p>').join('')+
 '<a href="'+tree+'engine">FEFF 插入点和 C++ 内核 ↗</a></details></section>'+
 '<section class="panel branch"><div class="row"><h2>合并检验</h2>'+segments('comb',families.map(id=>[id,DB.lineage[id].label]),gId)+'</div><div id="ablation"></div></section>'
 let narrow=innerWidth<=700
 draw=()=>{if(narrow!==(innerWidth<=700)){historyView(v.id,b.id);$('.title').insertAdjacentHTML('afterend',methodsNav('history'))}}
 bind('rev',key=>{if(key!==v.id)location.hash='#history/'+key+'/'+(key===b.id?v.id:b.id)})
 $$('[data-rev]').forEach(el=>el.onkeydown=e=>{if(['Enter',' '].includes(e.key)){e.preventDefault();el.onclick()}})
 choosePair(v,b,'history')
 function group(key){
  const g=DB.groups[key],f=g.effects.all
  $$('[data-comb]').forEach(el=>el.setAttribute('aria-pressed',el.dataset.comb===key))
  $('#ablation').innerHTML='<div class="ablation">'+g.ids.map((id,i)=>{
   const e=stat(byId(id),'all')
   return '<a href="#history/'+id+'/'+(i===0?key:g.ids[0])+'"><span>'+['基线','改动 A','改动 B','组合重算'][i]+'</span><strong>'+titleOf(id)+'</strong><span>MAE '+fmt(e.error,6)+'</span><span>'+fmt(e.seconds)+' s</span></a>'
  }).join('')+'</div>'+
  '<div class="row"><div>交互量　MAE '+moveMetric(f.error,'',6)+'　耗时 '+moveMetric(f.seconds,' s',3)+'</div>'+tag('开发复算 · 尚未准入','amber')+'</div>'+
  '<details><summary>如何判断能否合并</summary><p>交互量 = 组合 − A − B + 基线。三轮耗时中位数不能检验交互显著性。四项均已实测，缺少独立实验、跨规模复测和冻结容差。代码合并不会自动批准科学结论。</p><a href="'+docs+'reality.md">完整标准 ↗</a></details>'
 }
 group(gId);bind('comb',group)
}

const kinds=[
 ['component','组件','替换一个求解环节','固定其余计算条件，对照同一物理问题，说明误差、耗时、内存和失败率。'],
 ['method','方法','提出物理或数学方法','给出可证伪的物理预言、适用范围和能区分新旧近似的实验。'],
 ['architecture','架构','提出完整架构','跑通从输入到可测物理量的全流程。架构、物理或准确性至少一项有实质突破，并由独立评审与实验复算确认。'],
 ['benchmark','题目','设计验收任务','提交可授权的实验依据、样品归属、盲测方案、容差和独立评分器。'],
 ['result','结果','复算已有方案','覆盖全部材料，提供固定版本、运行环境、逐轮记录和完整输出。']
]
function proposalPage(type,id,step){
 const [kind,_,title,help]=kinds.find(x=>x[0]===type)||kinds[0]
 const method=kind==='method',newArch=kind==='architecture',test=kind==='benchmark'
 const needsParent=kind==='component'||kind==='result'
 const parent=byId(id)||byId(S.active)
 const task=has(tasks,id)&&!needsParent?id:parent.task
 const draftKey='ofp.2.'+kind+'.'+task+'.'+(needsParent?parent.id:'')+'.'+(step||'')
 let draft={}
 try{draft=JSON.parse(localStorage.getItem(draftKey)||'{}')||{}}catch{}
 const choices=[['architecture','架构创新'],['physics','物理近似'],['accuracy','实验准确性'],['solver','数值与性能'],['benchmark','实验与评测']]
 const admissible=newArch?choices.slice(0,3):test?choices.slice(-1):method?choices.slice(1,4):choices.slice(2,4).reverse().concat([choices[1]])
 const selected=needsParent?parent.id:''
 const value=k=>$('#'+k).value.trim()
 const field=(name,control)=>'<div class="field"><b>'+name+'</b>'+control+'</div>'
 const input=(k,label,placeholder,extra='')=>'<input id="'+k+'" aria-label="'+label+'" placeholder="'+placeholder+'" required maxlength="120" '+extra+'>'
 const textArea=(k,hint)=>'<textarea id="'+k+'" aria-label="'+hint+'" placeholder="'+hint+'" rows="3" required maxlength="2500"></textarea>'
 main.innerHTML=subtitle('参与贡献','<a class="soft" href="'+repo+'/blob/main/calculation/CONTRIBUTING.md">贡献指南 ↗</a>','Open First Principles　/　XAS')+
 '<div class="titlebar">'+segments('kind',kinds.map(x=>x.slice(0,2)),kind)+'</div>'+
 '<div class="feature"><form class="panel propose" id="proposal"><div class="row"><h2>'+title+'</h2>'+tag('提案 · 不计分','light')+'</div>'+
 '<div class="formgrid">'+field('研究题目',options('task','选择题目',Object.values(tasks).filter(t=>!needsParent||t.id===parent.task).map(t=>[t.id,t.title]),task))+
 field('提案编号',input('proposalID','提案编号','例如 local-green-v1','pattern="[a-zA-Z0-9][a-zA-Z0-9._\\-]{0,63}"'))+'</div>'+
 '<div class="tagset">'+field('算法或方法',input('algorithm','算法或方法','填写方法与版本，可提出新方法'))+
 field('材料体系','<div class="tools" id="materials"></div>')+field('目标物理量','<output id="observable"></output>')+'</div>'+
 '<div class="formgrid" id="parents">'+field('继承版本',options('parent','继承版本',[...(!needsParent?[['','独立提案']]:[]),...models.map(modelChoice)],selected))+
 field('组合另一个版本',options('also','另一个版本',[['','无'],...models.map(modelChoice)],''))+'</div>'+
 '<div class="formgrid">'+field('改动位置','<div id="targetbox"></div>')+field('主要贡献',options('contribution','主要贡献',admissible,admissible[0][0]))+'</div>'+
 field('研究假设',textArea('hypothesis','说明改动、预期效果和适用范围'))+
 field('如何验收',textArea('test','列出实验对照、容差、复算方法和计算预算'))+
 '<div id="feedback" role="status"></div><div class="tools"><button class="primary" id="download" type="submit">导出提案 ↓</button>'+
 '<button type="button" id="github" class="soft">在 GitHub 预览 ↗</button><button type="button" id="clearDraft" class="plain">清空草稿</button></div></form>'+
 '<aside class="panel pale criteria"><h2>验收要求</h2><p>'+help+'</p><a href="'+docs+'reality.md">科学准入规则 ↗</a>'+
 '<div class="summary"><h3>本次投稿</h3><p id="summary"></p><div id="origins"></div></div>'+
 '<p>草稿只保存在本浏览器。导出文件可通过拉取请求提交，或在 GitHub 预览后自行发起讨论。</p>'+
 (newArch?'<a href="#design/'+parent.architecture+'" class="primary">设计计算图 →</a>':'')+
 (test?'<a href="'+issueUrl('task')+'">提议全新体系或物理量 ↗</a>':'<a href="#history/'+parent.id+'">回看版本关系 →</a>')+'</aside></div>'
 bind('kind',key=>{location.hash='#join/'+key+'/'+(['component','result'].includes(key)?parent.id:value('task'))})
 const form=$('#proposal')
 const restore=(k,x)=>{if(x!==undefined&&($('#'+k).tagName!=='SELECT'||[...$('#'+k).options].some(s=>s.value===x)))$('#'+k).value=x}
 for(const k of ['task','proposalID','algorithm','contribution','parent','also','hypothesis','test'])restore(k,draft[k])
 function selectTask(picked){
  const t=tasks[value('task')]
  $('#materials').innerHTML=t.systems.map(m=>'<label><input type="checkbox" name="system" value="'+esc(m)+'" '+(kind==='result'?'checked disabled':!picked||picked.includes(m)?'checked':'')+'> '+esc(m)+'</label>').join('')
  $('#observable').textContent=t.observable
  $('#parents').hidden=t.id!==parent.task
  if($('#parents').hidden)$('#parent').value=''
 }
 function chooseParent(restoreTarget){
  const p=byId(value('parent'))
  const second=$('#also')
  second.disabled=!p||kind==='result'
  for(const i of second.options)i.disabled=!!p&&i.value===p.id
  if(!p||kind==='result'||second.value===p.id)second.value=''
  const stages=architectures[(p||parent).architecture].stages
  if(kind==='component')$('#targetbox').innerHTML=options('target','改动位置',stages.map(s=>[s.id,s.title]),step||'response')
  else $('#targetbox').innerHTML=input('target','改动位置',newArch?'结构到吸收谱':test?'实验协议':'方法或计算环节')
  if(kind==='result'){
   $('#target').value='end-to-end';$('#target').readOnly=true
   $('#algorithm').value=display(p);$('#algorithm').readOnly=true
  }else restore('target',restoreTarget)
 }
 selectTask(draft.systems)
 chooseParent(draft.target)
 $('#task').onchange=()=>{selectTask();chooseParent(value('target'));refresh()}
 $('#parent').onchange=()=>{chooseParent(value('target'));refresh()}
 const selectedSystems=()=>$$('#materials input:checked').map(el=>el.value)
 function read(){
  const record={type:kind,status:'proposal',id:value('proposalID'),protocol:DB.policy.version,task:value('task'),
   tags:{algorithm:kind==='result'?byId(value('parent')).variant:value('algorithm'),systems:selectedSystems(),observable:$('#observable').textContent},
   parents:[value('parent'),value('also')].filter(Boolean).map(id=>({id,sha256:byId(id).sha256}))}
  for(const k of ['hypothesis','test','target','contribution'])record[k]=value(k)
  return record
 }
 function refresh(){
  const r=read()
  $('#feedback').textContent=''
  $('#summary').textContent=[value('algorithm')||'待填算法',r.tags.systems.join(' · ')||'待选体系',r.tags.observable].join('　×　')
  $('#origins').innerHTML=r.parents.map(o=>'<a href="#history/'+o.id+'">'+titleOf(o.id)+' ↗</a>').join(' + ')
  try{localStorage.setItem(draftKey,JSON.stringify({...r,proposalID:r.id,...r.tags,parent:value('parent'),also:value('also')}))}
  catch{$('#feedback').textContent='本浏览器未能保存草稿，请及时导出。'}
 }
 function submit(external){
  if(!form.reportValidity())return
  const r=read()
  let error=''
  if(!r.tags.systems.length)error='至少选择一个材料体系。'
  if(byId(r.id))error='该编号已用于在榜方案。'
  if(![r.hypothesis,r.test,r.target,r.tags.algorithm].every(Boolean))error='请补全非空研究字段。'
  if(error){$('#feedback').textContent=error;return}
  if(!external){save(r,r.id);return}
  const fields={title:'['+kind+'] '+r.id,algorithm:r.tags.algorithm,systems:r.tags.systems.join(', '),observable:r.tags.observable,
   parents:r.parents.map(p=>p.id+'@'+p.sha256).join(' + ')||'独立提案',target:r.task+' / '+r.target,contribution:r.contribution,hypothesis:r.hypothesis,test:r.test}
  const link=issueUrl(test?'task':kind,fields)
  if(link.length>7400){$('#feedback').textContent='预览链接过长，请导出完整提案并通过拉取请求提交。';return}
  window.open(link,'_blank','noopener,noreferrer')
 }
 form.oninput=refresh
 form.onchange=refresh
 form.onsubmit=e=>{e.preventDefault();submit(false)}
 $('#github').onclick=()=>submit(true)
 $('#clearDraft').onclick=()=>{try{localStorage.removeItem(draftKey)}catch{}proposalPage(type,id,step)}
 refresh()
}

function localRead(key,fallback){
 try{return JSON.parse(localStorage.getItem(key))??fallback}catch{return fallback}
}
function localWrite(key,obj){
 try{localStorage.setItem(key,JSON.stringify(obj));return true}catch{msg('未能保存到浏览器，请导出本地文件。');return false}
}
function community(section='notes'){
 const notes=DB.catalog.notes,article=notes.find(n=>n.id===section)
 const tab=article?'notes':['notes','open','proposals','write','github'].includes(section)?section:'notes'
 main.innerHTML=subtitle('研究社区',`<a class="soft" href="#community/write">${icon('SquarePen')} 写研究记录</a><a class="primary" href="#reviews/prepare">${icon('Plus')} 提交贡献</a>`,'Open First Principles　/　XAS')+
 subnav([['notes','研究记录'],['open','开放问题'],['proposals','提案'],['github','讨论'],['write','草稿']].map(([key,label])=>['community/'+key,label]),'')+
 `<div class="communitylayout"><div id="feed"></div>
 <aside class="panel contribute"><h2>参与研究</h2><a class="cmd" href="#research">研究项目 ${arrow}</a><a class="cmd" href="#researchers">研究者榜 ${arrow}</a>${kinds.map(([kind,t,title])=>`<a class="cmd" href="#join/${kind}">${title} ${arrow}</a>`).join('')}
 <div class="guide"><a href="${tree}CONTRIBUTING.md">贡献指南 ${out}</a><a href="${repo}/pulls">审阅代码 ${out}</a><a href="${repo}/actions">持续集成 ${out}</a></div></aside></div>`
 $$('.subnav a').forEach(a=>a.classList.toggle('selected',a.hash==='#community/'+tab))
 const feed=$('#feed')
 if(article){
  feed.innerHTML=`<article class="panel paper"><a href="#community">← 返回研究记录</a><h2>${esc(article.title)}</h2><div class="tools">${tag(article.kind,'light')}${tag(article.system)}${tag(article.observable)}</div>
  <p class="noteprose">${esc(article.body)}</p><div class="tools">
  <a href="#reality/${article.method}/${article.reference}/${article.system}" class="primary">检查实验结果 ${arrow}</a>
  <a class="soft" href="#modules/response/${article.method}/${article.system}">模块耗时</a>
  <a href="${repo}/edit/main/calculation/notes/${article.id}.json">协作修订 ${out}</a>
  <a href="${repo}/issues/new?title=${encodeURIComponent('[讨论] '+article.title)}">讨论 ${out}</a></div></article>`
 }else if(tab==='notes'){
  feed.innerHTML=notes.map(t=>`<a class="panel post" href="#community/${t.id}"><div class="row"><span class="chip">${icon('BookOpen',17)}${esc(t.kind)}</span><span>${esc(t.algorithm)}　/　${esc(t.system)}</span></div>
  <h2>${esc(t.title)}</h2><p>${esc(t.summary)}</p><b>查看记录与数据 ${arrow}</b></a>`).join('')
 }else if(tab==='open'){
  feed.innerHTML=Object.values(tasks).filter(t=>t.status==='design').map(t=>`<section class="panel post">${tag(t.observable,'light')}<h2>${esc(t.title)}</h2><p>${esc(t.requirement)}</p><div class="tools"><a href="#tasks/${t.id}/map">查看任务 ${arrow}</a><a href="#join/benchmark/${t.id}">补充评测 ${arrow}</a></div></section>`).join('')
 }else if(tab==='proposals'){
  const drafts=[]
  try{for(let i=0;i<localStorage.length;i++){
   const key=localStorage.key(i)
   if(!key.startsWith('ofp.2.'))continue
   const d=localRead(key,null)
   if(!d||!d.id&&!d.hypothesis)continue
   drafts.push({key,item:d})
  }}catch{}
  feed.innerHTML=`<section class="panel"><h2>我的提案草稿</h2>${drafts.map(({key,item})=>{
   const k=key.slice(6).split('.')
   return `<a class="cmd" href="#join/${esc(k[0])}/${esc(k[2]||k[1])}/${esc(k.slice(3).join('.'))}">${esc(item.id||item.hypothesis.slice(0,36))} ${arrow}</a>`
  }).join('')||'<p>当前浏览器没有未完成的提案。</p>'}<a class="primary" href="#join">创建提案</a></section>
  <section class="panel related"><h2>已登记提案</h2>${DB.proposals.map(p=>`<a class="cmd" href="${tree}proposals/${esc(p.id)}.json">${esc(p.tags.algorithm)} · ${esc(p.tags.systems.join(' / '))} · ${esc(p.tags.observable)} ${out}</a>`).join('')||'<p>尚无已登记的外部提案。</p>'}<a href="${repo}/pulls">查看拉取请求 ${out}</a></section>`
 }else if(tab==='github'){
  feed.innerHTML=`<section class="panel"><div class="row"><h2>GitHub 讨论与评审</h2><a class="primary" href="${repo}/issues/new/choose">发起讨论 ${out}</a></div><div id="threadlist"><p>从仓库加载公开讨论和拉取请求。</p></div><div class="tools"><button id="threads">加载最新讨论</button><a href="${repo}/issues">全部议题 ${out}</a></div></section>`
  $('#threads').onclick=async e=>{
   const btn=e.currentTarget,box=$('#threadlist')
   btn.disabled=true;box.textContent='正在读取公开记录…'
   try{
    const resp=await fetch('https://api.github.com/repos/xiaruizhan/physics/issues?state=all&per_page=50',{signal:AbortSignal.timeout(9000)})
    if(!resp.ok)throw Error()
    const rows=(await resp.json()).filter(r=>Number.isInteger(r.number))
    box.innerHTML=rows.map(r=>`<a class="cmd" href="${repo}/${r.pull_request?'pull':'issues'}/${r.number}"><span>${esc(r.title)}</span>${tag(r.state==='open'?'开放':'已关闭')}</a>`).join('')||'<p>暂无公开讨论。</p>'
   }catch{box.textContent='未能读取讨论，请通过下方链接查看 GitHub。'}
   btn.disabled=false
  }
 }else writeNote(feed)
}
function writeNote(feed){
 const key='ofp.notebook.1'
 const saved=localRead(key,{})
 feed.innerHTML=`<form class="panel" id="editor"><div class="row"><h2>研究记录</h2><span id="savestate">仅在本机保存</span></div>
 <p>这里记录开发集的可复算对照。个人实验报告可另附在提案中，提交前请确认数据已获授权。</p>
 <label>标题<input required maxlength="180" id="noteTitle" placeholder="你的研究问题"></label>
 <div class="formgrid"><label>计算方法${options('noteMain','计算方法',models.map(modelChoice),S.active)}</label><label>对照${options('noteBase','基准方法',models.map(modelChoice),S.active==='M05'?'M07':'M05')}</label></div>
 <label>材料${options('noteSystem','材料',[['FeO','FeO · Fe K'],['Pd','Pd · Pd K']],S.material)}</label>
 <label>摘要<input required maxlength="430" id="noteIntro"></label>
 <div class="row"><b>正文</b><button class="plain" type="button" id="insertStat">插入实际对照数值 ${icon('Plus')}</button></div>
 <textarea id="noteBody" aria-label="记录正文" placeholder="写下研究假设、方法、证据与局限" required rows="9" maxlength="30000"></textarea>
 <div class="tools"><button id="saveNote" class="primary" type="submit">导出投稿文件</button><button id="previewNote" type="button">预览</button>
 <a href="${repo}/upload/main/calculation/notes">提交到仓库 ${out}</a></div></form>`
 const fields=['noteTitle','noteMain','noteBase','noteSystem','noteIntro','noteBody']
 const value=k=>$('#'+k).value.trim()
 for(const k of fields)if(saved[k])$('#'+k).value=saved[k]
 $('#editor').oninput=()=>{if(localWrite(key,Object.fromEntries(fields.map(k=>[k,$('#'+k).value]))))$('#savestate').textContent='已自动保存到此浏览器'}
 $('#insertStat').onclick=()=>{
  const m=value('noteSystem')
  $('#noteBody').value+='\n'+['noteMain','noteBase'].map(k=>{const v=byId(value(k));return m+' · '+display(v)+'　MAE '+fmt(stat(v,m).error,6)+'　耗时 '+fmt(stat(v,m).seconds)+' s'}).join('\n')+'\n'
  $('#editor').oninput()
 }
 $('#previewNote').onclick=()=>pop(esc(value('noteTitle')||'预览'),`<p class="noteprose">${esc(value('noteBody'))}</p>`)
 $('#editor').onsubmit=e=>{
  e.preventDefault()
  if(value('noteBase')===value('noteMain'))return msg('请选择不同的对照方法。')
  if(!['noteTitle','noteBody','noteIntro'].every(k=>value(k)))return msg('请补全研究记录。')
  if(/[<>]/.test(value('noteTitle')+value('noteIntro')))return msg('标题和摘要不能包含尖括号。')
  const id='xas-'+Date.now(),v=byId(value('noteMain'))
  save({id,title:value('noteTitle'),kind:'研究记录',task:'xas-k',method:v.id,reference:value('noteBase'),system:value('noteSystem'),algorithm:display(v),observable:tasks['xas-k'].observable,summary:value('noteIntro'),body:value('noteBody')},id)
 }
}
