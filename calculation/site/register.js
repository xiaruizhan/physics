'use strict'

// Browser-only submission. Preserve the selected input and observable contract.
function registerObject(id,pane){
 const {text,sha,require}=contributionArchive
 const entries=DB.contributions.items
 const [seed,query]=(id||'').split('?')
 id=seed
 const systems=entries.filter(t=>t.kind==='system')
 const bases=entries.filter(t=>['task','method','observable'].includes(t.kind))
 const initial=entryById(id)
 const point=initial?.kind==='system'?initial:null
 const independentMethod=initial?.kind==='observable'&&new URLSearchParams(query).get('kind')==='method'
 let kind=initial?.kind==='method'||id==='method'||independentMethod?'method':'task'
 const first=type=>bases.find(t=>t.kind===type&&(!point||t.tags.systems.includes(point.details.name)))
 let origin=point||!id||['method','task'].includes(id)?first(kind)||first('observable'):bases.find(t=>t===initial)
 if(!origin){
  pane.innerHTML=`<section class="panel"><h2>请选择已登记的题目、方法或物理量</h2><a href="#reviews/registry">查看已登记的版本 ${arrow}</a></section>`
  return
 }
 const el=id=>pane.querySelector('#'+id)
 const get=id=>el(id).value.trim().replace(/\s+/g,' ')
 const all=selector=>Array.from(pane.querySelectorAll(selector))
 const ref=t=>({id:t.id,sha256:t.sha256})
 const family=()=>origin.kind===kind
 const selected=()=>all('#regSystems input:checked').map(input=>entryById(input.value))
 const equationInput=(id,title,hint)=>`<label>${title}<textarea required id="${id}" rows="2" maxlength="1500" placeholder="${hint}"></textarea></label>`
 const nameInput=(id,title,hint,limit=250)=>`<label>${title}<input id="${id}" required maxlength="${limit}" placeholder="${hint}"></label>`
 const fields=segments('regkind',[['task','计算任务'],['method','理论方法']],kind)
 pane.innerHTML=`<div class="registration">
  <div class="row regHead">${fields}<button class="plain" id="regMatches" type="button" aria-live="polite"></button></div>
  <form id="regForm">
   <section class="panel regScope">
    <div class="row"><h2>适用范围</h2><span id="regVersion" class="tag light"></span></div>
    <label>起始版本<select id="regOrigin"></select></label>
    <div class="regBasis"><span>物理量</span><strong id="regQuantity"></strong><span id="regShape"></span></div>
    <fieldset><legend>材料体系</legend><div id="regSystems"></div></fieldset>
    <label>算法范围<select id="regAlgorithm"></select></label>
    <details id="regConditions"><summary>输入与实验条件</summary><div id="regContract"></div></details>
    <div class="regGuide"><span>新增体系和物理量时，请在同一份 PR 中一起核验。</span>
     <a target="_blank" rel="noopener" href="${docs}contributions.md#批量核验同一-pr">批量提交指南 ${out}</a></div>
   </section>
   <section class="panel regMain">
    <div class="row"><h2 id="regHeading"></h2><a id="regPrior" target="_blank" rel="noopener">查看起点 ${out}</a></div>
    <div class="regPair">${nameInput('regTitle','标题','简述主要改动')}${nameInput('regKey','新版本标识','小写英文、数字与连字符',63)}</div>
    <label><span id="regSummaryTitle"></span><textarea required id="regSummary" rows="2" maxlength="2000"></textarea></label>
    <fieldset id="regTask">
     <div class="regPair"><label>新协议名称与版本<input required maxlength="250" id="regProtocol" placeholder="例如 Near-edge-window / 1"></label>
      <label>每个体系的重复次数<input type="number" required min="1" max="30" step="1" id="regRounds" value="3"></label></div>
     <div class="regUpload">
      <div class="row"><strong>参考数据</strong><button type="button" id="regTemplate" class="soft">${icon('Download',15)} 下载模板</button></div>
      <p id="regHint"></p>
      <input type="file" accept=".json,application/json" id="regReference" aria-label="参考数据 JSON" required>
      <div id="regPreview" role="status"></div><div id="regFileError" role="alert"></div>
     </div>
    </fieldset>
    <fieldset id="regMethod">
     ${equationInput('regEquation','核心方程','明确计算量与近似，矩阵元可用 ⟨ ⟩')}
     ${equationInput('regPrediction','可检验预言','给出可量化的预测及适用条件')}
     ${equationInput('regFailure','失败条件','说明哪些实验结果或数值偏差将否定预言')}
    </fieldset>
    <div class="regCredits">
     <div class="regPair">${nameInput('regAuthor','作者 · GitHub 用户名','贡献者账号',63)}
      <label>执行者<input id="regAgent" required value="human" maxlength="100"></label></div>
     ${nameInput('regLicense','许可与使用范围','核对你有权公开的内容与授权')}
    </div>
    <p id="regDisclaimer"></p>
    <div role="alert" id="regError"></div>
    <div class="tools regButtons">
     <button type="submit" id="regExport" class="primary">${icon('Download',16)} 下载投稿包</button>
     <button type="button" id="regAgentCopy" class="soft">${icon('Copy',16)} 复制给 Agent</button>
    </div>
   </section>
  </form>
 </div>`
 let evidence=null,revision=0
 const drafts=new Map()
 const form=el('regForm')
 const url=()=>history.replaceState(null,'','#reviews/register/'+origin.id+(!family()&&kind==='method'?'?kind=method':''))
 // Same input and output variance as contributions.compatible(). This previews interfaces only.
 function matches(){
  const {inputs,outputs,conditions}=origin.contract
  const names=selected().map(s=>s.details.name),algorithm=get('regAlgorithm')
  const subset=(a,b)=>a.every(p=>b.some(q=>p.quantity===q.quantity&&p.unit===q.unit&&p.shape===q.shape))
  return names.length?entries.filter(t=>t.kind==='implementation'&&
   (algorithm==='*'||t.tags.algorithm===algorithm)&&t.tags.observable===origin.tags.observable&&
   names.every(s=>t.tags.systems.includes(s))&&subset(t.contract.inputs,inputs)&&subset(outputs,t.contract.outputs)&&
   Object.keys(conditions).length===Object.keys(t.contract.conditions).length&&
   Object.entries(conditions).every(([k,v])=>t.contract.conditions[k]===v)):[]
 }
 const countMatches=()=>{el('regMatches').innerHTML=matches().length+' 个接口匹配的实现 '+icon('ArrowRight',15)}
 el('regAlgorithm').onchange=countMatches
 el('regMatches').onclick=()=>{
  const rows=matches()
  pop('接口匹配的实现','<p>根据材料、物理量、算法范围、端口和条件预览。接口匹配不能证明已实现该方法或通过评测。</p>'+
   (rows.map(t=>'<a class="cmd" target="_blank" rel="noopener" href="'+entryLink(t)+'">'+esc(t.title)+out+'</a>').join('')||
    '<p>尚无完全匹配的实现，仍可登记研究问题。</p>'))
 }
 function target(){
  return origin.contract.outputs.find(p=>p.quantity===origin.tags.observable)||origin.contract.outputs[0]
 }
 function dimension(){
  const shape=target().shape
  return shape==='scalar'?1:/^[1-9]\d*$/.test(shape)?Number(shape):0
 }
 function refresh(){
  revision++
  evidence=null
  for(const id of ['regPreview','regError','regFileError'])el(id).replaceChildren()
  el('regReference').value=''
  const samples=selected()
  el('regTemplate').disabled=!samples.length
  el('regReference').disabled=!samples.length
  el('regExport').disabled=!samples.length||kind==='task'
  countMatches()
  if(!samples.length)el('regError').textContent='请至少选择一个材料体系。'
  const size=dimension()
  el('regHint').textContent=`每个体系的每次观测填一行${size?'，每行 '+size+' 个数值':''}。保留输入摘要，仅选择可公开的 JSON。`
 }
 function scope(names){
  const task=kind==='task'
  for(const b of all('[data-regkind]'))b.setAttribute('aria-pressed',String(b.dataset.regkind===kind))
  for(const [k,show] of [['regTask',task],['regMethod',!task]]){
   el(k).hidden=!show;el(k).disabled=!show
  }
  el('regHeading').textContent=task?'定义新任务':'提出新方法'
  el('regSummaryTitle').textContent=task?'任务说明与验收条件':'物理假设与近似'
  el('regSummary').placeholder=task?'说明参考值来源、比较方式和可支持的结论':'说明模型假设、相对原方法的变化及物理依据'
  el('regDisclaimer').textContent=task?'文件仅在本页处理。按通用 MAE 计分，开发样只供诊断，科学准入需要独立实验。':'方法只登记理论主张。关联计算架构、提交实现并独立复验后，再评价效果。'
  const choices=[...bases.filter(t=>t.kind===kind),...bases.filter(t=>t.kind==='observable')]
  el('regOrigin').replaceChildren(...choices.map(t=>new Option((t.kind==='observable'?'从物理量起步 · ':'继承 · ')+t.title,t.id)))
  el('regOrigin').value=origin.id
  el('regVersion').textContent=family()?'v'+origin.version+' → v'+(origin.version+1):'独立版本 v1'
  el('regPrior').href=entryLink(origin)
  const p=target()
  el('regQuantity').textContent=origin.tags.observable
  el('regShape').textContent=p.unit+' · '+p.shape
  const allowed=systems.filter(t=>origin.tags.systems.includes(t.details.name))
  const on=names&&allowed.some(s=>names.includes(s.details.name))?names:origin.tags.systems
  el('regSystems').innerHTML=allowed.map(t=>`<label title="${esc(t.title)}"><input type="checkbox" value="${t.id}" ${on.includes(t.details.name)?'checked':''}>${esc(t.details.name)}</label>`).join('')
  const algorithms=entries.filter(t=>t.kind==='implementation'&&t.tags.observable===origin.tags.observable)
  const kinds=new Map([['*','所有兼容实现'],...algorithms.map(t=>[t.tags.algorithm,t.title])])
  if(!kinds.has(origin.tags.algorithm))kinds.set(origin.tags.algorithm,origin.tags.algorithm)
  el('regAlgorithm').replaceChildren(...Array.from(kinds,([k,t])=>new Option(t,k)))
  el('regAlgorithm').value=origin.tags.algorithm
  const prior=origin.kind==='method'?`<p><b>原方程</b>　${esc(origin.details.equation)}</p>`:''
  el('regContract').innerHTML=`${prior}<p>${esc(Object.values(origin.contract.conditions).join(' · '))}</p>`+
   allowed.map(t=>`<a target="_blank" rel="noopener" href="${esc(sourceFile(t.details.structure.path))}">${esc(t.details.name)} 结构输入 ${out}</a>`).join('')
  if(task)el('regRounds').value=origin.details.repeats||3
  refresh()
 }
 function template(){
  const inputs=selected().map(t=>[t.details.name,t.details.structure.sha256])
  require(inputs.length,'请先选择材料。')
  return {inputs:Object.fromEntries(inputs),targets:Object.fromEntries(inputs.map(([k])=>[k,[[]]]))}
 }
 function validateFile(source){
  const data=JSON.parse(source)
  const {inputs:expected}=template()
  const same=(a,b)=>a&&typeof a==='object'&&!Array.isArray(a)&&Object.keys(a).length===Object.keys(b).length&&Object.keys(b).every(k=>Object.hasOwn(a,k))
  require(same(data,{inputs:null,targets:null})&&same(data.inputs,expected)&&same(data.targets,expected),'请使用所选体系的最新模板，保留全部材料和输入摘要。')
  // The supported shape has exactly two top-level keys and two maps keyed by system.
  const count=(source.match(/"(?:[^"\\]|\\.)*"\s*:/g)||[]).length
  require(count===2+2*Object.keys(expected).length,'参考文件含重复字段或额外的嵌套对象。')
  const fixed=target().unit==='窗均值归一'&&dimension()===121
  for(const [name,pin] of Object.entries(expected)){
   require(data.inputs[name]===pin,name+' 的结构输入已改变，请核对摘要。')
   const vectors=data.targets[name],n=dimension()||vectors?.[0]?.length
   require(Array.isArray(vectors)&&vectors.length&&n&&vectors.every(row=>Array.isArray(row)&&row.length===n&&row.every(x=>Number.isFinite(x)&&Math.abs(x)<=1e100)),
     name+' 的参考值需为非空等长数值行'+(dimension()?'，每行 '+dimension()+' 个数值。':'。'))
   if(fixed)require(vectors.every(row=>row.every(y=>y>=0)&&Math.abs(row.reduce((a,b)=>a+b,0)-(row[0]+row.at(-1))/2-120)<1e-6),
      name+' 需要非负强度，并按固定能窗梯形积分归一。')
  }
  return data.targets
 }
 function plotPreview(vectors){
  return Object.entries(vectors).map(([name,rows])=>{
   const n=rows[0].length,avg=rows[0].map((_,i)=>mean(rows.map(row=>row[i])))
   let low=Infinity,high=-Infinity
   for(const v of avg){low=Math.min(low,v);high=Math.max(high,v)}
   const count=Math.min(180,n)
   const pts=Array.from({length:count},(_,i)=>{
    const frac=i/(count-1||1),val=avg[Math.round(frac*(n-1))]
    return (frac*144).toFixed(1)+','+(high===low?18:33-30*(val-low)/(high-low)).toFixed(2)
   }).join(' ')
   const line=n>1?`<svg viewBox="0 0 144 36" role="img" aria-label="${esc(name)} 参考均值，独立纵轴"><polyline points="${pts}" fill="none" stroke="currentColor" stroke-width="1.8"/></svg>`:`<span>${esc(avg[0])}</span>`
   return `<div><strong>${esc(name)}</strong>${line}<span>${rows.length} 行 × ${n} 点</span></div>`
  }).join('')
 }
 el('regReference').onchange=async event=>{
  const seq=++revision,file=event.currentTarget.files[0]
  el('regPreview').replaceChildren()
  el('regFileError').textContent=''
  evidence=null
  el('regExport').disabled=true
  if(!file)return
  try{
   require(file.size>0&&file.size<=2000000,'请选择不超过 2 MB 的非空 JSON。')
   const bytes=new Uint8Array(await file.arrayBuffer())
   if(!pane.isConnected||seq!==revision)return
   const rows=validateFile(new TextDecoder('utf-8',{fatal:true}).decode(bytes))
   const sha256=await sha(bytes)
   if(!pane.isConnected||seq!==revision)return
   evidence={bytes,sha256}
   el('regPreview').innerHTML=plotPreview(rows)
   el('regExport').disabled=false
  }catch(e){
   if(seq===revision&&pane.isConnected)el('regFileError').textContent=e.name==='SyntaxError'?'无法解析 JSON。请检查模板格式。':e.message
  }
 }
 el('regSystems').onchange=refresh
 el('regTemplate').onclick=()=>save(template(),'reference')
 el('regOrigin').onchange=event=>{
  origin=entryById(event.target.value)
  scope()
  url()
 }
 for(const button of all('[data-regkind]'))button.onclick=()=>{
  if(kind===button.dataset.regkind)return
  const names=selected().map(t=>t.details.name)
  const separate=['regTitle','regKey','regSummary']
  drafts.set(kind,Object.fromEntries(separate.map(k=>[k,el(k).value])))
  kind=button.dataset.regkind
  for(const k of separate)el(k).value=drafts.get(kind)?.[k]||''
  origin=bases.find(t=>t.kind===kind&&t.tags.observable===origin.tags.observable)
     ||bases.find(t=>t.kind==='observable'&&t.tags.observable===origin.tags.observable)
  scope(names)
  url()
 }
 el('regAgentCopy').onclick=()=>copyToAgent([
  '准备'+(kind==='task'?'计算任务':'理论方法')+'。在 xiaruizhan/physics 的 '+DB.publication.revision+' 版本下进入 calculation。',
  '核验 contributions/'+origin.id+'/manifest.json，登记摘要 '+origin.sha256+'。沿用 '+origin.tags.observable+' 的物理条件。',
  '算法范围 '+el('regAlgorithm').selectedOptions[0].textContent+'。体系 '+selected().map(t=>t.details.name).join('、')+'。'+Object.values(origin.contract.conditions).join('。'),
  kind==='task'?'给出新协议、重复次数、参考值来源及公开授权。按页面下载的模板填值。':'明确方程、物理假设、可检验预言和失败条件。',
  '先核对 docs/contributions.md。不得虚构数据、上传文件或自动执行外来源码。'
 ].join('\n'))
 function prepare(){
  const id=get('regKey'),author=get('regAuthor'),title=get('regTitle'),summary=get('regSummary')
  const agent=get('regAgent'),license=get('regLicense'),algorithm=get('regAlgorithm')
  const {contract,version}=origin,systems=selected().map(t=>t.details.name)
  require(/^[a-z0-9][a-z0-9-]{0,62}$/.test(id)&&!entryById(id),'请使用尚未登记的新版本标识。')
  require(/^[A-Za-z0-9][A-Za-z0-9_-]{0,62}$/.test(author),'请核对 GitHub 用户名。')
  require(text(title)&&text(summary,2000)&&text(agent,100)&&text(license),'请核对标题、说明、执行者与许可。不要填写本机路径或尖括号。')
  require(systems.length,'请至少选择一个体系。')
  const files={}
  let details
  if(kind==='method'){
   details={equation:get('regEquation'),prediction:get('regPrediction'),failure:get('regFailure')}
   require(Object.values(details).every(v=>text(v,1500)),'请完整填写方程、预言与失败条件。比较符号请用 ≤、≥。')
   require(!family()||Object.keys(details).some(k=>details[k]!==origin.details[k])||summary!==origin.summary,'请说明相对原方法改变的假设或推论。')
  }else{
   const protocol=get('regProtocol'),repeats=Number(get('regRounds'))
   require(text(protocol)&&!entries.some(t=>t.kind==='task'&&t.details.protocol===protocol),'请提供新的协议名称与版本，避免复用已登记的评分器。')
   require(Number.isSafeInteger(repeats)&&repeats>=1&&repeats<=30,'重复次数须为 1 至 30 的整数。')
   require(evidence,'请先核对参考数据。')
   const path='contributions/'+id+'/reference/values.json'
   details={protocol,repeats,evaluator:'values/1',reference:{path,sha256:evidence.sha256}}
   files[path]=evidence.bytes
  }
  const manifest={schema:DB.contributions.schema,id,kind,title,author,agent,summary,license,contract,source:[],
   version:family()?version+1:1,parents:family()?[ref(origin)]:[],roles:{[author]:[kind==='task'?'evaluation':'theory']},
   tags:{algorithm,systems,observable:origin.tags.observable},details}
  return {manifest,files}
 }
 form.oninput=()=>{el('regError').textContent=''}
 form.onsubmit=async event=>{
  event.preventDefault()
  try{
   const {manifest,files}=prepare()
   await saveContributionZip(manifest,files)
   if(pane.isConnected)readyToReview(manifest.id,manifest.author,manifest.kind==='task'?'任务':'方法')
  }catch(e){if(pane.isConnected)el('regError').textContent=e.message}
 }
 scope(point?[point.details.name]:null)
}
