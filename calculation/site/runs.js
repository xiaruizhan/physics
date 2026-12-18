'use strict'
const roleCaption={base:'基线',a:'改动一',b:'改动二',ab:'组合'}
const changeLabel={response:'散射求解器',hole:'芯空穴',potential:'有效势'}
const decisionLabel={rejected:'未通过',diagnostic:'仅诊断',pending:'待复验'}
const branchPreset=id=>DB.branches.presets.find(t=>t.id===id)
const sourceFile=(path,suffix='')=>repo+'/blob/'+DB.publication.revision+'/calculation/'+path.split('/').map(encodeURIComponent).join('/')+suffix
const revisionLink=path=>{
 const sha=DB.publication.history[path]
 return `<a href="${sha?repo+'/commit/'+sha:repo+'/commits/main/calculation/'+path}">提交历史 ${out}</a>`
}
const matchName=parts=>Object.entries(DB.branches.options).map(([k,opts])=>opts[parts[k]]).join(' · ')
const trialLink=t=>'#runs/'+t.id
function runPage(id,a,b){
 const archive=DB.branches.records.find(t=>t.id===id)
 if(archive)return showReceipt(archive,a,b)
 if(id==='local'&&runner)return localJob(a,b)
 main.innerHTML=subtitle('计算任务',`<a href="#reviews" class="soft">${icon('GitPullRequest')} 投稿与评审</a><a href="#submit" class="primary">${icon('GitBranch')} 创建对照</a>`)+
 `<section class="panel"><div class="row"><h2>分支实验</h2><a href="${docs}submission-protocol.md">复算规范 ${out}</a></div>
 ${DB.branches.records.map(t=>`<a class="runentry" href="${trialLink(t)}"><span class="sqic">${icon('GitMerge')}</span><div><b>${esc(t.request.title)}</b><p>${esc(t.request.author)}　·　${esc(t.request.systems.join('、'))}　·　${t.runs.length} 组，${t.request.repeats} 轮</p></div>${tag(decisionLabel[t.decision.status],'amber')}${arrow}</a>`).join('')||'<p>还没有公开报告。</p>'}</section>
 <section class="panel related"><div class="row"><h2>可复算的研究</h2><a href="#research">研究项目 ${arrow}</a></div>
 ${planList().map(p=>`<a class="runentry" href="#research/${p.id}"><span class="sqic">${icon(p.access==='public'?'FileCheck2':'Folder')}</span><div><b>${esc(p.title)}</b><p>${esc(p.tags.algorithm)} · ${esc(p.tags.observable)}</p></div>${tag(p.access==='public'?'公开数据':'需本地数据')}${arrow}</a>`).join('')}</section>`
 if(runner){
  const box=document.createElement('section');box.className='panel related'
  $('main>.panel').after(box)
  box.innerHTML='<h2>本机计算</h2>'
  jobAPI('branch-list').then(rows=>{
   box.innerHTML+=rows.map(t=>`<a class="cmd" href="#runs/local/${t.id}">${esc(t.title)} ${tag(stateLabels[t.state]||'未知')}</a>`).join('')||'<p>本机尚未创建任务。</p>'
  }).catch(()=>box.insertAdjacentHTML('beforeend','<p>本机历史读取失败，请检查服务。</p>'))
 }
}
function branchAgent(req){
 return `在 xiaruizhan/physics 的 calculation 目录，使用版本 ${DB.publication.revision}。仅使用获授权的 FEFF 及审过的实现。先核对 docs/submission-protocol.md。将下列 JSON 原样保存为 request.json。\n${JSON.stringify(req,null,2)}\npython3 -B tools/branches.py plan request.json\npython3 -B tools/branches.py run request.json --out .local/branch-trial\npython3 -B tools/branches.py verify .local/branch-trial\n完整保留失败、逐轮时间、误差、峰值内存、恒定谱与组合交互。禁止修改基线或用实验逐谱拟合。核对作者与许可，未获授权不得公开或替作者提交。`
}
function launchPage(model,mat,step){
 const {presets,systems:samples,tracks,options:choices,records}=DB.branches
 const origin=records.find(t=>t.id===model)
 const derived=origin?.runs.find(t=>t.role===mat&&mat!=='base')
 let base=branchPreset(derived?.preset||model)||branchPreset(S.active)
 const key=has(changeLabel,step)?step:'response'
 const diffFor=k=>Object.keys(choices[k]).filter(x=>x!==base.components[k])
 const from=derived?{id:origin.id,role:derived.role,hash:derived.hash}:null
 const start=derived?origin.request.systems:has(systems,mat)?[mat]:samples.map(t=>t.id)
 const draft='ofp.run.2.'+[model,mat,step].join('.')
 const preset=localRead(draft,{})
 base=branchPreset(preset.base)||base
 let chosen={...preset.touched}
 if(!Object.keys(chosen).length)chosen={[key]:key==='response'&&base.components.response!=='schur'?'schur':diffFor(key)[0]}
 const caption=base=>base.title
 const title=preset.title||'对照 '+changeLabel[key]+' 的整链表现'
 main.innerHTML=subtitle('创建分支对照',`<a class="soft" href="#runs">全部计算 ${arrow}</a>`)+
 `<div class="trialCols"><form class="panel" id="trialRequest">
 <div class="row"><h2>选择起点</h2><a id="inspectParent" href="#software">查阅实现 ${out}</a></div>
 <label>父版本${options('basePreset','父版本',presets.map(v=>[v.id,caption(v)]),base.id)}</label>
 ${from?`<a class="cmd" href="${trialLink(origin)}">派生自 ${esc(origin.request.title)} · ${roleCaption[derived.role]} ${arrow}</a>`:''}
 <div id="changes"></div>
 <h2>评测条件</h2><div class="inputduo"><label>赛道${options('compareTrack','赛道',Object.entries(tracks),preset.track||'physics')}</label><label>重复计时${options('repeats','运行轮次',[['1','一轮诊断'],['3','三轮交错计算']],String(preset.repeats||3))}</label></div>
 <div class="scanchecks">${samples.map(t=>`<div><label><input type="checkbox" data-usesystem="${t.id}" ${(preset.systems||start).includes(t.id)?'checked':''}>${t.id} · ${t.element} K 边</label><details><summary>选择扫描</summary>${t.scans.map(x=>`<label><input type="checkbox" data-scanof="${t.id}" value="${x.id}" ${!preset.scans?.length||preset.scans.includes(x.id)?'checked':''}>${esc(x.station)} · ${esc(x.date)}</label>`).join('')}</details></div>`).join('')}</div>
 <h2>提出假设</h2>
 <label>标题<input id="trialTitle" required maxlength="150" value="${esc(title)}"></label>
 <textarea id="trialClaim" rows="3" aria-label="假设" maxlength="1000" required>${esc(preset.hypothesis||'固定实验能轴和评价窗口，检验误差是否下降，整链耗时是否增加。')}</textarea>
 <div class="inputduo"><label>研究者<input id="trialAuthor" required pattern="[A-Za-z0-9][A-Za-z0-9_\\-]{0,62}" maxlength="63" placeholder="GitHub 用户名" value="${esc(preset.author||(local?'xiaruizhan':''))}"></label>
 <label>执行者<input required id="trialAgent" maxlength="48" value="${esc(preset.agent||'human')}"></label></div></form>
 <aside class="panel" id="planView"><div class="row"><h2>计算计划</h2>${tag('FEFF10','light')}</div><div id="trialPlan"></div>
 <div id="planError" role="alert"></div>
 <div class="planActions">${runner?`<button class="primary" id="startBranch">${icon('Play')} 在本机运行</button>`:''}
 <button class="${runner?'soft':'primary'}" id="getBranch">${icon('Download')} 导出运行请求</button>
 <button class="soft" id="branchAgent">${icon('Copy')} 复制给 Agent</button></div>
 <p>${runner?'本机计算保存原档，投稿需另行提交 PR。':'在贡献者设备上运行。本站不接收许可证或私人样本。'}</p>
 <a href="${docs}submission-protocol.md" class="cmd">复算与投稿指南 ${out}</a></aside></div>`
 if(from)$('#basePreset').disabled=true
 function fields(){
  $('#changes').innerHTML=`<h2>更换一至两个组件</h2>${Object.keys(changeLabel).map(k=>`<div class="alter"><div><b>${changeLabel[k]}</b><span>${choices[k][base.components[k]]}</span></div>${icon('ArrowRight',16)}${options('chg_'+k,changeLabel[k],[['','保持原样'],...diffFor(k).map(i=>[i,choices[k][i]])],chosen[k]||'')}</div>`).join('')}`
 }
 fields()
 const form=$('#trialRequest')
 $('#basePreset').onchange=e=>{base=branchPreset(e.target.value);chosen={};fields()}
 function update(){
  const track=$('#compareTrack').value
  $('#inspectParent').href='#software/'+stageProcess[key]+'/'+base.id+'/'+(has(systems,mat)?mat:S.material)
  chosen=Object.fromEntries(Object.keys(changeLabel).map(k=>[k,$('#chg_'+k).value]).filter(([k,v])=>v!==''))
  const changes=Object.entries(chosen).map(([k,v])=>({[k]:v}))
  const selected=$$('[data-usesystem]:checked').map(t=>t.dataset.usesystem)
  $$('[data-scanof]').forEach(el=>el.disabled=!selected.includes(el.dataset.scanof))
  const use=$$('[data-scanof]:checked:not(:disabled)')
  const subset=use.length!==$$('[data-scanof]:not(:disabled)').length
  const req={title:$('#trialTitle').value.trim(),hypothesis:$('#trialClaim').value.trim().replace(/\s+/g,' '),base:base.id,changes,systems:selected,scans:subset?use.map(el=>el.value):[],track,repeats:+$('#repeats').value,author:$('#trialAuthor').value.trim(),agent:$('#trialAgent').value.trim(),...(from?{parent:from}:{})}
  const error=!changes.length||changes.length>2?'需要一至两个改动。':!selected.length||selected.some(s=>!use.some(el=>el.dataset.scanof===s))?'每个所选体系至少需要一条扫描。':track!=='physics'&&(chosen.hole||chosen.potential)?'当前赛道固定物理条件。':track==='implementation'&&[chosen.response,base.components.response].includes('schur')?'同解法赛道不能更换 Schur 算法。':''
  const groups=[{},...changes,...(changes.length===2?[chosen]:[])]
  $('#trialPlan').innerHTML=`<div class="flowarms">${groups.map((p,i)=>`<div><b>${Object.values(roleCaption)[i]}</b><span>${esc(matchName({...base.components,...p}))}</span></div>`).join('')}</div>
  <div class="ruleBlock">${selected.join('、')||'请选择材料'} · μ(E) · ${use.length} 条扫描<p>${groups.length*selected.length*req.repeats} 次整链 ${subset||selected.length<samples.length||req.repeats<3?'· 仅作诊断':'· 完整开发对照'}</p></div>`
  $('#planError').textContent=error
  $$('.planActions button').forEach(t=>t.disabled=!!error)
  try{localStorage.setItem(draft,JSON.stringify({...req,touched:chosen}))}catch{}
  return req
 }
 function take(){
  const req=update()
  if(!form.reportValidity())return
  if($('#planError').textContent)return
  if([req.agent,req.hypothesis,req.title].some(x=>!x||/[<>]|file:\/\/|\/Users\/|\/home\//i.test(x))){$('#planError').textContent='请填写可公开内容，移除路径和尖括号。';return}
  return req
 }
 form.oninput=()=>update()
 form.onchange=()=>update()
 form.onsubmit=e=>e.preventDefault()
 $('#getBranch').onclick=()=>{const r=take();if(r)save(r,'request')}
 $('#branchAgent').onclick=()=>{const r=take();if(r)copyToAgent(branchAgent(r))}
 if(runner)$('#startBranch').onclick=async()=>{
  const request=take();if(!request)return
  const button=$('#startBranch')
  button.disabled=true
  try{await jobAPI('branch-plan',request);if(!button.isConnected)return
   const row=await jobAPI('branch-start',request);if(button.isConnected)location.hash='#runs/local/'+row.id
  }catch(e){button.disabled=false;$('#planError').textContent=e.message}
 }
 update()
}
function localJob(id){
 main.innerHTML=subtitle('本机计算','<a class="soft" href="#runs">返回任务</a>')+'<section class="panel" id="jobStatus" role="status">正在读取…</section>'
 const el=$('#jobStatus')
 async function refresh(){
  if(!el.isConnected)return
  try{
   const t=await jobAPI('branch-get',{id})
   if(!el.isConnected)return
   if(t.state==='done')return showReceipt(t.report,'all','ab',t)
   const g=t.progress
   el.innerHTML=`<div class="row"><h2>${esc(t.title)}</h2>${tag(stateLabels[t.state])}</div>
   <p>${esc(g.system)} ${roleCaption[g.role]||''}　${esc(g.stage)}　${g.completed} / ${g.total}</p>${lane(g.completed,g.total)}
   ${t.error?`<p>${esc(t.error)}</p>`:''}`
   if(['running','queued'].includes(t.state)){
    el.insertAdjacentHTML('beforeend','<button id="stopBranch">取消计算</button>')
    $('#stopBranch').onclick=async()=>{await jobAPI('branch-cancel',{id});msg('已请求取消')}
    setTimeout(refresh,1200)
   }else el.insertAdjacentHTML('beforeend',`<a class="cmd" href="#submit/${t.request.base}">重新配置 ${arrow}</a>`)
  }catch(e){if(el.isConnected)el.textContent=e.message}
 }
 refresh()
}
function showReceipt(r,scope,role,job){
 const {runs,request:q,decision:d}=r
 const where=q.systems.includes(scope)?scope:'all',sample=where==='all'?q.systems[0]:where
 const active=runs.find(t=>t.role===role)||runs.at(-1)
 const z=active.stats[where],base=runs[0].stats[where]
 const file='branching/records/'+r.id+'.json',registered=DB.branches.records.some(t=>t.id===r.id)
 if(!job)history.replaceState(null,'','#runs/'+r.id+'/'+where+'/'+active.role)
 const compare=(k,v)=>relativeDelta(z[k],base[k])
 const link='#submit/'+(registered&&active.role!=='base'?r.id+'/'+active.role:active.preset+'/'+where)
 main.innerHTML=subtitle(esc(q.title),`<button class="soft" id="getReceipt">${icon('Download')} 报告</button><a class="primary" href="${link}">${icon('GitBranch')} 继续分支</a>`)+
 `<div class="row runcontext"><div class="tools">${registered?`<a href="#researchers/${q.author}">${esc(q.author)}</a>`:esc(q.author)} · ${esc(q.agent)}　${q.repeats} 轮　${r.trials.length} 次整链</div>
 ${segments('reportScope',[['all','材料等权'],...q.systems.map(k=>[k,k])],where)}</div>
 <div class="callout warn">${icon('CircleAlert')}<b>${decisionLabel[d.status]}</b> ${esc(d.reasons[0]||'尚待复核')}<a href="#checks">验收详情 ↓</a></div>
 <section class="panel"><h2>对照与组合</h2><p>${esc(q.hypothesis)}</p>
 <div class="arms">${runs.map(t=>`<button data-arm="${t.role}" aria-pressed="${active===t}"><b>${roleCaption[t.role]}</b><span>${esc(t.title)}</span><strong>${fmt(t.stats[where].error,6)} <small>MAE</small></strong>${fmt(t.stats[where].seconds,3)} s　${fmt(t.stats[where].memoryMiB,1)} MiB</button>`).join('')}</div>
 ${r.interaction?`<details><summary>组合交互量</summary><p>组合 − 改动一 − 改动二 + 基线。MAE ${fmt(r.interaction[where].error,8)}，耗时 ${fmt(r.interaction[where].seconds,3)} s，内存 ${fmt(r.interaction[where].memoryMiB,2)} MiB。四组交错计时不足以确定交互显著性。</p></details>`:''}</section>
 <div class="sampleCols related"><section class="panel"><div class="row"><h2>${sample} · 谱形</h2>${tag(roleCaption[active.role],'light')}</div>${plotFrame()}<p>标称 K 边后能量 (eV) · 窗均值归一</p></section>
 <section class="panel"><div class="row"><h2>相对基线</h2>${tag(where==='all'?'材料等权':sample)}</div>
 ${[['谱形 MAE','error'],['耗时','seconds'],['峰值内存','memoryMiB'],['重心误差','centroidError']].map(([title,k])=>`<div class="obrow"><span>${title}</span><span>${fmt(z[k],k==='error'?6:3)}</span><b>${compare(k)}</b></div>`).join('')}
 <h3>逐轮耗时</h3>${z.trials.map((t,i)=>`<div class="trialline">第 ${i+1} 轮${lane(t.seconds,Math.max(...z.trials.map(x=>x.seconds)))}${fmt(t.seconds,3)} s</div>`).join('')}
 <details><summary>逐条扫描误差</summary>${Object.entries(active.stats[sample].scanErrors).map(([k,n])=>`<div class="obrow">${esc(systems[sample].scans.find(t=>t.id===k).station)}<b>${fmt(n,6)}</b></div>`).join('')}</details></section></div>
 <section id="checks" class="panel related"><div class="row"><h2>验收详情</h2><a href="${docs}submission-protocol.md">验收方法 ${out}</a></div><div class="checkGrid">
 ${Object.entries(d.checks).map(([k,ok])=>{const missing=(k==='reference'&&runs.some(t=>q.systems.some(s=>t.stats[s].anchorDelta===null)))||(k==='kernels'&&!r.pairs.some(p=>p.fixedPhysics))||(k==='repeats'&&q.repeats<2);return `<div>${icon(ok?'CircleCheck':'CircleAlert')}${({repeats:'重复谱一致',reference:'历史数值一致',kernels:'求解器一致性',control:'胜过恒定谱',complete:'完整样本',reviewedBinaries:'程序版本',noFlags:'无浮点警告'})[k]||esc(k)}${tag(!ok?'未通过':missing?'证据不全':'通过',ok&&!missing?'green':'amber')}</div>`}).join('')}</div>
 ${d.reasons.map(s=>`<p>${esc(s)}</p>`).join('')}
 <div class="tools footactions">${registered?`<a class="soft" href="${sourceFile(file)}">原始提交 ${out}</a>${revisionLink(file)}<button id="verifyCmd" class="plain">复算命令 ${icon('Copy')}</button>`:''}${DB.contributions.items.filter(t=>t.kind==='result'&&t.details.evidence.path===file&&t.details.selector===active.role).map(t=>`<a class="primary" href="${entryLink(t)}">复验这项结果 ${arrow}</a>`).join('')}<a href="#reviews" class="plain">评审与代码 ${arrow}</a></div>
 ${job?`<a href="/api/xas/branch-archive/${job.id}">本机私有原档</a><button id="toOutbox">核对原档并生成投稿包</button><span id="outbox"></span>`:''}</section>`
 $('a[href="#checks"]').onclick=e=>{e.preventDefault();$('#checks').scrollIntoView({behavior:'smooth'})}
 const redraw=(s,r0)=>showReceipt(r,s,r0,job)
 bind('reportScope',k=>redraw(k,active.role));bind('arm',k=>redraw(where,k))
 const observed=systems[sample].scans.filter(t=>has(active.stats[sample].scanErrors,t.id))
 draw=()=>plot([[roleCaption[active.role],active.stats[sample].mu],...(active!==runs[0]?[['基线',runs[0].stats[sample].mu]]:[]),['实验',average(observed.map(t=>t.mu))]])
 draw()
 $('#getReceipt').onclick=()=>save(r,r.id)
 if(registered)$('#verifyCmd').onclick=()=>copyToAgent(`在 calculation 下复核 ${file}，运行 python3 -B tools/branches.py verify ${file} 。这是已有证据重放。检查各组全程与失败，不覆盖原数据。`)
 if(job)$('#toOutbox').onclick=async()=>{
  try{
   await jobAPI('branch-submit',{id:job.id,author:q.author})
   $('#outbox').innerHTML=`<a href="/api/xas/branch-outbox/${job.id}">下载复算包</a> · 尚未提交 GitHub`
  }catch(e){$('#outbox').textContent=e.message}
 }
}

const categoryName={system:'材料',observable:'物理量',method:'方法',architecture:'架构',component:'组件',task:'题目',implementation:'实现',result:'评测',review:'复验'}
const entryById=id=>DB.contributions.items.find(x=>x.id===id)
const entryLink=x=>'#reviews/item/'+(typeof x==='string'?x:x.id)
const reviewNav=[['results','评测与复验'],['registry','算法与数据'],['register','题目与方法'],['design','设计架构'],['prepare','投稿代码'],['measure','提交结果'],['pulls','拉取请求']]
function reviewHub(view,id,choice){
 const c=DB.contributions
 const item=view==='item'?entryById(id):null
 if(view==='item'&&!item){main.innerHTML=subtitle('找不到这份贡献')+'<a href="#reviews/registry">返回登记目录 →</a>';return}
 const page=item?'registry':reviewNav.some(t=>t[0]===view)?view:'results'
 main.innerHTML=subtitle('投稿与评审',`<a class="soft" href="${docs}contributions.md">投稿指南 ${out}</a><a class="primary" href="#reviews/prepare">${icon('Plus')} 提交代码</a>`)+
 `<div class="subnav">${reviewNav.map(([k,t])=>`<a href="#reviews/${k}" class="${k===page?'selected':''}">${t}</a>`).join('')}</div><div id="reviewDesk"></div>`
 const pane=$('#reviewDesk')
 if(item)return itemPage(item,pane,choice)
 if(page==='prepare')return preparePR(id,pane)
 if(page==='register')return registerObject(id,pane)
 if(page==='design')return designContract(id,pane)
 if(page==='measure')return measurePR(id,pane,choice)
 if(page==='pulls')return pullDesk(pane)
 if(page==='registry'){
  pane.innerHTML=`<section class="panel"><div class="row"><div class="finder">${icon('Search')}<input type="search" id="sourceQuery" aria-label="检索贡献" placeholder="标题、作者、语言、材料"></div>${options('objectType','贡献类型',[['','全部类型'],...Object.entries(categoryName)],id||'')}</div>
  <div id="objectList"></div></section>`
  const list=()=>{
   const category=$('#objectType').value,term=cleanName($('#sourceQuery').value)
   history.replaceState(null,'','#reviews/registry/'+category)
   $('#objectList').innerHTML=c.items.filter(t=>(!category||t.kind===category)&&cleanName([t.author,t.title,t.tags.systems.join(' '),t.summary,...t.source.map(f=>f.language)].join(' ')).includes(term)).map(rowItem).join('')||'<p>未找到符合条件的贡献。</p>'
  }
  $('#objectType').onchange=$('#sourceQuery').oninput=list;list();return
 }
 pane.innerHTML=`<section class="panel"><div class="row"><h2>可复核的结果</h2><a href="#runs">整链记录 ${arrow}</a></div>
 <div class="scroll"><table class="clean auditlist"><thead><tr><th>贡献</th><th>任务</th><th>MAE</th><th>时间 / s</th><th>内存 / MiB</th><th>评测</th></tr></thead>
 <tbody>${c.results.map(t=>`<tr data-resultpick="${t.id}"><td><a href="${entryLink(t)}">${esc(t.title)}</a></td><td>${esc(entryById(t.task).title)}</td>${Object.entries(t.metrics).map(([k,v])=>`<td>${v===null?'—':fmt(v,k==='mae'?6:3)}</td>`).join('')}<td>${tag(t.status==='replayed'?'分数已重算':'仅登记证据','light')}</td></tr>`).join('')}</tbody></table></div>
 <p>按同一版本的实验条件比较。自报计时与不同硬件批次不做速度排名。独立复核单独登记。</p><a class="cmd" href="#overview/compare">按任务和材料对比 ${arrow}</a></section>
 <section class="panel related"><div class="row"><h2>兼容性与回归</h2>${options('matchFocus','筛选任务或实现',[['','全部组合'],...c.items.filter(t=>['task','implementation'].includes(t.kind)).map(t=>[t.id,t.title])],'')}</div><div id="matchRows"></div></section>
 <section class="panel related"><div class="row"><h2>复验记录</h2><a href="${repo}/pulls">GitHub 评审 ${out}</a></div>
 ${c.reviews.length?c.reviews.map(t=>`<a class="cmd" href="${entryLink(t)}">${esc(t.reviewer)} · ${esc(entryById(t.result).title)} ${tag(roleName[t.role]+' · '+verdictName[t.verdict])} ${t.authenticated?'已核身份':'未核身份'} ${out}</a>`).join(''):'<p>尚无独立复验。可从上表打开一份结果，取得版本与复算指令并提交复核证据。</p>'}</section>`
 bind('resultpick',key=>location.hash=entryLink(key))
 const match=()=>{
  const f=$('#matchFocus').value
  $('#matchRows').innerHTML=[...c.matches,...c.incompatible].filter(t=>!f||[t.task,t.implementation].includes(f)).map(t=>{
   const task=entryById(t.task),imp=entryById(t.implementation)
   const res=c.results.filter(y=>y.task===t.task&&y.implementation===t.implementation)
   return `<div class="transfer"><a href="${entryLink(task)}">${esc(task.title)}</a>${icon('Cable')}<a href="${entryLink(imp)}">${esc(imp.title)}</a>
   ${t.reasons?tag('不兼容 · '+t.reasons.map(k=>({algorithm:'算法',systems:'材料',observable:'观测',inputs:'输入',outputs:'输出',conditions:'条件'})[k]).join('、'),'amber'):res.length?`<a href="${entryLink(res.at(-1))}">查看结果 ${arrow}</a>`:tag('等待外部测量')}</div>`
  }).join('')||'<p>没有匹配的任务。</p>'
 }
 $('#matchFocus').onchange=match;match()
}
const roleName={code:'代码',experiment:'实验',mathematics:'数学',physics:'物理',performance:'性能',reproduction:'复算'}
const verdictName={support:'支持',reject:'驳回',inconclusive:'证据不足'}
const rowValue=(a,b,c)=>`<div class="obrow"><b>${esc(a)}</b><span>${esc(b)}</span><span>${esc(c)}</span></div>`
const rowItem=t=>`<a class="runentry" href="${entryLink(t)}"><span class="sqic">${icon(t.source.length?'Code2':t.kind==='task'?'ClipboardCheck':'Layers')}</span><div><b>${esc(t.title)}</b><p>${esc([t.author,...new Set(t.source.map(x=>x.language)),t.tags.systems.join('、'),t.tags.observable].join(' · '))}</p></div>${tag(categoryName[t.kind])}${arrow}</a>`
function itemPage(t,pane,stage){
 const c=DB.contributions,details=t.details
 const result=c.results.find(x=>x.id===t.id)
 const path='contributions/'+t.id+'/manifest.json'
 const links=entry=>{
  const ids=new Set(entry.parents.map(x=>x.id))
  const walk=x=>{if(!x||typeof x!=='object')return;if(x.id&&x.sha256)ids.add(x.id);else Object.values(x).forEach(walk)}
  walk(entry.details);return ids
 }
 const related=c.items.filter(x=>x!==t&&(links(t).has(x.id)||links(x).has(t.id)||c.matches.some(m=>[m.implementation,m.task].includes(x.id)&&[m.implementation,m.task].includes(t.id))))
 const contract=k=>t.contract[k].map(x=>rowValue(x.quantity,x.unit,x.shape)).join('')
 const measured=result?.status==='replayed',comp=result?.comparison
 const checks=DB.checks[t.id]
 const target=details.evidence?.path.match(/^branching\/records\/(branch-[0-9a-f]+)\.json$/)
 const bench=entryById(details.task?.id)
 const task=t.kind==='task'?t:bench
 const explain={test:'核验',build:'构建方法',failure:'失效条件',definition:'定义',prediction:'预期',equation:'方程',protocol:'协议',rationale:'复验意见'}
 const metadata=Object.entries(details).filter(([k,v])=>explain[k]&&typeof v==='string').map(([k,v])=>`<h3>${explain[k]}</h3><p>${esc(v)}</p>`).join('')
 const agent=`使用 xiaruizhan/physics 版本 ${DB.publication.revision}，进入 calculation。取得 ${path}，按 contributions.json 核对语义摘要 ${t.sha256}。\npython3 -B tools/contributions.py check ${t.id}\n${task?'python3 -B tools/contributions.py match '+task.id+'\n':''}${target?'python3 -B tools/branches.py verify '+target[0]+'\n':''}从已存证据独立重放轻量评分，不运行陌生代码。检查单位、输入、来源、父版本、样品覆盖和性能条件。报告退化和不能判断的部分。独立审查应使用另一份证据，禁止把本次重放标作第三方实测。`
 pane.innerHTML=`${details.graph?'<section id="contractView" class="panel"></section>':''}<div class="trialCols"><div><section class="panel entrybox">
 <div class="row"><h2>${esc(t.title)}</h2>${tag(categoryName[t.kind]+' · v'+t.version,'light')}</div>
 <p>${esc(t.summary)}</p>
 <div class="tools">${t.tags.systems.map(k=>`<a class="pill" href="${formulaURL(k)}">${esc(k)}</a>`).join('')}${tag(t.tags.observable)}${tag(t.tags.algorithm==='*'?'开放方法':entryById(details.implementation?.id)?.title||t.title)}</div>
 ${result?`<div class="statswell">${[['mae','MAE'],['seconds','秒'],['memoryMiB','MiB']].map(([k,v])=>`<div>${v}<b>${measured?fmt(result.metrics[k],k==='mae'?6:3):'—'}</b></div>`).join('')}</div>
 <p>${result.timingStatus==='reported'?'计算资源由提交人自报。':result.timingStatus==='archived'?'同批原始计时已归档。':'计时未经核实。'} 尚无科学准入。</p>
 ${comp?`<h3>相对 <a href="${entryLink(comp.baseline)}">${esc(entryById(comp.baseline).title)}</a></h3>
 <p>${comp.comparable?(result.timingStatus==='reported'?'自报环境相同，计时仍待复测。':'同一条件的变化，不表示差异显著。'):'计时条件不同或证据不足，不能比较性能。'}</p>
 ${Object.entries(comp.bySystem||{}).map(([s,y])=>rowValue(s,'Δ MAE '+y.mae.toExponential(2),comp.comparable?'Δ 耗时 '+(Math.abs(y.seconds)<.001?fmt(y.seconds*1000)+' ms':fmt(y.seconds)+' s'):'—')).join('')}`:''}
 ${target?`<a class="cmd" href="#runs/${target[1]}/all/${details.selector}">查看整链、失败和原始证据 ${arrow}</a>`:''}
 <div class="callout warn"><b>${esc(checks.label)}</b> 独立复核 ${checks.reviewed} / ${checks.required} 项</div>
 <details id="pendingReasons"><summary>尚缺哪些验收证据</summary><p>${checks.missingReviews.map(x=>roleName[x]).join('、')}</p>${checks.reasons.map(t=>`<p>${esc(t)}</p>`).join('')}<a href="${docs}adjudication.md">独立裁决规则 ${out}</a></details>
 <button id="reviewAction" class="primary">准备独立复验 ${arrow}</button>`:''}
 ${metadata}
 ${t.source.length?`<h3>实现源码</h3>${t.source.map(x=>`<a class="cmd" href="${sourceFile(x.path)}">${icon('Code2')} ${esc(x.path)}<span>${esc(x.language)} ${out}</span></a>`).join('')}`:''}
 <h3>输入</h3>${contract('inputs')}<h3>输出</h3>${contract('outputs')}
 <details><summary>完整评测条件与授权</summary><p>${esc(Object.values(t.contract.conditions).join(' · '))}</p><p>${esc(t.license)}</p></details>
 </section>
 <section class="panel related"><h2>关联贡献</h2>${related.map(rowItem).join('')||'<p>还没有直接依赖。</p>'}</section></div>
 <aside class="panel entrybox"><div class="row"><h2>作者与版本</h2>${revisionLink(path)}</div>
 <a class="byAuthor" href="#researchers/${t.author}/all">${personIcon(t.author)}<span>执行者 · ${esc(t.agent)}<b>${esc(t.author)}</b></span>${arrow}</a>
 <a class="cmd" href="${sourceFile(path)}">查看版本清单 ${out}</a>
 <button class="plain" id="prByRevision">查找来源 PR ${icon('GitPullRequest')}</button><div id="sourceRequests" aria-live="polite"></div>
 ${task?`<a class="cmd" href="${sourceFile(task.details.reference.path)}">参考数据 ${out}</a>`:''}
 <div class="planActions"><button class="soft" id="handoffCode">${icon('Copy')} 复制给 Agent</button>
 <button class="soft" id="downloadCode">${icon('Download')} 下载版本说明</button>
 ${['component','architecture','implementation'].includes(t.kind)?`<a class="primary" href="#reviews/prepare/${t.id}">${icon('GitBranch')} 从此版本贡献</a>`:''}
 ${['task','method'].includes(t.kind)?`<a class="soft" href="#reviews/register/${t.id}">登记新任务或方法 ${arrow}</a>`:''}
 ${['architecture','task'].includes(t.kind)?`<a class="soft" href="#reviews/design/${t.id}">设计新架构 ${arrow}</a>`:''}
 ${task||t.kind==='implementation'?`<a class="primary" href="#reviews/measure/${task?.id||t.id}${result?'/'+result.implementation:''}">下载任务与提交结果 ${arrow}</a>`:''}
 ${task?`<a class="soft" href="#overview/compare/${task.id}">同题对比 ${arrow}</a>`:''}</div>
 <details><summary>重放与验收</summary><pre>${esc(agent)}</pre></details></aside></div>`
 if(details.graph)mountContractGraph($('#contractView'),t,stage)
 $('#handoffCode').onclick=()=>copyToAgent(agent)
 $('#downloadCode').onclick=()=>save({revision:DB.publication.revision,entry:t,dependencies:related.map(x=>[x.id,x.sha256]),agent},t.id+'-receipt')
 $('#prByRevision').onclick=()=>pullsForRevision(path,$('#sourceRequests'))
 if(result)$('#reviewAction').onclick=()=>reviewForm(t)
}
async function pullDesk(pane){
 pane.innerHTML=`<section class="panel entrybox"><div class="row"><h2>GitHub 拉取请求</h2><a class="soft" href="${repo}/compare">发起 PR ${out}</a></div>
 <p>投稿进入 PR 后可查看检查、讨论与修订。合入仅代表仓库已接收。</p><div id="requestsList" role="status">正在读取公开记录…</div>
 <div class="tools footactions"><a href="${repo}/pulls">查看仓库 ${out}</a><a href="${repo}/actions">查看 CI ${out}</a></div></section>`
 try{
  const response=await fetch('https://api.github.com/repos/xiaruizhan/physics/pulls?state=all&per_page=30',{signal:AbortSignal.timeout(7000),credentials:'omit'})
  if(!response.ok)throw Error()
  const requests=await response.json()
  pane.querySelector('#requestsList').innerHTML=requests.filter(x=>Number.isInteger(x.number)).map(x=>`<a class="cmd" href="${repo}/pull/${x.number}"><span>#${x.number}　${esc(x.title)}</span>${tag(x.merged_at?'已合入':x.state==='closed'?'已关闭':x.draft?'草稿':'评审中')}</a>`).join('')||'<p>尚无公开拉取请求。</p>'
 }catch{pane.querySelector('#requestsList').textContent='暂时无法加载列表，使用下方仓库链接查看。'}
}
function preparePR(id,pane){
 const items=DB.contributions.items.filter(t=>['implementation','component','architecture'].includes(t.kind))
 const target=items.find(t=>t.id===id)||(!id&&(items.find(t=>t.id==='schur-projector')||items.find(t=>t.kind==='component')||items[0]))
 if(!target){pane.innerHTML='<p>未找到可派生的组件、架构或实现。</p><a href="#reviews/registry">选择已登记的版本 →</a>';return}
 pane.innerHTML=`<div class="trialCols"><section class="panel entrybox"><h2>提交完整的源码贡献</h2><p>选择可公开的源文件，在浏览器内打包。也可以复制命令，在仓库副本中操作。</p>
 <form id="recipe"><label>继承的实现或架构${options('templateCode','继承的实现或架构',items.map(t=>[t.id,t.title]),target?.id)}</label>
 <div class="inputduo"><label>GitHub 用户名<input id="ownerCode" required maxlength="60" placeholder="你的账号"></label><label>新版本标识<input id="newCode" maxlength="60" placeholder="my-solver" required></label></div>
 <div class="inputduo"><label>语言<input id="langCode" value="Rust" maxlength="50" required></label><label>入口文件<input id="fileCode" value="solver.rs" maxlength="90" required></label></div>
 <label>使用条款<input required maxlength="180" id="rightsCode" placeholder="填写你有权使用的许可证"></label>
 <label>贡献标题<input required maxlength="150" id="titleCode"></label>
 <label>方法、改动与验证说明<textarea required id="summaryCode" maxlength="1000" rows="3"></textarea></label>
 <label id="buildLabel">构建方法<input id="buildCode" maxlength="400"></label>
 <p id="recipeError" role="alert"></p><button type="submit" class="primary">${icon('Terminal')} 生成投稿步骤</button></form>
 </section><aside class="panel entrybox"><h2>贡献流程</h2>
 <div class="flowarms"><div><b>建立版本</b><span>复制模板、绑定父版和来源文件</span></div><div><b>契约检查</b><span>匹配任务，核对三维标签与依赖</span></div><div><b>提交 PR</b><span>源码和可公开证据进入版本管理</span></div><div><b>CI 与复验</b><span>查看失败、修订和独立审查记录</span></div></div>
 <a class="cmd" href="#reviews/measure">提交外部测量结果 ${arrow}</a><a class="cmd" href="#reviews/design">设计新架构 ${arrow}</a><a class="cmd" href="#reviews/register">提交新题目或方法 ${arrow}</a><a href="${docs}contributions.md" class="cmd">阅读数据契约 ${out}</a><a class="cmd" href="#reviews/pulls">查看 PR ${arrow}</a></aside></div>`
 const change=()=>{const hide=entryById($('#templateCode').value).kind==='component';$('#buildLabel').hidden=hide;$('#buildCode').required=!hide}
 $('#templateCode').onchange=change;change()
 $('#recipe').onsubmit=e=>{
  e.preventDefault()
  const [k,user,version,lang,file,rights,title,summary,build]=['template','owner','new','lang','file','rights','title','summary','build'].map(x=>$('#'+x+'Code').value.trim())
  if(!/^[A-Za-z0-9][A-Za-z0-9_-]{0,59}$/.test(user)||!/^[a-z0-9][a-z0-9-]*$/.test(version)||entryById(version)||!/^[A-Za-z0-9_][A-Za-z0-9_.-]*$/.test(file)||[rights,title,summary,lang,build].some(x=>/[<>\n\r]|\/Users\/|\/home\//.test(x))){$('#recipeError').textContent='请核对账号、唯一的小写版本标识、单一文件名和可公开说明。';return}
  const quote=x=>"'"+x.replaceAll("'","'\\''")+"'"
  const recipe=`git switch -c contribution/${version}
python3 -B tools/contributions.py init ${version} --template ${k} --source ${quote(file)} --author ${user} --language ${quote(lang)} --title ${quote(title)} --summary ${quote(summary)} --license ${quote(rights)}${build?' --build '+quote(build):''}
python3 -B tools/contributions.py check ${version}
${entryById(k).kind==='component'?'':'python3 -B tools/contributions.py match '+version+'\n'}python3 -B tools/contributions.py pack ${version} --out ${version}.zip
python3 -B tools/contributions.py verify ${version}.zip
git add -- contributions/${version}
git diff --cached --stat`
  pop('在仓库副本中准备 PR',`<p>基于 ${esc(entryById(k).title)}。在 calculation 目录放入可公开的 ${esc(file)}，核对使用条款和源代码后执行。</p>
  <pre id="recipeCode">${esc(recipe)}</pre><p>核对暂存内容，提交并推送到自己的分支。当前网页没有上传任何文件。</p>
  <div class="tools"><button class="primary" id="copyRecipe">复制命令</button><a class="soft" href="${repo}/compare/main...${user}:contribution/${version}?expand=1">对比并创建 PR ${out}</a></div>`)
  $('#copyRecipe').onclick=()=>copyToAgent(recipe)
 }
 bindSourcePack()
}


function reviewForm(item){
 const key='review-'+item.id.slice(0,33)+'-'+Date.now().toString(36)
 pop('提交独立复验',`<form id="attest"><p>${esc(item.title)} · 复核方需提供另一份可公开的证据。</p>
 <div class="inputduo"><label>复核人<input required maxlength="63" id="witness" placeholder="GitHub 账号"></label><label>复核角色${options('wRole','复核角色',[['reproduction','复算'],['code','代码'],['mathematics','数学'],['physics','物理'],['experiment','实验'],['performance','性能']],'reproduction')}</label></div>
 <label>复核意见${options('verdict','复核意见',[['inconclusive','证据不足'],['reject','驳回'],['support','支持']],'inconclusive')}</label>
 <label>理由<textarea required id="rationale" rows="3" maxlength="1450"></textarea></label>
 <label>独立证据文件 · 仅在浏览器内计算摘要<input id="wFile" type="file" required accept=".json"></label>
 <label>证据授权<input required id="wRights" maxlength="200"></label><p id="wError" role="alert"></p>
 <button type="submit" class="primary">生成复验清单</button></form>`)
 $('#attest').onsubmit=async e=>{
  e.preventDefault()
  const user=$('#witness').value.trim(),role=$('#wRole').value,file=$('#wFile').files[0]
  const verdict=$('#verdict').value,rationale=$('#rationale').value.trim(),license=$('#wRights').value.trim()
  try{
   if(!/^[A-Za-z0-9][A-Za-z0-9_-]{0,62}$/.test(user))throw Error('请填写可公开的账号。')
   const impl=entryById(item.details.implementation.id)
   const interest=[item,impl,entryById(impl.details.architecture.id),entryById(item.details.task.id),...Object.values(impl.details.bindings).map(v=>entryById(v.id))]
   if(interest.some(t=>Object.keys(t.roles).some(k=>k.toLowerCase()===user.toLowerCase())))throw Error('存在利益冲突。需要独立于任务、实现和结果的复验人。')
   if(!license||!rationale||/[<>]|\/Users\/|\/home\//.test(rationale+license))throw Error('请填写不含私人路径或尖括号的公开理由和授权。')
   if(!file||file.size<2||file.size>2000000||!file.name.endsWith('.json'))throw Error('请选择 2 MB 以内的 JSON。')
   const bytes=await file.arrayBuffer()
   const evidence=JSON.parse(new TextDecoder().decode(bytes))
   if(!evidence||typeof evidence!=='object'||!Object.keys(evidence).length)throw Error('不接受空证据。')
   const sha256=[...new Uint8Array(await crypto.subtle.digest('SHA-256',bytes))].map(x=>x.toString(16).padStart(2,'0')).join('')
   if(sha256===item.details.evidence.sha256)throw Error('请提交独立复算证据，不能复用待审报告。')
   const base='contributions/'+key
   const payload={schema:DB.contributions.schema,id:key,version:1,kind:'review',title:'复核 '+item.title.slice(0,220),author:user,agent:'human',roles:{[user]:['reviewer']},license,summary:rationale,tags:item.tags,contract:item.contract,source:[],parents:[],details:{result:{id:item.id,sha256:item.sha256},role,verdict,rationale,evidence:{path:base+'/evidence/check.json',sha256},attestation:null}}
   if(!$('#attest'))return
   await saveContributionZip(payload,{[payload.details.evidence.path]:new Uint8Array(bytes)})
   readyToReview(key,user,'复验')
  }catch(error){if($('#wError'))$('#wError').textContent=error.message}
 }
}

async function pullsForRevision(path,el){
 const hash=DB.publication.history[path]
 if(!hash){el.textContent='当前副本未登记提交历史。';return}
 el.textContent='正在查找公开拉取请求…'
 const links=`<a class="cmd" href="${repo}/commit/${hash}">查看这次代码提交 ${out}</a>`
 try{
  const res=await fetch('https://api.github.com/repos/xiaruizhan/physics/commits/'+hash+'/pulls',{signal:AbortSignal.timeout(6000),credentials:'omit'})
  if(!res.ok)throw Error()
  const requests=await res.json()
  el.innerHTML=requests.length?requests.filter(t=>Number.isInteger(t.number)).map(t=>`<a class="cmd" href="${repo}/pull/${t.number}">#${t.number} · ${esc(t.title)} ${out}</a><a class="cmd" href="${repo}/pull/${t.number}/checks">检查与修订 ${out}</a>`).join(''):'<p>未找到关联请求。</p>'+links
 }catch{el.innerHTML='<p>公开接口暂不可用。</p>'+links}
}
