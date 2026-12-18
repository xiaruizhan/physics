'use strict'
/* A form is emitted by the evaluator for an exact task-implementation pair. */
function readyToReview(key,user,kind){
 const branch='contribution/'+key
 pop(kind+'包已生成',`<p>文件留在此浏览器。把 ZIP 放到仓库副本的 calculation 目录。核对内容和授权后，在自己的分支验证、解压并暂存本次贡献。</p>
 <pre id="verifyCode">python3 -B tools/contributions.py verify ${key}.zip
git switch -c ${branch}
python3 -m zipfile -e ${key}.zip .
python3 -B tools/contributions.py check ${key}
git add -- contributions/${key}
git diff --cached --stat</pre>
 <p>提交并推送该分支到自己的 fork 后打开下方链接。GitHub 建立拉取请求后才有投稿记录。合入与独立复核分别登记。</p>
 <div class="tools"><button id="copyVerify" class="primary">复制命令</button><a class="soft" href="${repo}/compare/main...${user}:${branch}?expand=1">打开 PR 对比 ${out}</a><a href="#reviews/pulls" id="seeReviews">跟踪评审 ${arrow}</a></div>`)
 $('#copyVerify').onclick=()=>copyToAgent($('#verifyCode').textContent)
 $('#seeReviews').onclick=()=>modal.close()
}
const publicString=x=>typeof x==='string'&&x.trim()&&x.length<=250&&!/[<>\x00-\x1f]|\/Users\/|\/home\/|file:\/\/|[a-zA-Z]:\\/.test(x)
function evidencePreview(template,task,data){
 const valid=(ok,why)=>{if(!ok)throw Error(why)}
 const fields=(a,b)=>a&&typeof a==='object'&&!Array.isArray(a)&&Object.keys(a).sort().join('\0')===Object.keys(b).sort().join('\0')
 valid(fields(data,template),'请使用当前任务提供的 JSON 模板。')
 for(const k of ['task','implementation','inputs']){
  valid(fields(data[k],template[k])&&Object.entries(template[k]).every(([name,v])=>data[k][name]===v),'任务、实现或输入版本有变化，请重新核对。')
 }
 const {environment:env,trials}=data
 valid(fields(env,template.environment)&&['hardware','platform','batch'].every(k=>publicString(env[k]))&&Number.isSafeInteger(env.threads)&&env.threads>0,'填写平台、硬件、线程数和运行批次。')
 valid(Array.isArray(trials)&&trials.length===template.trials.length,'运行次数不符。')
 const systems=task.tags.systems,xas=task.details.evaluator==='xas-k/1'
 const costs=[],peaks=[],errors=[]
 const finite=x=>Number.isFinite(x)&&Math.abs(x)<=1e100
 for(const [i,t] of trials.entries()){
  valid(fields(t,template.trials[i]),'每一轮都必须覆盖全部体系。')
  let cost=0,mem=0
  for(const name of systems){
   const val=t[name],refs=xas?reference.systems[name].scans.map(x=>x.mu):DB.workflows.targets[task.id][name]
   valid(fields(val,template.trials[i][name])&&[val.seconds,val.memoryMiB].every(x=>finite(x)&&x>0),'逐轮时间和内存必须是正数。')
   const y=val.values
   valid(Array.isArray(y)&&refs.every(v=>v.length===y.length)&&y.every(finite),name+' 的输出必须包含 '+refs[0].length+' 个有限数值。')
   if(xas)valid(y.every(x=>x>=0)&&Math.abs(y.reduce((a,b)=>a+b,0)-(y[0]+y.at(-1))/2-120)<1e-6,name+' 需要非负强度，且按冻结能窗梯形积分归一。')
   cost+=val.seconds;mem=Math.max(mem,val.memoryMiB)
   errors.push(mean(refs.map(v=>mean(v.map((x,j)=>Math.abs(x-y[j]))))))
  }
  costs.push(cost);peaks.push(mem)
 }
 const mid=a=>{a.sort(cmp);return (a[Math.floor(a.length/2)]+a[Math.floor((a.length-1)/2)])/2}
 return {mae:mean(errors),seconds:mid(costs),memoryMiB:mid(peaks)}
}
function measurePR(id,pane,choice){
 const jobs=DB.workflows.forms
 const chosen=jobs.find(t=>t.task.id===id&&t.implementation.id===choice)||jobs.find(t=>t.task.id===id||t.implementation.id===id)||jobs.find(t=>t.task.id==='xas-window')||jobs[0]
 if(!chosen||(choice&&choice!==chosen.implementation.id)||(id&&![chosen.task.id,chosen.implementation.id].includes(id))){
  pane.innerHTML=`<section class="panel"><h2>尚无可自动评分的组合</h2><p>须先登记兼容的任务和实现。人工审查的任务请提供独立证据。</p><a href="#reviews/registry">核对版本与接口 ${arrow}</a></section>`
  return
 }
 const tasks=[...new Set(jobs.map(t=>t.task.id))]
 pane.innerHTML=`<div class="trialCols"><section class="panel entrybox"><h2>准备外部计算</h2>
 <label>任务 ${options('takeTask','任务',tasks.map(k=>[k,entryById(k).title]),chosen.task.id)}</label>
 <div id="takeVersion"></div><div id="publicJob"></div></section><aside class="panel entrybox"><h2>带回结果</h2>
 <p>文件仅在浏览器内读取。请先核实数据可以公开。</p>
 <form id="measureForm"><label>填写后的 JSON<input id="scoresFile" type="file" accept=".json" required></label><div id="measured" role="status"></div>
 <label>投稿标识<input required id="returnedId" maxlength="63" placeholder="solver-test-v1"></label>
 <div class="inputduo"><label>GitHub 用户名<input required maxlength="63" id="returnName"></label><label>执行者<input required id="returnAgent" value="human" maxlength="100"></label></div>
 <label>标题<input required id="returnTitle" maxlength="140"></label>
 <label>运行方法与局限<input required id="returnNotes" maxlength="250"></label>
 <label>使用条款<input required id="returnRights" maxlength="200"></label>
 <label>比较基线<span id="returnBase"></span></label>
 <p role="alert" id="returnError"></p><button class="primary" id="resultZip" disabled>生成投稿包 ${icon('Download')}</button></form></aside></div>`
 let template,task,impl,bytes,stamp=0
 const version=k=>entryById(k)
 function select(){
  const taskId=$('#takeTask').value
  const available=jobs.filter(x=>x.task.id===taskId)
  $('#takeVersion').innerHTML=`<label>算法实现 ${options('takeImpl','算法实现',available.map(x=>[x.implementation.id,version(x.implementation.id).title]),chosen.implementation.id)}</label>`
  $('#takeImpl').onchange=refresh;refresh()
 }
 function refresh(){
  stamp++;bytes=null
  template=jobs.find(x=>x.task.id===$('#takeTask').value&&x.implementation.id===$('#takeImpl').value)
  task=version(template.task.id);impl=version(template.implementation.id)
  $('#scoresFile').value='';$('#measured').textContent='';$('#returnError').textContent='';$('#resultZip').disabled=true
  $('#returnBase').innerHTML=options('pickResultBase','比较基线',[['','不做相对比较'],...DB.contributions.results.filter(r=>r.task===task.id).map(r=>[r.id,r.title])],'')
  history.replaceState(null,'','#reviews/measure/'+task.id+'/'+impl.id)
  const command=`python3 -B tools/contributions.py template --task ${task.id} --implementation ${impl.id} > predictions.json`
  const xas=task.details.evaluator==='xas-k/1'
  const input=xas?task.tags.systems.map(s=>`<a class="cmd" href="${sourceFile(DB.workflows.inputs[s])}">${esc(s)} 结构输入 ${out}</a>`).join(''):''
  $('#publicJob').innerHTML=`<div class="insight"><b>${esc(task.tags.systems.join(' · '))}　${esc(task.tags.observable)}</b><p>${esc(Object.values(task.contract.conditions).join(' · '))}</p></div>
  <div class="tools"><button class="primary" id="blankTemplate">${icon('Download')} 结果模板</button><button class="soft" id="takeAgent">${icon('Copy')} 复制给 Agent</button></div>
  <h3>锁定输入与版本</h3>${input}
  <a class="cmd" href="${sourceFile(task.details.reference.path)}">参考数据 ${out}</a><a class="cmd" href="${entryLink(impl)}">源码与构建 ${arrow}</a><a class="cmd" href="${entryLink(task)}">题目和验收条件 ${arrow}</a>
  <details><summary>机器接口与命令</summary><pre>${esc(command)}</pre><a href="workflows.json">任务协议 JSON ${out}</a></details>
  <p>外部运行 ${template.trials.length} 轮。每轮提交每个体系的预测、秒数与峰值内存 MiB。计算资源由作者自报，需另行复测。</p>`
  $('#blankTemplate').onclick=()=>save(template,'predictions')
  $('#takeAgent').onclick=()=>copyToAgent(`在 xiaruizhan/physics 的 ${DB.publication.revision} 版本下进入 calculation。阅读 docs/contributions.md 和 contributions/${impl.id}/manifest.json。核对输入、授权与环境，不运行未审查代码。\n${command}\n核对预期输入 SHA-256 ${JSON.stringify(template.inputs)}。按任务协议独立计算所有轮次，逐体系填写预测、秒数和峰值内存。不得读取目标拟合预测。返回 predictions.json 与运行说明。投稿须使用真实作者和执行者，另行核对授权。`)
 }
 $('#takeTask').onchange=select;select()
 $('#scoresFile').onchange=async e=>{
  const seq=++stamp,file=e.currentTarget.files[0]
  bytes=null;$('#resultZip').disabled=true;$('#measured').textContent='';$('#returnError').textContent=''
  if(!file)return
  try{
   if(file.size>2000000)throw Error('超过 2 MB 限制。')
   const buf=new Uint8Array(await file.arrayBuffer())
   if(!pane.isConnected||seq!==stamp)return
   const r=evidencePreview(template,task,JSON.parse(new TextDecoder('utf8',{fatal:true}).decode(buf)))
   $('#measured').innerHTML=`<div class="statswell"><div>预估 MAE<b>${fmt(r.mae,6)}</b></div><div>自报耗时<b>${fmt(r.seconds,3)} s</b></div></div><p>按体系等权计算。请用 ZIP 校验命令复算。</p>`
   bytes=buf;$('#resultZip').disabled=false
  }catch(err){if(seq===stamp)$('#returnError').textContent=err.name==='SyntaxError'?'无法解析 JSON。':err.message}
 }
 $('#measureForm').onsubmit=async e=>{
  e.preventDefault()
  const [key,author,agent,title,summary,license,base]=['returnedId','returnName','returnAgent','returnTitle','returnNotes','returnRights','pickResultBase'].map(k=>$('#'+k).value.trim())
  const data=bytes,seq=stamp
  try{
   if(!data||!/^[a-z0-9][a-z0-9-]{0,62}$/.test(key)||entryById(key)||!/^[a-zA-Z0-9][a-zA-Z0-9_-]{0,62}$/.test(author)||![title,agent,summary,license].every(publicString))throw Error('请填写有效的作者、未使用的小写标识及可公开的简短说明。')
   const sha256=[...new Uint8Array(await crypto.subtle.digest('SHA-256',data))].map(x=>x.toString(16).padStart(2,'0')).join('')
   if(seq!==stamp||!pane.isConnected)return
   const evidence={path:'contributions/'+key+'/evidence/values.json',sha256}
   const manifest={schema:DB.contributions.schema,id:key,version:1,kind:'result',author,agent,title,summary,license,roles:{[author]:['evaluation']},tags:{...task.tags,algorithm:impl.tags.algorithm},contract:task.contract,source:[],parents:[],details:{task:template.task,implementation:template.implementation,selector:null,evidence,baseline:base?{id:base,sha256:entryById(base).sha256}:null}}
   await saveContributionZip(manifest,{[evidence.path]:data})
   readyToReview(key,author,'计算结果')
  }catch(err){if(pane.isConnected)$('#returnError').textContent=err.message}
 }
}
