'use strict'

const runner=(document.body.hasAttribute('data-local')||document.body.hasAttribute('data-runner'))&&location.protocol!=='file:'
const steps=['rdinp','atomic','pot','screen','opconsat','xsph','fms','mkgtr','path','genfmt','ff2x','sfconv']
const stageNames=['读取输入','原子势','有效势','屏蔽','光学常数','相移','多重散射','吸收截面','散射路径','路径振幅','谱合成','展宽']
const stateLabels={queued:'排队中',running:'运行中',done:'已完成',cancelled:'已取消',failed:'失败',interrupted:'中断'}
async function jobAPI(action,data={}){
 const r=await fetch('/api/xas/'+action,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(data)})
 const res=await r.json()
 if(!r.ok)throw Error(res.error||'本机计算服务暂不可用。')
 return res
}
function readSpectrum(text,kind='mu'){
 const ref=text.match(/^#\s*Element.edge_energy:\s*([\d.]+)/im)
 const cols={}
 for(const [,col,name] of text.matchAll(/^#\s*Column\.(\d+)\s*:\s*(\S+)/gim))cols[name.toLowerCase()]=+col-1
 const hasCol=key=>Object.hasOwn(cols,key)
 const muCol=['mu','mutrans','mufluor','mufluorescence','norm','normalized','mu_norm','mu_raw','xmu','mut','muf','tey'].find(hasCol)
 const transmitted=['itrans','it','trans'].find(hasCol),incident=['i0','io'].find(hasCol)
 if(kind==='mu'&&Object.keys(cols).length&&!muCol){
  if(transmitted&&incident)kind='trans'
  else if(hasCol('ifluor')&&incident)kind='fluor'
  else throw Error('无法识别 XDI 通道，请先选择并核对信号列。')
 }
 if(kind!=='xmu'&&Object.keys(cols).length&&!hasCol('energy'))throw Error('请提供能量通道。')
 if(/^#\s*Column\.\d+\s*:\s*energy\s+kev\b/im.test(text))throw Error('该文件使用 keV，请先换算为 eV。')
 let rows=[]
 for(let line of text.replace(/^\uFEFF/,'').split(/\r?\n/)){
  line=line.trim()
  if(!line||/^[#;*!]/.test(line))continue
  if(/[,;]\s*(?:[,;]|$)|^[,;]/.test(line))throw Error('数据列有缺失。请检查分隔符。')
  const parts=line.split(/[,\s;]+/).map(x=>Number(x.replace(/[dD]([+-]?\d+)$/,'e$1')))
  if(!rows.length&&Number.isNaN(parts[0])&&/[A-Za-z\u4e00-\u9fff]/.test(line)&&!/^nan/i.test(line))continue
  const energy=parts[cols.energy??0],i0=parts[cols[incident]??(kind==='fluor'?2:1)],it=parts[cols[transmitted]??2]
  const y=kind==='xmu'?parts[3]:kind==='trans'?(i0>0&&it>0?Math.log(i0/it):NaN):kind==='fluor'?(i0>0?parts[cols.ifluor??1]/i0:NaN):parts[cols[muCol]??1]
  if(!Number.isFinite(energy)||!Number.isFinite(y))throw Error('包含缺失或无效数值。请检查列格式和非正透射计数。')
  if(rows.length&&energy<=rows.at(-1)[0])throw Error('能量需严格递增，重复扫描请分成多个文件。')
  rows.push([energy,y])
 }
 if(rows.length<8)throw Error('至少需要 8 个有效能量点。')
 return {rows,edge:ref?+ref[1]:null,kind}
}
function grid(rows,e0,pre=false,offset=0,peak=false){
 if(!rows?.length)throw Error('需要光谱数据。')
 if(!Number.isFinite(e0)||e0<=0)throw Error('请填写标称 K 边能量。')
 const at=x=>{
  const E=x+e0-offset
  if(E<rows[0][0]-1e-7||E>rows.at(-1)[0]+1e-7)throw Error(pre?'请检查边前窗口和评分窗口覆盖范围。':'能区不足，请覆盖标称边后 +10 至 +40 eV。')
  let a=0,b=rows.length-1
  while(b-a>1){const mid=(a+b)>>1;if(rows[mid][0]<=E)a=mid;else b=mid}
  const [l,y]=rows[a],[r,z]=rows[b]
  return y+(z-y)*(E-l)/(r-l)
 }
 let slope=0,center=0
 if(pre){
  const base=Array.from({length:51},(_,i)=>at(-75+i))
  center=mean(base)
  slope=base.reduce((a,v,i)=>a+(i-25)*(v-center),0)/11050
 }
 const y=Array.from({length:121},(_,i)=>at(10+i/4)-center-slope*(60+i/4))
 const scale=peak?Math.max(...y):(y.reduce((a,b)=>a+b,0)-(y[0]+y.at(-1))/2)/120
 if(!Number.isFinite(scale)||scale<=1e-13)throw Error('归一化因子无效。请核对信号列和基线。')
 return y.map(x=>x/scale)
}
function metrics(a,b){
 const diff=a.map((x,i)=>x-b[i])
 const center=y=>y.reduce((v,t,i)=>v+(i===0||i===120?.5:1)*t*(10+i/4),0)/120
 return {mae:mean(diff.map(Math.abs)),rmse:Math.sqrt(mean(diff.map(t=>t*t))),centroid:Math.abs(center(a)-center(b))}
}
function fromGrid(y,e){return y.map((v,i)=>[e+10+i/4,v])}
function studyStore(){
 const key='ofp.projects.2'
 return {read:()=>localRead(key,[]),save:p=>{
  const other=localRead(key,[]).filter(o=>o.id!==p.id)
  return localWrite(key,[p,...other])
 },remove:id=>localWrite(key,localRead(key,[]).filter(o=>o.id!==id))}
}
function validateProject(p){
 const ok=arr=>arr===null||Array.isArray(arr)&&arr.length>=8&&arr.every((row,i)=>Array.isArray(row)&&row.length===2&&row.every(Number.isFinite)&&(!i||row[0]>arr[i-1][0]))
 if(p?.format!=='ofp-xas-project-1'||typeof p.baseline!=='boolean'||(p.material!=='custom'&&p.edge!==systems[p.material]?.edge)||!byId(p.model)||!Number.isInteger(p.site)||p.site<0||p.site>400||!['FeO','Pd','custom'].includes(p.material)||!Number.isFinite(p.edge)||!ok(p.exp)||!ok(p.pred)||!['name','expName','predName','cif','absorber'].every(k=>typeof p[k]==='string'))throw Error('项目格式或光谱无效。')
 return {...p,id:Date.now().toString(),job:null}
}
const newStudy=(v,m)=>({id:Date.now().toString(),format:'ofp-xas-project-1',model:v.id,material:m,name:m==='custom'?'自定义 K 边实验':m+' · '+display(v),
 edge:systems[m]?.edge||0,exp:null,expName:'',pred:null,predName:'',cif:'',site:0,absorber:systems[m]?.element||'',scan:'mean',baseline:false,job:null,notes:''})
let project=null
function studio(id,material,source){
 if(id==='example'&&local){
  main.innerHTML=subtitle('XAS 工作台','','载入本机实验')+'<div class="panel" id="pendingExample" role="status">正在载入计算结果和参考谱…</div>'
  const pending=$('#pendingExample')
  jobAPI('example',{id:material}).then(data=>{
   if(!pending.isConnected)return
   project=validateProject(data)
   project.job=data.job;project.id='example-'+material
   studio()
  }).catch(()=>{pending.textContent='无法读取该本机示例，请通过导入项目选择 JSON 文件。'})
  return
 }
 const store=studyStore(),v=byId(id)||byId(S.active),m=has(systems,material)?material:material==='custom'?'custom':S.material
 if(id==='project'){
  const saved=store.read().find(p=>p.id===material)
  if(saved)project=structuredClone(saved)
 }else if(!project||id)project=newStudy(v,m)
 if(!project)project=newStudy(v,m)
 const p=project
 const nominal=source&&directory().rows.find(r=>r.id===source&&r.kind==='solid')
 if(nominal&&m==='custom'){p.name=nominal.label;p.absorber=nominal.el}
 let view='overlay',norm='window',axis='absolute',shift=0,info=null,ready=false,job=null,last=null,secondary=null,disposed=false
 const inputFile=(k,title,accept='.txt,.csv,.dat,.xdi,.tsv,.mu,.xmu')=>`<label class="filepick">${icon('Upload',17)} ${title}<input type="file" id="${k}" accept="${accept}"></label>`
 main.innerHTML=subtitle('XAS 工作台',`<button class="soft" id="projectList">${icon('FolderOpen')} 我的实验</button><button id="labHandoff" class="soft">${icon('Copy')} 复算与投稿</button><button class="primary" id="saveStudy">${icon('Save')} 保存项目</button>`,runner?'本机计算　/　FEFF10':'浏览器分析　/　XANES')+
 `<div class="workspace"><section class="panel studioset">
 <div class="row"><h2>实验设置</h2><button class="plain" id="fresh">${icon('Plus')} 新建</button></div>
 <label>实验名称<input id="labName" maxlength="112" value="${esc(p.name)}"></label>
 <label>材料体系${options('labMat','材料体系',[['FeO','FeO · Fe K 边'],['Pd','Pd · Pd K 边'],['custom','自定义材料']],p.material)}</label>
 <div id="customsetup"></div>
 <div id="inputblock"></div>
 <label>计算方法${options('labMethod','计算方法',models.map(modelChoice),p.model)}</label>
 <div id="compute"></div>
 <details id="dataopts"><summary>导入与预处理</summary>
 <label>实验数据列${options('labFormat','实验数据列',[['mu','能量 (eV) · μ(E)'],['trans','能量 · I₀ · Iₜ'],['fluor','能量 · Iᶠ · I₀']],'mu')}</label>
 <label>理论数据列${options('theoryFmt','理论数据列',[['mu','能量 (eV) · μ(E)'],['xmu','FEFF xmu.dat · 第 1、4 列']],'mu')}</label>
 <p>接受 XDI、CSV 与空白分隔文件。能量严格递增，需覆盖标称边后 10 至 40 eV。</p>
 <button id="example" class="plain">${icon('Download')} 下载格式示例</button></details></section>
 <div class="resultspace"><section class="panel labchart"><div class="row"><h2>实验与理论</h2>${segments('labview',[['overlay','叠加'],['diff','残差'],['derivative','一阶导数']],'overlay')}</div>
 <div class="row files">${inputFile('uploadExp','导入实验谱')+inputFile('uploadPred','导入理论谱')}</div>
 <div id="labError" role="alert"></div>
 <div class="labPlot">${plotFrame()}</div>
 <div class="tools labfilters">${options('labAxis','能量轴',[['absolute','绝对能量 (eV)'],['relative','相对能量 (eV)']],axis)}
 ${options('labNorm','显示归一化',[['window','窗口均值'],['peak','峰高归一']],norm)}<button class="plain" id="exportCsv">${icon('Download')} 导出 CSV</button></div>
 <details class="tune"><summary>能量平移与灵敏度</summary><div class="tools"><input type="range" id="shift" min="-5" max="5" step=".05" value="0">
 <output id="delta">0.00 eV</output><button class="plain" id="zero">复位</button></div><p>平移仅作用于理论谱的显示。冻结窗口的评分保持原值。需要额外能区覆盖。</p></details>
 </section><section class="panel statsbox" id="labStats"></section>
 <section class="panel" id="jobProgress" hidden></section></div></div>
 <section class="panel related notebook"><div class="row"><h2>实验记录</h2><div class="tools"><button class="soft" id="exportStudy">${icon('FileDown')} 导出项目</button>${inputFile('openProject','导入项目','.json')}<button id="reportStudy" class="soft">生成实验报告 ${arrow}</button></div></div>
 <textarea id="labNotes" aria-label="实验记录" placeholder="记录样品批次、仪器条件、假设和待复核问题…" maxlength="15000" rows="4">${esc(p.notes||'')}</textarea>
 <p>项目保存在当前浏览器。个人分析不会进入公开排名。</p>
 </section>`
 const alive=()=>!disposed&&main.dataset.tab==='lab'&&p===project&&$('#labName')===session
 const session=$('#labName')
 const err=e=>{if(alive())$('#labError').textContent=e?.message||e||''}
 const safe=fn=>async e=>{try{await fn(e)}catch(ex){err(ex)}}
 const updateName=()=>{p.name=$('#labName').value.trim()||'未命名实验';p.notes=$('#labNotes').value}
 const sync=()=>{updateName();if(store.save(p))msg('已保存到我的实验')}
 const preserve=()=>{
  updateName()
  if(!p.exp&&!p.pred&&!p.cif&&!p.notes)return
  if(!store.save(p))throw Error('请先导出项目并清理浏览器存储空间。')
  p.id=Date.now().toString()
 }
 const detach=()=>{p.job=null;p.pred=null;p.siteNote='';p.flagged=false;$('#jobProgress').hidden=true}
 const reset=()=>{shift=0;$('#shift').value=0;$('#delta').textContent='0.00 eV';renderLab()}
 function inputs(){
  const sample=systems[p.material]
  $('#inputblock').innerHTML=`<div class="inset"><div class="row"><b>实验谱</b>${p.exp?'<button id="unload" class="plain">移除</button>':''}</div>
  ${p.exp?'<p>'+esc(p.expName)+' · '+p.exp.length+' 点</p><label class="inline"><input id="pre" type="checkbox" '+(p.baseline?'checked':'')+'> 扣除线性边前背景</label>':sample?options('labScan','实验谱',[['mean','全部实测均值'],...sample.scans.map(s=>[s.id,s.station+' · '+s.date])],p.scan):'<p>可先导入实验谱或计算理论谱。</p>'}</div>
  ${p.pred?`<div class="inset"><div class="row"><b>理论谱</b><button class="plain" id="unloadPred">移除</button></div><p>${esc(p.predName)} · ${p.pred.length} 点</p></div>`:''}`
  if($('#labScan'))$('#labScan').onchange=e=>{p.scan=e.target.value;renderLab()}
  if($('#pre'))$('#pre').onchange=e=>{p.baseline=e.target.checked;renderLab()}
  if($('#unload'))$('#unload').onclick=()=>{p.exp=null;p.baseline=false;inputs();reset()}
  if($('#unloadPred'))$('#unloadPred').onclick=()=>{detach();inputs();reset()}
 }
 function renderLab(){
  if(!alive())return
  err('')
  const box=$('.labPlot'),stats=$('#labStats')
  const v=byId(p.model),sample=systems[p.material]
  const scan=sample?.scans.find(t=>t.id===p.scan)
  const theory=p.pred||sample&&fromGrid(v.systems[p.material].mu,p.edge)
  const exp=p.exp||sample&&fromGrid(scan?.mu||average(sample.scans.map(s=>s.mu)),p.edge)
  const peak=norm==='peak'
  last=null;$('#exportCsv').disabled=true;draw=null
  try{
   if(!exp&&!theory)throw Error('选择已有标准样，或导入个人数据。')
   const x=exp&&grid(exp,p.edge,p.baseline),y=theory&&grid(theory,p.edge)
   const lines=[]
   const observed=exp&&grid(exp,p.edge,p.baseline,0,peak)
   let simulated=null
   if(theory){
    try{simulated=grid(theory,p.edge,false,shift,peak)}
    catch(ex){if(!shift)throw ex;err(ex);simulated=grid(theory,p.edge,false,0,peak);shift=0;$('#shift').value=0;$('#delta').textContent='0.00 eV'}
   }
   if(view==='diff'){
    if(!observed||!simulated)throw Error('残差分析需要实验谱和理论谱。')
    lines.push(['理论 − 实验',simulated.map((v,i)=>v-observed[i])])
   }else{
    if(observed)lines.push([p.exp?'导入实验':scan?scan.station+' · '+scan.date:'实验均值',observed])
    if(simulated)lines.push([p.pred?p.predName:display(v),simulated])
    if(view==='derivative')for(const pair of lines){
     const a=pair[1]
     pair[1]=a.map((_,i)=>{const lo=Math.max(0,i-1),hi=Math.min(120,i+1);return (a[hi]-a[lo])/(.25*(hi-lo))})
    }
   }
   box.innerHTML=plotFrame()
   draw=()=>plot(lines,axis==='absolute'?p.edge:0)
   draw()
   const values=x&&y?metrics(x,y):null
   last={x,y,lines,values}
   $('#exportCsv').disabled=false
   stats.innerHTML=`<div class="row"><h2>固定能轴误差</h2>${tag('个人实验','light')}</div>`+
   (values?`<div class="labnumbers">${[['MAE',values.mae],['RMSE',values.rmse],['重心误差 (eV)',values.centroid]].map(([label,n])=>`<div><span>${label}</span><strong>${fmt(n,5)}</strong></div>`).join('')}</div>`:'')+
   `<p>${values?(p.exp||scan?'与所选单条实测谱比较。':'与实验均值比较。排行榜先逐条计算误差，再求平均。'):'补齐另一条谱即可计算误差。'} 标称边后 +10 至 +40 eV，窗口均值归一。</p>
   ${p.pred&&p.siteNote?`<p class="siteFoot">${esc(p.siteNote)}</p>`:''}
   ${p.pred&&p.flagged&&!p.job?'<p class="warnbox notice">计算日志含浮点标记，需复核数值稳定性。</p>':''}
   ${sample&&!p.pred&&!p.exp?`<div class="tools"><a href="#reality/${v.id}/${v.id==='M05'?'M07':'M05'}/${p.material}">查看逐条评分 ${arrow}</a><a href="#architectures/${v.architecture}/${v.id}/response?${p.material}">查看计算图 ${arrow}</a></div>`:''}`
  }catch(ex){
   box.innerHTML=`<div class="emptyplot">${icon('ChartSpline',46)}<p>${esc(ex.message)}</p></div>`
   stats.innerHTML='<h2>待分析</h2><p>导入实验数据和理论结果后，计算固定能轴误差。</p>'
  }
 }
 function loadFile(k,fn){
  const input=$('#'+k)
  input.onchange=safe(async()=>{
   const file=input.files[0]
   if(!file)return
   input.value=''
   if(file.size>6000000)throw Error('单个文件最大 6 MB。')
   const text=await file.text()
   if(alive())await fn(text,file.name)
  })
 }
 function useExp(text,name){
  const d=readSpectrum(text,$('#labFormat').value)
  if(p.exp)preserve()
  if(p.material==='custom'&&p.absorber){
   const element=text.match(/^#\s*Element.symbol:\s*([A-Za-z]+)/im)?.[1]
   if(element&&element!==p.absorber)throw Error('实验元素与吸收位点不一致。')
  }
  p.exp=d.rows;p.expName=name+(d.kind==='fluor'?' · Iᶠ / I₀':d.kind==='trans'?' · ln(I₀ / Iₜ)':'')
  if(p.material==='custom'&&d.edge&&!job){p.edge=d.edge;$('#labEdge').value=d.edge}
  p.baseline=!!d.edge&&d.rows[0][0]<=p.edge-75
  inputs();reset()
 }
 loadFile('uploadExp',useExp)
 loadFile('uploadPred',(text,name)=>{
  const rows=readSpectrum(text,/xmu\.dat$/i.test(name)?'xmu':$('#theoryFmt').value).rows
  if(p.pred)preserve()
  detach();p.pred=rows;p.predName=name;inputs();reset()
 })
 loadFile('openProject',text=>{const loaded=validateProject(JSON.parse(text));preserve();project=loaded;studio()})
 $('#labMat').onchange=safe(e=>{preserve();project=newStudy(byId(p.model),e.target.value);studio()})
 $('#labMethod').onchange=safe(e=>{
  preserve()
  p.model=e.target.value;detach()
  if($('#localOpen'))$('#localOpen').href='http://127.0.0.1:8789/#lab/'+p.model+'/'+p.material
  if(p.material!=='custom')$('#labName').value=p.name=p.material+' · '+titleOf(p.model)
  S.active=p.model;inputs();reset()
 })
 session.oninput=$('#labNotes').oninput=updateName
 $('#saveStudy').onclick=sync
 $('#labHandoff').onclick=()=>{
  if(!last?.values)return msg('请先准备可比较的实验谱和理论谱。')
  updateName()
  const imported=!!(p.pred||p.exp||p.cif||p.material==='custom'),which=byId(p.model)
  const flat=mean(last.x.map(x=>Math.abs(x-1)))
  const command=['在本地进入 calculation 目录，复核同一项目。只在有权限的本机读取 project.json，切勿上传项目、谱、标识、笔记或路径。',
  'python3 -B tools/build.py','python3 -B tools/ofp.py inspect project.json',
  '报告固定能轴的 MAE、RMSE、重心误差、恒定谱对照和数值告警。不要套用显示平移，不把单谱结果当作全组成绩。',
  imported?'含个人输入。只用本地数据完成核对。':`公开参考为 ${p.material} K 边和 ${display(which)}，同时参照 window-control。`].join('\n')
  pop('复算与投稿',`<p>固定能轴 · MAE ${fmt(last.values.mae,5)}　恒定谱 ${fmt(flat,5)}</p>
  <p>下载文件含本机输入与实验笔记，仅用于本地复算。复制的任务不会包含原始数据或文件名。</p>
  <div class="tools"><button class="soft" id="privateProject">${icon('Download')} 下载本机项目</button><button class="primary" id="copyLocal">${icon('Copy')} 复制给 Agent</button></div>
  <details><summary>查看任务说明</summary><pre id="handoffPreview">${esc(command)}</pre></details>
  <h3>准备贡献</h3><p>${imported?'个人输入不能自动作为标准样复算成绩。可先提交新课题，单独核对数据授权与来源。':'原方案与三维标签会带入结果提案。发布成绩还需全组结果、复算脚本及独立复核。'}</p>
  <div class="tools"><a id="toProposal" class="soft" href="${imported?'#join/benchmark':'#join/result/'+which.id}">${imported?'提出新课题':'起草复算提案'} ${arrow}</a>
  <a href="#research/window-control">查看公开对照 ${arrow}</a></div>`)
  $('#privateProject').onclick=()=>save(p,'project')
  $('#copyLocal').onclick=()=>copyToAgent(command)
  $('#toProposal').onclick=e=>{if(!store.save(p)){e.preventDefault();msg('请先保存或导出本机项目。')}}
 }
 $('#exportStudy').onclick=()=>{updateName();save(p,'XAS-project-'+p.id)}
 $('#reportStudy').onclick=()=>{
  updateName()
  if(!last?.values)return msg('请先准备实验和理论两条光谱。')
  const m=last.values
  const method=p.pred?p.predName:display(byId(p.model))
  const record=['# '+p.name,'', '**个人分析 · 未进入公开评分**','',
   '实测谱　'+(p.exp?p.expName:p.material+(p.scan==='mean'?' · 平均实测谱':' · '+p.scan)),
   '','理论谱　'+method,p.siteNote||'','','标称 K 边 '+p.edge+' eV，固定 +10 至 +40 eV。每 0.25 eV 采样一次，窗口均值归一。'+(p.baseline?'实验谱已扣除线性边前背景。':''),
   '','| MAE | RMSE | 重心误差 (eV) |','|---:|---:|---:|','| '+[m.mae,m.rmse,m.centroid].map(x=>fmt(x,6)).join(' | ')+' |',
   '',p.flagged?'计算日志出现浮点标记，需独立复核。':'',p.notes].join('\n')
  pop('实验报告',`<p class="noteprose">${esc(record)}</p><div class="tools"><button class="primary" id="downloadReport">下载 Markdown</button><a href="#community/write">社区投稿须知与编辑 ${arrow}</a></div>`)
  $('#downloadReport').onclick=()=>dlText('XAS-report-'+p.id+'.md',record,'text/markdown')
 }
 $('#example').onclick=()=>dlText('FeO-example.csv','energy_eV,mu\n'+fromGrid(systems.FeO.scans[0].mu,7112).map(r=>r.join(',')).join('\n'),'text/csv')
 $('#fresh').onclick=safe(()=>{preserve();project=newStudy(byId('M05'),'FeO');studio()})
 $('#exportCsv').onclick=()=>{
  if(!last)return
  const header=['energy_eV','experimental','calculated','calculated_minus_experimental']
  dlText('XAS-'+p.id+'.csv',header.join(',')+'\n'+Array.from({length:121},(_,i)=>[p.edge+10+i/4,last.x?.[i]??'',last.y?.[i]??'',last.x&&last.y?last.y[i]-last.x[i]:''].join(',')).join('\n'),'text/csv')
 }
 bind('labview',k=>{view=k;togglePress('labview',k);renderLab()})
 $('#labAxis').onchange=e=>{axis=e.target.value;renderLab()}
 $('#labNorm').onchange=e=>{norm=e.target.value;renderLab()}
 $('#shift').oninput=e=>{shift=+e.target.value;$('#delta').textContent=fmt(shift,2)+' eV';renderLab()}
 $('#zero').onclick=reset
 $('#projectList').onclick=safe(async()=>{
  const entries=store.read()
  pop('我的实验',`<div class="saved">${entries.map((o,i)=>`<div class="row"><button class="plain" data-open="${i}">${esc(o.name)} ${arrow}</button><button class="iconbtn" data-remove="${i}" aria-label="删除保存的实验">${icon('Trash2')}</button></div>`).join('')||'<p>还没有保存的项目。</p>'}</div>${local?'<div class="tools"><a href="#lab/example/co3o4">Co₃O₄ 多位点合成</a><a href="#lab/example/co3o4-single">单个位点对照</a></div>':''}<div id="joblist"></div>`)
  bind('open',i=>{project=entries[i];modal.close();studio()})
  bind('remove',(i,el)=>{if(el.dataset.confirm!=='yes'){el.dataset.confirm='yes';el.textContent='确认删除';el.className='soft';return}
   store.remove(entries[i].id);el.parentElement.remove()})
  $$('#modal a').forEach(a=>a.onclick=()=>modal.close())
  if(runner){
   const jobs=await jobAPI('history')
   if(!$('#joblist'))return
   $('#joblist').innerHTML='<h3>本机计算历史</h3>'+jobs.map((o,i)=>`<button class="cmd" data-loadjob="${i}"><span>${esc(o.name)} · ${stateLabels[o.state]}</span><span>${esc(o.created.slice(5,16).replace('T',' '))}</span></button>`).join('')
   bind('loadjob',safe(async i=>{
    const t=jobs[i]
    const saved=store.read().find(o=>o.job===t.id)
    const {cif}=saved?{}:await jobAPI('recover',{id:t.id})
    if(!alive())return
    project=saved||{...newStudy(byId(t.model),t.material),edge:t.edge,job:t.id,name:t.name,site:t.site,cif,absorber:t.absorber,weighted:!!t.batch?.length}
    modal.close();studio()
   }))
  }
 })


 function updateButton(){
  const run=$('#runFeff')
  if(!run)return
  run.disabled=!ready||!!job||p.material==='custom'&&!(info&&p.edge>50&&p.edge<200000)
 }
 async function previewCif(){
  info=null;updateButton()
  if(!p.cif)return
  const {site,cif}=p
  const answer=await jobAPI('check',{cif,site})
  if(!alive()||site!==p.site||cif!==p.cif)return
  info=answer;p.absorber=info.element
  const sites=info.sites.filter(s=>s.element===p.absorber)
  const multiple=sites.length>1&&sites.length<=8
  if(!multiple)p.weighted=false
  $('#sitebox').innerHTML=`<label>吸收位点${options('absorber','吸收位点',info.sites.map((s,i)=>[String(i),s.label+' · '+s.element]),String(p.site))}</label>
   <p>${esc(info.element)} K 边　·　${info.atoms} 个原子<br>最近邻 ${fmt(info.first)} Å</p>
   ${multiple?`<label class="inline"><input id="weighted" type="checkbox" ${p.weighted?'checked':''}> 按位点多重性合成</label>
   <p>${sites.map(s=>esc(s.label)+' × '+s.count).join('　')}<br>计算全部位点后按截面加权。</p>`:''}
   ${sites.length>1&&!p.weighted?'<p class="siteFoot">单个位点的理论谱仅供诊断，不能代表整份样品。</p>':''}`
  if($('#weighted'))$('#weighted').onchange=safe(async e=>{
   preserve();p.weighted=e.target.checked;detach();inputs();reset();await previewCif()
  })
  $('#absorber').onchange=safe(async e=>{
   preserve()
   p.site=+e.target.value;p.weighted=false;detach()
   if(info.sites[p.site].element!==p.absorber){p.edge=0;$('#labEdge').value='';p.exp=null}
   inputs();reset();await previewCif()
  })
  updateButton()
 }
 const activeTask=(value)=>{
  const ids=['labName','labMethod','labMat','labEdge','absorber','weighted','structure','uploadExp','atlasSample','fresh','uploadPred','openProject','projectList']
  for(const k of ids)if($('#'+k))$('#'+k).disabled=value
  updateButton()
 }
 function progress(t){
  const div=$('#jobProgress')
  div.hidden=false
  const running=['queued','running'].includes(t.state)
  const stage=t.stage?stageNames[steps.indexOf(t.stage)]:'等待执行'
  const total=Math.max(1,t.batch?.length||0)*12,n=t.completed??Object.keys(t.stages).length
  div.innerHTML=`<div class="row"><h2>FEFF10 · ${stateLabels[t.state]}</h2>
  ${running?'<button id="cancelJob" class="soft">取消计算</button>':`<a class="soft" href="/api/xas/archive/${t.id}">${icon('Download')} 下载输入与日志</a>`}</div>
  <progress value="${n}" max="${total}"></progress>
  <div class="row"><span>${running?esc(t.current||'')+' '+stage+'　':''}${n} / ${total} 个进程</span><strong>${t.seconds?fmt(t.seconds)+' s':''}</strong></div>
  ${t.flagged?'<p class="warnbox notice">日志包含浮点标记，需复核数值稳定性。</p>':''}
  ${t.error?`<p class="warnbox notice">${esc(t.error)}</p>`:''}
  <details><summary>各进程时间</summary>${Object.entries(t.stages).map(([s,time])=>`<div class="row"><span>${stageNames[steps.indexOf(s)]} · ${esc(s)}</span><span>${fmt(time,4)} s</span></div>`).join('')}</details>`
  if(running)$('#cancelJob').onclick=safe(()=>jobAPI('cancel',{id:t.id}))
 }
 async function poll(key){
  if(!alive()||key!==p.job)return
  try{
   const t=await jobAPI('job',{id:key})
   if(!alive()||key!==p.job)return
   progress(t)
   if(t.state==='queued'||t.state==='running'){
    job=t;activeTask(true)
    setTimeout(()=>poll(key),650)
   }else{
    job=null;activeTask(false)
    if(t.state==='done'){
     p.flagged=t.flagged;p.pred=t.curve;p.predName='FEFF10 · '+titleOf(t.model)
     p.siteNote=t.batch?.length?'按截面合成　'+t.batch.map(s=>s.label+' × '+s.count).join('　'):p.cif?'单个位点　'+(info?.sites[p.site]?.label||p.absorber):''
     inputs();reset()
     store.save(p)
    }
   }
  }catch(ex){job=null;activeTask(false);err(ex)}
 }
 async function setup(){
  const custom=p.material==='custom'
  const origin=runner?'<div id="atlasSlot"></div>':''
  $('#customsetup').innerHTML=origin+(custom?`<label>标称 K 边 (eV)<input type="number" min="50" step="any" id="labEdge" value="${p.edge||''}" placeholder="请填写绝对边能量"></label><div id="cifbox"></div>`:'')
  if(custom)$('#labEdge').oninput=e=>{p.edge=+e.target.value;updateButton();renderLab()}
  if(!runner){
   $('#compute').innerHTML=`<a class="primary wide" href="http://127.0.0.1:8789/#lab/${p.model}/${p.material}" id="localOpen">打开本机 FEFF ${out}</a>
    <details><summary>如何运行新计算</summary><p>本页可直接导入实验谱和理论谱并评分。要执行新计算，请启动本机服务。切换环境前先导出私人项目。</p><a href="${docs}workbench.md">启动说明 ${out}</a></details>`
   return
  }
  $('#compute').innerHTML=`<button class="primary wide" id="runFeff" disabled>${icon('Play')} 运行 FEFF10</button><div class="labstatus" id="ready">检查本机运行环境…</div>`
  const status=await jobAPI('status')
  if(!alive())return
  ready=status.ready
  $('#ready').innerHTML=ready?'本机计算 · 单线程 · K 边':'<a href="'+docs+'workbench.md">需配置 FEFF10 和本地模块 ↗</a>'
  if(status.sources.length){
   const matches=nominal?status.sources.filter(s=>cleanName(s.name)===cleanName(nominal.name)&&s.element===nominal.el):[]
   const sources=[...matches,...status.sources.filter(s=>!matches.includes(s))]
   $('#atlasSlot').innerHTML=`<label>本机训练样品${options('atlasSample','训练样品',[['',matches.length?'找到 '+matches.length+' 条同名样品':'从本机数据库选择'],...sources.map((s,i)=>[s.id,s.name+' · '+s.element+' K · 扫描 '+(sources.slice(0,i).filter(x=>x.name===s.name&&x.element===s.element).length+1)])],'')}</label>`
   $('#atlasSample').onchange=safe(async e=>{
    if(!e.target.value)return
    const sample=status.sources.find(s=>s.id===e.target.value)
    const raw=await jobAPI('load',{id:sample.id})
    const d=readSpectrum(raw.xdi)
    const meta=await jobAPI('check',{cif:raw.cif,site:0})
    const index=meta.sites.findIndex(s=>s.element===sample.element)
    if(index<0)throw Error('无法定位吸收元素。')
    if(!alive()||e.target.value!==sample.id)return
    preserve()
    project={...newStudy(byId(p.model),'custom'),name:sample.name+' · '+sample.element+' K',exp:d.rows,edge:d.edge||0,baseline:true,expName:sample.name+' · 实测',cif:raw.cif,site:index,absorber:sample.element}
    studio()
   })
  }
  if(custom&&status.cif){
   $('#cifbox').innerHTML=inputFile('structure','导入晶体结构 CIF','.cif')+'<div id="sitebox"></div>'
   loadFile('structure',async (text,name)=>{
    const cifInfo=await jobAPI('check',{cif:text,site:0})
    if(!alive())return
    const index=cifInfo.sites.findIndex(s=>s.element===p.absorber)
    if(p.absorber&&index<0)throw Error('结构中找不到 '+p.absorber+'，请核对材料或新建实验。')
    preserve()
    p.cif=text;p.site=Math.max(0,index);p.weighted=false;detach();inputs();reset()
    $('#sitebox').innerHTML=''
    await previewCif()
   })
  }else if(custom)$('#cifbox').innerHTML='<p>安装 Gemmi 后可导入 CIF。</p>'
  $('#runFeff').onclick=safe(async()=>{
   updateName();err('')
   job={};activeTask(true)
   try{
    if(p.pred)preserve()
    const t=await jobAPI('start',{weighted:!!p.weighted,name:p.name,model:p.model,material:p.material,cif:p.cif,site:p.site,edge:p.edge,absorber:p.absorber})
    detach();p.job=t.id;p.predName=''
    store.save(p)
    if(alive()){inputs();reset();$('#jobProgress').hidden=false;$('#jobProgress').scrollIntoView({block:'nearest'});await poll(t.id)}
   }catch(ex){job=null;activeTask(false);err(ex)}
  })
  if(custom&&p.cif&&status.cif)await previewCif()
  updateButton()
  if(p.job)await poll(p.job)
 }
 inputs();renderLab();setup().catch(err)
}
