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
 const ref=text.match(/^#\s*Element\.edge_energy:\s*([\d.]+)/im)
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
 const list=(key,main)=>{
  const a=p[key]??[]
  if(!Array.isArray(a)||a.length>31||a.length&&!main||!a.every(s=>s&&typeof s.name==='string'&&s.rows&&ok(s.rows)&&typeof s.baseline==='boolean'))throw Error('附加光谱无效。')
  return a.map(({name,rows,baseline})=>({name,rows,baseline}))
 }
 const nominal=p.material==='custom'&&typeof p.source==='string'?safeNominal(p.source):null
 if(nominal&&nominal.el!==p.absorber)throw Error('吸收元素与材料不一致。')
 if(p.material!=='custom'&&p.absorber!==systems[p.material].element)throw Error('吸收元素与参考材料不一致。')
 if(p.edge<0||p.edge>200000||p.absorber&&!/^[A-Z][a-z]?$/.test(p.absorber))throw Error('边能量或元素无效。')
 return {...p,id:labDrafts.id(),job:null,source:nominal?.id||'',notes:typeof p.notes==='string'?p.notes:'',
  peers:list('peers',p.exp),others:list('others',p.pred),compare:byId(p.compare)||p.compare==='flat'?p.compare:'',
  scan:systems[p.material]?.scans.some(r=>r.id===p.scan)?p.scan:'mean'}
}
const newStudy=(v,m)=>({id:labDrafts.id(),format:'ofp-xas-project-1',model:v.id,material:m,name:m==='custom'?'自定义 K 边实验':m+' · '+display(v),
 edge:systems[m]?.edge||0,exp:null,expName:'',pred:null,predName:'',peers:[],others:[],compare:'',cif:'',site:0,
 absorber:systems[m]?.element||'',scan:'mean',baseline:false,job:null,notes:'',source:''})
let project=null
function studio(id,material,source){
 if(id==='example'&&local){
  main.innerHTML=subtitle('光谱工作台')+'<div class="panel" id="pendingExample" role="status">正在载入计算结果和参考谱…</div>'
  const pending=$('#pendingExample')
  jobAPI('example',{id:material}).then(data=>{
   if(!pending.isConnected)return
   project=validateProject(data)
   project.job=data.job
   labDrafts.save(project);studio()
  }).catch(()=>{pending.textContent='无法读取该本机示例，请通过导入项目选择 JSON 文件。'})
  return
 }
 const store=studyStore(),v=byId(id)||byId(S.active)||byId('M05'),m=has(systems,material)?material:material==='custom'?'custom':S.material
 if(id==='project'){
  project=labDrafts.get(material)||store.read().find(p=>p.id===material)
  if(!project){
   main.innerHTML=subtitle('光谱工作台')+'<section class="panel"><h2>此项目仅在原浏览器可用</h2><p>如有项目文件，可返回工作台导入。</p><a class="soft" href="#lab">返回工作台</a></section>'
   return
  }
 }else if(id){
  project=newStudy(v,m)
  const nominal=m==='custom'?safeNominal(source):null
  if(nominal){project.name=nominal.label;project.absorber=nominal.el;project.source=nominal.id}
 }else project=project||labDrafts.get()||newStudy(v,m)
 const p=project,nominal=p.source?safeNominal(p.source):null
 p.peers??=[];p.others??=[];p.compare??=''
 S.active=p.model
 if(p.material!=='custom')S.material=p.material
 const sample=systems[p.material]
 let view='overlay',norm='window',axis='absolute',range='range',shift=0,info=null,ready=false,job=null,last=null
 const displayState=p.presentation||{}
 if(['overlay','derivative','diff'].includes(displayState.view))view=displayState.view
 if(['window','peak'].includes(displayState.norm))norm=displayState.norm
 if(['relative','absolute'].includes(displayState.axis))axis=displayState.axis
 if(['range','all','none'].includes(displayState.range))range=displayState.range
 const viewport={lo:0,hi:120,at:60}
 const {lo,hi,at}=displayState
 if([lo,hi,at].every(Number.isInteger)&&lo>=0&&hi<=120&&hi-lo>=8&&at>=lo&&at<=hi)Object.assign(viewport,{lo,hi,at})
 const inputFile=(k,title,accept='.txt,.csv,.dat,.xdi,.tsv,.mu,.xmu')=>`<label class="filepick">${icon('Upload',16)} ${title}<input type="file" id="${k}" accept="${accept}" ${k.startsWith('upload')?'multiple':''}></label>`
 main.innerHTML=subtitle('光谱工作台',`<button class="plain" id="fresh">${icon('Plus')} 新建实验</button><button class="soft" id="projectList">${icon('FolderOpen')} 我的实验</button><button id="labHandoff" class="soft">${icon('Copy')} 复算与投稿</button><button class="primary" id="saveStudy">${icon('Save')} 保存项目</button>`)+
 labTabs('lab')+`<div class="instrument">
 <div class="spectrumColumn">
 <section class="panel labchart">
 <div class="row chartCaption"><h2>${sample?esc(p.material+' · '+p.absorber+' K 边'):nominal?esc(nominal.label):'近边吸收谱'}</h2>${segments('labview',[['overlay','叠加'],['diff','残差'],['derivative','一阶导数']],view)}</div>
 <div id="labError" role="alert"></div>
 <div class="labPlot"></div>
 <div class="tools labfilters">${options('labAxis','能量轴',[['absolute','绝对能量'],['relative','相对能量']],axis)}
 ${options('labNorm','显示归一化',[['window','窗口均值'],['peak','峰高归一']],norm)}
 ${options('labRange','多谱显示',[['range','实测范围'],['all','逐条叠加'],['none','仅选中谱']],range)}
 <button class="plain" id="exportCsv" title="导出固定能轴数据">${icon('Download',16)} 导出 CSV</button></div>
 <details class="tune"><summary>能量平移与灵敏度</summary><div class="tools"><input type="range" id="shift" aria-label="理论谱平移" min="-5" max="5" step=".05" value="0">
 <output id="delta">0.00 eV</output><button class="plain" id="zero">复位</button></div><p>平移仅供显示，不改变评分。需导入覆盖额外能区的理论谱。</p></details>
 </section>
 <section class="panel statsbox" id="labStats"></section>
 <section class="panel" id="jobProgress" hidden></section>
 <section class="panel" id="labScans" hidden></section></div>
 <aside class="panel studioset">
 <div class="row"><h2>实验设置</h2><button class="plain" id="pickSample">${icon('Search',16)} 选样</button></div>
 <label>实验名称<input id="labName" maxlength="112" value="${esc(p.name)}"></label>
 <label>材料体系${options('labMat','材料体系',[['FeO','FeO · Fe K 边'],['Pd','Pd · Pd K 边'],['custom',nominal?nominal.label:'自定义材料']],p.material)}</label>
 <div id="customsetup"></div>
 <section class="sourceSet"><div class="row"><b>实测谱</b>${inputFile('uploadExp','导入实验谱')}</div><div id="inputblock"></div></section>
 <section class="sourceSet"><div class="row"><b>理论谱</b>${inputFile('uploadPred','导入理论谱')}</div>
 <label id="methodLabel">${sample?'计算方法':'本机计算方法'}${options('labMethod','计算方法',models.map(modelChoice),p.model)}</label>
 <div id="predblock"></div></section>
 <details id="dataopts"><summary>导入列与文件格式</summary>
 <label>实验数据列${options('labFormat','实验数据列',[['mu','能量 (eV) · μ(E)'],['trans','能量 · I₀ · Iₜ'],['fluor','能量 · Iᶠ · I₀']],'mu')}</label>
 <label>理论数据列${options('theoryFmt','理论数据列',[['mu','能量 (eV) · μ(E)'],['xmu','FEFF xmu.dat · 第 1、4 列']],'mu')}</label>
 <p>同一材料可多选文件。支持 XDI、CSV 和空白分隔的文本，能量严格递增并覆盖标称 K 边后 10 至 40 eV。请自行核对样品身份。</p>
 <button id="example" class="plain">${icon('Download')} 下载 FeO 示例</button></details><div id="compute"></div></aside>
 </div>
 <section class="panel related notebook instrumentNotes"><div class="row"><h2>实验记录</h2><div class="tools"><button class="soft" id="exportStudy">${icon('FileDown')} 导出项目</button>${inputFile('openProject','导入项目','.json')}<button id="reportStudy" class="soft">生成实验报告 ${arrow}</button></div></div>
 <textarea id="labNotes" aria-label="实验记录" placeholder="记录样品批次、仪器条件、假设和待复核问题…" maxlength="15000" rows="3">${esc(p.notes||'')}</textarea>
 <p id="labSaveState" role="status">草稿仅在当前标签页保留，保存项目后可在本机浏览器重新打开。</p>
 </section>`
 if(!sample)$$('.subnav a[href^="#spectra/"],.subnav a[href^="#samples/"]').forEach(a=>a.remove())
 const session=$('#labName')
 const alive=()=>main.dataset.tab==='lab'&&p===project&&$('#labName')===session
 const err=e=>{if(alive())$('#labError').textContent=e?.message||e||''}
 const safe=fn=>async e=>{try{await fn(e)}catch(ex){err(ex)}}
 const updateName=()=>{p.name=session.value.trim()||'未命名实验';p.notes=$('#labNotes').value}
 const saveView=()=>{p.presentation={view,norm,axis,range,lo:viewport.lo,hi:viewport.hi,at:viewport.at}}
 const draft=()=>{
  if(!alive())return
  updateName();saveView()
  $('#labSaveState').textContent=labDrafts.save(p)?'草稿保留在本标签页。个人项目不会进入公开排名。':'浏览器存储空间不足，刷新前请导出项目。'
 }
 const sync=()=>{draft();if(store.save(p)){labDrafts.saved(p.id);msg('已保存到我的实验');$('#labSaveState').textContent='已保存至当前浏览器。'}else msg('浏览器空间不足，请导出项目文件。')}
 viewport.onzoom=draft
 const preserve=()=>{
  updateName();saveView()
  if(!labDrafts.save(p,false))msg('草稿暂存在本页内存中，刷新前请导出。')
  history.replaceState(null,'','#lab/project/'+p.id)
 }
 const branch=()=>{
  draft()
  p.id=labDrafts.id()
  history.pushState(null,'','#lab/project/'+p.id)
 }
 const change=next=>{
  if(!alive())return
  preserve()
  project=next
  history.pushState(null,'','#lab/project/'+next.id)
  labDrafts.save(next);studio();window.scrollTo(0,0)
 }
 const detach=()=>{p.job=null;p.pred=null;p.predName='';p.others=[];p.compare='';p.siteNote='';p.flagged=false;$('#jobProgress').hidden=true}
 const reset=()=>{shift=0;$('#shift').value=0;$('#delta').textContent='0.00 eV';draft();renderLab()}
 const entries=kind=>[{name:p[kind+'Name'],rows:p[kind],baseline:kind==='exp'&&p.baseline},...(kind==='exp'?p.peers:p.others)]
 function choose(kind,i){
  if(!i)return
  const key=kind==='exp'?'peers':'others'
  const a=entries(kind),[s]=a.splice(i,1)
  p[kind]=s.rows;p[kind+'Name']=s.name;p[key]=a
  if(kind==='exp')p.baseline=s.baseline
  else p.job=null
  inputs();reset()
 }
 function inputs(){
  const select=(kind,key,label)=>options(key,label,entries(kind).map((s,i)=>[String(i),s.name]),'0')
  $('#inputblock').innerHTML=p.exp?`${select('exp','labScan','实测谱')}<div class="row"><span>${p.peers.length+1} 条导入</span><button id="unload" class="plain">移除导入</button></div><label class="inline"><input id="pre" type="checkbox" ${p.baseline?'checked':''}> 扣除线性边前背景</label>`:
   sample?options('labScan','实测谱',[['mean',sample.scans.length+' 条实测均值'],...sample.scans.map(s=>[s.id,s.station+' · '+s.date])],p.scan):
   '<p>可多选同一材料的多次扫描。</p>'
  $('#methodLabel').hidden=!runner&&(!sample||!!p.pred)
  const publicMethods=sample?models.filter(m=>p.pred||m.id!==p.model).map(modelChoice):[]
  const compare=sample||p.pred?`<label>对照方法${options('compareModel','对照方法',[['','添加另一种方法'],['flat','恒定谱 · μ = 1'],...publicMethods],p.compare)}</label>`:''
  $('#predblock').innerHTML=(p.pred?`${select('pred','labPred','理论谱')}<div class="row"><span>${p.others.length+1} 条导入</span><button class="plain" id="unloadPred">移除导入</button></div>`:
   sample?'':'<p>导入计算结果即可与实测对照。</p>')+compare
  if($('#labScan'))$('#labScan').onchange=e=>{if(p.exp)choose('exp',+e.target.value);else{p.scan=e.target.value;draft();renderLab()}}
  if($('#labPred'))$('#labPred').onchange=e=>choose('pred',+e.target.value)
  if($('#compareModel'))$('#compareModel').onchange=e=>{p.compare=e.target.value;reset()}
  if($('#pre'))$('#pre').onchange=safe(e=>{try{if(e.target.checked)grid(p.exp,p.edge,true)}catch(ex){e.target.checked=false;throw ex}p.baseline=e.target.checked;reset()})
  if($('#unload'))$('#unload').onclick=()=>{branch();p.exp=null;p.expName='';p.peers=[];p.baseline=false;inputs();reset()}
  if($('#unloadPred'))$('#unloadPred').onclick=()=>{branch();detach();inputs();reset()}
 }
 function renderLab(){
  if(!alive())return
  err('')
  const box=$('.labPlot'),stats=$('#labStats'),table=$('#labScans')
  const primary=byId(p.model),peak=norm==='peak'
  last=null;draw=null;table.hidden=true;table.innerHTML=''
  $('#labRange').hidden=true;$('#exportCsv').disabled=true
  const hasExp=!!(sample||p.exp),hasPred=!!(sample||p.pred)
  $('[data-labview="diff"]').disabled=!hasExp||!hasPred
  if(view==='diff'&&(!hasExp||!hasPred)){view='overlay';togglePress('labview',view)}
  function diagnose(text){
   const needEdge=(hasExp||hasPred)&&!p.edge
   const button=needEdge?'填写边能量':'导入实测'
   box.innerHTML=`<div class="instrumentBlank">${icon('ChartSpline',40)}<h3>${esc(text)}</h3>
    <div class="tools"><button class="soft" id="pickHere">公开样品</button><button class="primary" id="importHere">${icon(needEdge?'Activity':'Upload',16)} ${button}</button></div></div>`
   $('#pickHere').onclick=()=>$('#pickSample').click()
   $('#importHere').onclick=()=>needEdge?$('#labEdge').focus():$('#uploadExp').click()
   stats.hidden=true
  }
  if(!hasExp&&!hasPred)return diagnose('导入实验谱或理论谱，开始对照')
  try{
   const scans=(p.exp?entries('exp').map((s,i)=>({...s,id:'scan-'+i,label:s.name})):
    sample?sample.scans.map(s=>({id:s.id,label:s.station,date:s.date,rows:fromGrid(s.mu,p.edge),baseline:false})):[])
   const selected=p.exp?scans[0]:scans.find(s=>s.id===p.scan)
   const scanTitle=selected?selected.label+(selected.date?' · '+selected.date:''):'实测均值'
   const data=selected||sample&&{rows:fromGrid(average(sample.scans.map(s=>s.mu)),p.edge),baseline:false}
   const x=data&&grid(data.rows,p.edge,data.baseline)
   const modelSeries=v=>({name:display(v),rows:fromGrid(v.systems[p.material].mu,p.edge)})
   const theories=p.pred?entries('pred'):sample?[modelSeries(primary)]:[]
   if(theories.length&&p.compare==='flat')theories.splice(1,0,{name:'恒定谱 · μ = 1',rows:fromGrid(Array(121).fill(1),p.edge),flat:true})
   else if(sample&&byId(p.compare)&&(p.pred||p.compare!==p.model))theories.splice(1,0,modelSeries(byId(p.compare)))
   const y=theories[0]&&grid(theories[0].rows,p.edge)
   const compare=theories.slice(0,5)
   const values=x&&y?metrics(x,y):null
   const obs=data&&grid(data.rows,p.edge,data.baseline,0,peak)
   const transform=a=>view!=='derivative'?a:a.map((_,i)=>{const l=Math.max(0,i-1),h=Math.min(120,i+1);return (a[h]-a[l])/(.25*(h-l))})
   const shorten=name=>name.length<=29?name:name.slice(0,26)+'…'
   const lines=[]
   if(obs&&view!=='diff')lines.push({name:scanTitle,label:shorten(scanTitle),short:'实测',y:transform(obs),color:'#51e5c5'})
   if(shift){
    try{for(const t of compare)if(!t.flat)grid(t.rows,p.edge,false,shift,peak)}
    catch(ex){err('理论谱没有覆盖平移后的完整能窗，已恢复原始能轴。');shift=0;$('#shift').value=0;$('#delta').textContent='0.00 eV'}
   }
   const comparisons=theories.map(t=>{
    const theory=grid(t.rows,p.edge)
    return {name:t.name,y:theory,values:x?metrics(x,theory):null}
   })
   compare.forEach((t,i)=>{
    const sim=grid(t.rows,p.edge,false,t.flat?0:shift,peak)
    const diff=view==='diff'
    lines.push({name:t.name,label:(diff?'Δ ':'')+shorten(t.name),short:t.flat?(diff?'Δ恒定':'恒定谱'):(diff?'Δ':'理论')+(i?i+1:''),y:diff?sim.map((v,j)=>v-obs[j]):transform(sim),
     color:['#ffbf73','#bab3ff','#fa8eb7','#8fc8ff','#efff90'][i],dash:['7 4','3 4','11 4 3 4','5 3','2 2'][i]})
   })
   const records=scans.map(s=>{
    const a=grid(s.rows,p.edge,s.baseline)
    return {...s,y:a,shown:transform(grid(s.rows,p.edge,s.baseline,0,peak)),mae:y?metrics(a,y).mae:null,flat:mean(a.map(val=>Math.abs(val-1)))}
   })
   const showPeers=records.length>1&&view!=='diff'
   $('#labRange').hidden=!showPeers
   const peers=showPeers&&range!=='none'?records.map(r=>({y:r.shown})):[]
   if(!$('#plot'))box.innerHTML=instrumentFrame()
   draw=()=>instrumentPlot(lines,peers,range==='range',axis==='absolute'?p.edge:0,view,viewport)
   draw()
   last={x,y,lines,values,comparisons,records,scanTitle}
   saveView()
   $('#exportCsv').disabled=false
   stats.hidden=false
   const flat=x&&mean(x.map(val=>Math.abs(val-1)))
   const small=values?`<div class="labnumbers">${[['MAE',values.mae],['RMSE',values.rmse],['重心差 (eV)',values.centroid],['恒定谱 MAE',flat]].map(([label,n])=>`<div><span>${label}</span><strong>${fmt(n,5)}</strong></div>`).join('')}</div>`:''
   const all=records.length>1&&y?mean(records.map(r=>r.mae)):null
   const compareRows=values&&comparisons.length>1?`<div class="methodCompare">${comparisons.map((c,i)=>{
    const max=Math.max(...comparisons.map(row=>row.values.mae))||1
    return `<div><span>${esc(c.name)}</span><div><i style="width:${100*c.values.mae/max}%;background:${i?'#8683d2':'#b9681f'}"></i></div><b>${fmt(c.values.mae,5)}</b></div>`
   }).join('')}${comparisons.length>5?'<p>主图显示前五条理论谱，表中列出所有方法的误差。</p>':''}</div>`:''
   const loses=records.filter(r=>r.mae!==null&&r.mae>r.flat+1e-10).length
   const diagnostic=values&&loses?`<button id="flatCheck" class="plain" aria-pressed="${p.compare==='flat'}">${icon('Activity',16)} ${loses} / ${records.length} 条扫描中，恒定谱误差更小 <span>${p.compare==='flat'?'移除对照':'叠加对照'} ${arrow}</span></button>`:''
   const details=sample&&!p.pred&&!p.exp?`<div class="tools"><a href="#reality/${primary.id}/${primary.id==='M05'?'M07':'M05'}/${p.material}">逐条评分 ${arrow}</a><a href="#architectures/${primary.architecture}/${primary.id}/response?${p.material}">计算图 ${arrow}</a></div>`:''
   stats.innerHTML=`<div class="row"><h2>固定能轴误差</h2>${details}</div>${small}${compareRows}${diagnostic}
    <p>${values?(selected?'所选扫描':'实测均值')+' · +10 至 +40 eV · 窗口均值归一。':'补齐另一条谱即可计算误差。'}${all===null?'':' 逐条 MAE 均值 '+fmt(all,5)+'。'}</p>
    ${p.pred&&p.siteNote?`<p class="siteFoot">${esc(p.siteNote)}</p>`:''}
    ${p.pred&&p.flagged&&!p.job?'<p class="warnbox notice">计算日志含浮点标记，需复核数值稳定性。</p>':''}`
   if($('#flatCheck'))$('#flatCheck').onclick=()=>{p.compare=p.compare==='flat'?'':'flat';inputs();reset();$('#plot')?.scrollIntoView({block:'nearest'})}
   table.hidden=records.length<2
   if(!table.hidden){
    table.innerHTML=instrumentTable(records,selected?.id)
    $$('#labScans tbody tr').forEach(row=>row.onclick=e=>{if(!e.target.closest('button'))row.querySelector('button').click()})
    bind('inspect',i=>{
     if(p.exp)choose('exp',+i)
     else{p.scan=records[i].id;inputs();draft();renderLab()}
     $('#plot')?.scrollIntoView({block:'nearest'})
    })
   }
  }catch(ex){diagnose(ex.message)}
 }
 function loadFile(k,fn){
  const input=$('#'+k)
  input.onchange=safe(async()=>{
   const file=input.files[0]
   if(!file)return
   input.value=''
   if(file.size>(k==='openProject'?64000000:6000000))throw Error('文件过大，请精简后再试。')
   const text=await file.text()
   if(alive())await fn(text,file.name)
  })
 }
 function importSpectra(key,kind){
  const input=$('#'+key),exp=kind==='exp'
  let version=0
  input.onchange=safe(async()=>{
   const files=[...input.files]
   input.value=''
   if(!files.length)return
   if(files.length>32||files.some(f=>f.size>6000000)||files.reduce((n,f)=>n+f.size,0)>24000000)throw Error('每次最多 32 条、单个文件 6 MB、合计 24 MB。')
   const pass=++version,format=$(exp?'#labFormat':'#theoryFmt').value
   const texts=await Promise.all(files.map(f=>f.text()))
   if(!alive()||version!==pass)return
   let edge=p.edge,element=p.absorber
   const imported=texts.map((text,i)=>{
    const name=files[i].name
    try{
     const d=readSpectrum(text,!exp&&/xmu\.dat$/i.test(name)?'xmu':format)
     const symbol=text.match(/^#\s*Element\.symbol:\s*([A-Za-z]+)/im)?.[1]
     const shell=text.match(/^#\s*Element\.edge:\s*(\S+)/im)?.[1]
     if(shell&&shell.toUpperCase()!=='K')throw Error('仅支持 K 边。')
     if(symbol&&!/^[A-Z][a-z]?$/.test(symbol)||symbol&&element&&symbol!==element)throw Error('吸收元素与当前材料不一致。')
     if(d.edge&&!Number.isFinite(d.edge)||d.edge&&d.edge>200000)throw Error('边能量无效。')
     element=element||symbol||''
     edge=edge||d.edge||0
     return {name:name+(d.kind==='fluor'?' · Iᶠ / I₀':d.kind==='trans'?' · ln(I₀ / Iₜ)':''),rows:d.rows,baseline:!!(exp&&d.edge&&d.rows[0][0]<=edge-75)}
    }catch(ex){throw Error(name+' · '+ex.message)}
   })
   if(edge){
    const existing=[...(p.exp?entries('exp'):[]),...(p.pred?entries('pred'):[])]
    for(const s of [...existing,...imported])grid(s.rows,edge,s.baseline)
   }
   const old=p[kind]?entries(kind):[]
   if(imported.length+old.length>32)throw Error('单个项目每类最多 32 条光谱。请保存当前项目后新建。')
   if(!exp)detach()
   const first=imported.shift()
   p[kind]=first.rows;p[kind+'Name']=first.name
   p[exp?'peers':'others']=[...imported,...old]
   if(exp)p.baseline=first.baseline
   p.absorber=element;p.edge=edge
   if($('#labEdge'))$('#labEdge').value=edge||''
   inputs();reset()
  })
 }
 importSpectra('uploadExp','exp')
 importSpectra('uploadPred','pred')
 loadFile('openProject',text=>change(validateProject(JSON.parse(text))))
 $('#labMat').onchange=safe(e=>change(newStudy(byId(p.model),e.target.value)))
 $('#pickSample').onclick=()=>chooseInstrumentSample(p.model,preserve)
 $('#labMethod').onchange=safe(e=>{
  p.model=e.target.value
  if(!p.pred&&p.job)detach()
  if(p.model===p.compare)p.compare=''
  S.active=p.model
  if(!p.pred&&sample&&session.value.startsWith(p.material+' · '))session.value=p.material+' · '+titleOf(p.model)
  inputs();reset()
  for(const a of $$('.subnav a')){
   if(a.hash.startsWith('#spectra/'))a.href='#spectra/'+p.model+'/'+p.material
   if(a.hash.startsWith('#samples/'))a.href='#samples/'+p.material+'/'+p.model
  }
 })
 session.oninput=$('#labNotes').oninput=draft
 $('#saveStudy').onclick=sync
 $('#labRange').onchange=e=>{range=e.target.value;renderLab();draft()}
 $('#labHandoff').onclick=()=>{
  if(!last?.values)return msg('请先准备可比较的实验谱和理论谱。')
  updateName()
  const imported=!!(p.pred||p.exp||p.cif||p.material==='custom'),which=byId(p.model)
  const flat=mean(last.x.map(x=>Math.abs(x-1)))
  const command=['在本地进入 calculation 目录，复核同一项目。只在有权限的本机读取 project.json，切勿上传项目、谱、标识、笔记或路径。',
  'python3 -B tools/build.py','python3 -B tools/ofp.py inspect project.json',
  '报告固定能轴的 MAE、RMSE、重心误差、恒定谱对照和数值告警。不要套用显示平移，不把单谱结果当作全组成绩。',
  imported?'含个人输入。只用本地数据完成核对。':`公开参考为 ${p.material} 的 ${p.absorber} K 边和 ${display(which)}，同时参照 window-control。`].join('\n')
  pop('复算与投稿',`<p>固定能轴 · MAE ${fmt(last.values.mae,5)}　恒定谱 ${fmt(flat,5)}</p>
  <p>下载文件含本机输入与实验笔记，仅用于本地复算。复制的任务不会包含原始数据或文件名。</p>
  <div class="tools"><button class="soft" id="privateProject">${icon('Download')} 下载本机项目</button><button class="primary" id="copyLocal">${icon('Copy')} 复制给 Agent</button></div>
  <details><summary>查看任务说明</summary><pre id="handoffPreview">${esc(command)}</pre></details>
  <h3>准备贡献</h3><p>${imported?'个人输入不能自动作为标准样复算成绩。可先提交新课题，单独核对数据授权与来源。':'原方案与三维标签会带入结果提案。发布成绩还需全组结果、复算脚本及独立复核。'}</p>
  <div class="tools"><a id="toProposal" class="soft" href="${imported?'#join/benchmark':'#join/result/'+which.id}">${imported?'提出新课题':'起草复算提案'} ${arrow}</a>
  <a href="#research/window-control">查看公开对照 ${arrow}</a></div>`)
  $('#privateProject').onclick=()=>save(p,'project')
  $('#copyLocal').onclick=()=>copyToAgent(command)
  $('#toProposal').onclick=e=>{draft()}
 }
 $('#exportStudy').onclick=()=>{updateName();saveView();save(p,'XAS-project-'+p.id)}
 $('#reportStudy').onclick=()=>{
  updateName()
  if(!last?.values)return msg('请先准备实验和理论两条光谱。')
  const m=last.values
  const method=last.comparisons[0].name
  const record=['# '+p.name,'', '**个人分析 · 未进入公开评分**','',
   '实测谱　'+last.scanTitle,
   '','理论谱　'+method,p.siteNote||'','','标称 K 边 '+p.edge+' eV，固定 +10 至 +40 eV。每 0.25 eV 采样一次，窗口均值归一。'+(p.baseline?'实验谱已扣除线性边前背景。':''),
   '','| MAE | RMSE | 重心误差 (eV) |','|---:|---:|---:|','| '+[m.mae,m.rmse,m.centroid].map(x=>fmt(x,6)).join(' | ')+' |',
   '', '恒定谱 MAE　'+fmt(mean(last.x.map(v=>Math.abs(v-1))),6),
   ...(last.comparisons.length>1?['','## 理论方法与所选实测的 MAE',...last.comparisons.map(c=>'- '+c.name+'　'+fmt(c.values.mae,6))]:[]),
   ...(last.records.length>1?['','## 所选理论的逐条 MAE',...last.records.map(c=>'- '+c.label+' '+(c.date||'')+'　'+fmt(c.mae,6))]:[]),
   '',p.flagged?'计算日志出现浮点标记，需独立复核。':'',p.notes].join('\n')
  pop('实验报告',`<p class="noteprose">${esc(record)}</p><div class="tools"><a class="primary" id="downloadReport">下载 Markdown</a><a href="#community/write">社区投稿须知与编辑 ${arrow}</a></div>`)
  // A native, user-initiated download also works after restoring a local project.
  const link=$('#downloadReport')
  const reportURL=URL.createObjectURL(new Blob([record],{type:'text/markdown;charset=utf-8'}))
  link.download='XAS-report-'+p.id+'.md'
  link.href=reportURL
  modal.addEventListener('close',()=>URL.revokeObjectURL(reportURL),{once:true})
 }
 $('#example').onclick=()=>dlText('FeO-example.csv','energy_eV,mu\n'+fromGrid(systems.FeO.scans[0].mu,7112).map(r=>r.join(',')).join('\n'),'text/csv')
 $('#fresh').onclick=safe(()=>change(newStudy(byId(p.model),'custom')))
 $('#exportCsv').onclick=()=>{
  if(!last)return
  const extra=[...last.comparisons.slice(1).map((s,i)=>['calculated_'+(i+2),s.y]),...last.records.map((s,i)=>['scan_'+(i+1),s.y])]
  const header=['energy_eV','experimental','calculated','calculated_minus_experimental',...extra.map(s=>s[0])]
  dlText('XAS-'+p.id+'.csv',header.join(',')+'\n'+Array.from({length:121},(_,i)=>[p.edge+10+i/4,last.x?.[i]??'',last.y?.[i]??'',last.x&&last.y?last.y[i]-last.x[i]:'',...extra.map(s=>s[1][i])].join(',')).join('\n'),'text/csv')
 }
 bind('labview',k=>{view=k;togglePress('labview',k);renderLab();draft()})
 $('#labAxis').onchange=e=>{axis=e.target.value;renderLab();draft()}
 $('#labNorm').onchange=e=>{norm=e.target.value;renderLab();draft()}
 $('#shift').oninput=e=>{shift=+e.target.value;$('#delta').textContent=fmt(shift,2)+' eV';renderLab()}
 $('#zero').onclick=reset
 $('#projectList').onclick=safe(async()=>{
  const entries=store.read(),drafts=labDrafts.drafts()
  const recent=drafts.length?`<h3>本标签页的草稿</h3><div class="saved labRecent">${drafts.map((o,i)=>`<div class="row"><button class="plain" data-resume="${i}">${esc(o.name)} ${arrow}</button><button class="iconbtn" data-forgetdraft="${i}" aria-label="移除草稿">${icon('Trash2')}</button></div>`).join('')}</div>`:''
  pop('我的实验',`<h3>本机保存</h3><div class="saved">${entries.map((o,i)=>`<div class="row"><button class="plain" data-open="${i}">${esc(o.name)} ${arrow}</button><button class="iconbtn" data-remove="${i}" aria-label="删除保存的实验">${icon('Trash2')}</button></div>`).join('')||'<p>还没有保存的项目。</p>'}</div>${recent}${local?'<div class="tools"><a href="#lab/example/co3o4">Co₃O₄ 多位点合成</a><a href="#lab/example/co3o4-single">单个位点对照</a></div>':''}<div id="joblist"></div>`)
  bind('resume',i=>{
   const saved=labDrafts.get(drafts[i].id)
   if(!saved)return msg('该草稿已过期。')
   modal.close();change(saved)
  })
  bind('forgetdraft',(i,el)=>{
   if(el.dataset.confirm!=='yes'){el.dataset.confirm='yes';el.textContent='确认移除';el.className='soft';return}
   labDrafts.forget(drafts[i].id);el.parentElement.remove()
  })
  bind('open',i=>{
   const found=entries[i]
   const duplicate=drafts.some(d=>d.id===found.id)
   modal.close();change(duplicate?{...found,id:labDrafts.id()}:found)
  })
  bind('remove',(i,el)=>{if(el.dataset.confirm!=='yes'){el.dataset.confirm='yes';el.textContent='确认删除';el.className='soft';return}
   store.remove(entries[i].id);if(!drafts.some(d=>d.id===entries[i].id))labDrafts.forget(entries[i].id);el.parentElement.remove()})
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
    const next=saved||{...newStudy(byId(t.model),t.material),edge:t.edge,job:t.id,name:t.name,site:t.site,cif,absorber:t.absorber,weighted:!!t.batch?.length}
    modal.close();change(next)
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
   if(p.pred)branch()
   p.weighted=e.target.checked;detach();inputs();reset();await previewCif()
  })
  $('#absorber').onchange=safe(async e=>{
   const site=+e.target.value,absorber=info.sites[site].element
   if(absorber!==p.absorber){
    return change({...newStudy(byId(p.model),'custom'),name:absorber+' K 边',cif:p.cif,absorber,site})
   }
   if(p.pred)branch()
   p.site=site;p.weighted=false;detach()
   inputs();reset();await previewCif()
  })
  updateButton()
 }
 const activeTask=(value)=>{
  const ids=['labName','labMethod','labMat','labEdge','absorber','weighted','structure','uploadExp','atlasSample','fresh','uploadPred','openProject','projectList','pickSample','labPred','unloadPred']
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
  if(custom)$('#labEdge').oninput=e=>{p.edge=+e.target.value;updateButton();draft();renderLab()}
  if(!runner){
   $('#compute').innerHTML=`<details><summary>本机 FEFF 计算</summary><p>网页直接分析光谱。要从结构计算，请先导出项目并启动本机服务。</p><a href="${docs}workbench.md">本机配置说明 ${out}</a></details>`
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
    const next={...newStudy(byId(p.model),'custom'),name:sample.name+' · '+sample.element+' K',exp:d.rows,edge:d.edge||0,baseline:!!(d.edge&&d.rows[0][0]<=d.edge-75),expName:sample.name+' · 实测',cif:raw.cif,site:index,absorber:sample.element}
    change(next)
   })
  }
  if(custom&&status.cif){
   $('#cifbox').innerHTML=inputFile('structure','导入晶体结构 CIF','.cif')+'<div id="sitebox"></div>'
   loadFile('structure',async (text,name)=>{
    const cifInfo=await jobAPI('check',{cif:text,site:0})
    if(!alive())return
    const index=cifInfo.sites.findIndex(s=>s.element===p.absorber)
    if(p.absorber&&index<0)throw Error('结构中找不到 '+p.absorber+'，请核对材料或新建实验。')
    if(p.pred||p.cif)branch()
    p.cif=text;p.site=Math.max(0,index);p.weighted=false;detach();inputs();reset()
    $('#sitebox').innerHTML=''
    await previewCif()
   })
  }else if(custom)$('#cifbox').innerHTML='<p>安装 Gemmi 后可导入 CIF。</p>'
  $('#runFeff').onclick=safe(async()=>{
   updateName();err('')
   job={};activeTask(true)
   try{
    if(p.pred)branch()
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
 labDrafts.save(p,false);inputs();renderLab();setup().catch(err)
}
