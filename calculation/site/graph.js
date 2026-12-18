'use strict'

const stagesInfo={
 geometry:['结构与位点','Box',['rdinp'],'{Rᵢ, Zᵢ} → {Rᵢ − R₀}','以吸收原子为原点，构造 8 Å 原子团。多重散射只使用指定的 4 Å 范围。','几何预处理仅统计 rdinp，CIF 准备时间未计入。'],
 potential:['有效势','Orbit',['atomic','pot','screen','opconsat'],'Vₑff[ρ] = Vᵢₒₙ + Vᴴ[ρ] + Vˣᶜ[ρ]','原子密度直接叠加，或由自洽循环更新有效势。比较两者需要固定芯空穴和散射求解器。','atomic、pot、screen 和 opconsat 的计时合计，包含停用模块的启动时间。'],
 hole:['芯空穴与相移','Orbit',['xsph'],'Sℓ(E) = exp(2iδℓ(E))','比较无芯空穴与终态规则。芯空穴会影响有效势，xsph 的计时仅覆盖相移和矩阵元环节。','只对照 xsph 运行时间。判断芯空穴的影响需要复算整条链。'],
 response:['多重散射','Network',['fms'],'(I − G₀T) G = G₀','使用传播子和单点散射矩阵求吸收中心的局域响应。可整矩阵分解，或消去环境块。','统计 fms 进程耗时。比较同一物理条件下的三个后端，实际可用组合随自洽设置变化。'],
 spectrum:['吸收谱','Activity',['mkgtr','path','genfmt','ff2x','sfconv'],'μ(E) ∝ −Im ⟨i|D†G(E)D|i⟩','从局域响应得到跃迁截面，输出绝对能量上的吸收谱。只在冻结能区归一化。','统计从 mkgtr 到 sfconv 的五个进程。实验打分独立完成。']
}
const stageKeys=Object.keys(stagesInfo)
const getStage=(v,key)=>components[v.components[key]]
const stageTime=(v,m,key)=>num(v.systems[m].trials.map(t=>stagesInfo[key][2].reduce((a,s)=>a+t.stages[s],0)))
const stageCandidates=(v,key)=>models.filter(r=>stageKeys.every(k=>key===k||v.components[k]===r.components[k]))
function moduleRows(v,key,m){
 const all=stageCandidates(v,key).sort((x,y)=>stageTime(x,m,key)-stageTime(y,m,key))
 const base=all.find(x=>x.components.response==='blas')||v
 return all.map(t=>{
  const diff=Math.max(...t.systems[m].mu.map((x,i)=>Math.abs(x-base.systems[m].mu[i])))
  const tm=stageTime(t,m,key)
  return {t,tm,diff,factor:stageTime(base,m,key)/tm,ref:base}
 })
}
function operating(v){
 return `<div class="tools">${options('architecture','架构',Object.values(architectures).map(a=>[a.id,a.title]),v.architecture)}
 ${options('implementation','方案',models.filter(r=>r.architecture===v.architecture).map(modelChoice),v.id)}</div>`
}
function graphBind(v,key,m,go){
 $('#architecture').onchange=e=>{
  const list=models.filter(t=>t.architecture===e.target.value)
  const best=list.sort((x,y)=>stageKeys.filter(k=>v.components[k]!==x.components[k]).length-stageKeys.filter(k=>v.components[k]!==y.components[k]).length)[0]
  if(best)go(best,key,m);else location.hash='#architectures/'+e.target.value
 }
 $('#implementation').onchange=e=>go(byId(e.target.value),key,m)
 bind('mat',s=>go(v,key,s))
}
function moduleBoard(step,id,mat){
 const v=byId(id)||byId(S.active),m=has(systems,mat)?mat:S.material,key=has(stagesInfo,step)?step:'response'
 S.active=v.id;S.material=m
 const go=(next,s,t)=>location.hash='#modules/'+s+'/'+next.id+'/'+t
 const rows=moduleRows(v,key,m),[stage,_,codes,,,note]=stagesInfo[key],ms=key==='geometry'
 const base=rows[0].ref
 main.innerHTML=subtitle('模块排行',`<a class="soft" href="#join/component/${v.id}/${key}">提议替换</a><a class="primary" href="#reviews/prepare">${icon('GitFork')} 提交实现</a>`,'FEFF10　/　同条件比较')+
 `<section class="panel"><div class="row">${operating(v)}${segments('mat',[['FeO','FeO'],['Pd','Pd']],m)}</div>
 <div class="stagebar">${stageKeys.map(k=>`<button data-module="${k}" class="${k===key?'active':''}">${icon(stagesInfo[k][1])} ${stagesInfo[k][0]}</button>`).join('')}</div>
 <div class="row"><h2>${stage} · ${m}</h2><a href="#architectures/${v.architecture}/${v.id}/${key}">在计算图查看 ${arrow}</a></div>
 <div class="scroll"><table class="benchmarktable"><thead><tr><th>实现</th><th>模块耗时 ↓</th><th>相对基准</th><th>整链耗时</th><th>整谱 MAE</th><th>${key==='response'?'最大谱差':'相对基准 ΔMAE'}</th></tr></thead>
 <tbody>${rows.map(({t,tm,diff,factor,ref})=>`<tr><td><a href="#architectures/${t.architecture}/${t.id}/${key}">${esc(getStage(t,key).name)} ${out}</a></td>
 <td><b>${fmt(tm*(ms?1000:1),3)} ${ms?'ms':'s'}</b><i class="track" style="--share:${tm/rows.at(-1).tm*100}%"></i></td>
 <td>${t===ref?'基准':fmt(factor,3)+'×'}</td><td>${fmt(stat(t,m).seconds)} s</td><td>${fmt(stat(t,m).error,6)}</td>
 <td>${key==='response'?diff.toExponential(2):moveMetric(stat(t,m).error-stat(ref,m).error,'',6)}</td></tr>`).join('')}</tbody></table></div>
 <div class="toolbar"><span>${rows.length===1?'本组只有一种实现，尚无同条件对照。':'固定其他组件，三轮取中位数。基准为 '+getStage(base,key).name+'。'}</span>
 <a href="#software/${stageProcess[key]}/${v.id}/${m}?tab=review">源码与验收 ${arrow}</a></div>
 <details><summary>计时边界与单次结果</summary><p>${note} 时间波动与中间浮点标记仍需独立核查。</p>${rows.map(({t})=>`<p>${display(t)}　${t.systems[m].trials.map(tr=>fmt(codes.reduce((n,c)=>n+tr.stages[c],0),5)+' s').join('　')}</p>`).join('')}</details></section>
 <section class="panel related"><h2>模块维护</h2><div id="shortlist">${rows.map(({t})=>maintenance(t,key)).join('')}</div></section>`
 graphBind(v,key,m,go);bind('module',k=>go(v,k,m))
}
function maintenance(v,key){
 const comp=getStage(v,key)
 return `<div class="maint"><strong>${esc(comp.name)}</strong><span>${esc(comp.language)}</span>
 <div class="tools"><a href="${tree}components/${v.components[key]}.json">接口 ${out}</a>
 <a href="${repo}/commits/main/calculation/components/${v.components[key]}.json">修订记录 ${out}</a>
 <a href="${issueUrl('component',{title:'[component] '+comp.name,target:stagesInfo[key][0],algorithm:display(v),systems:'FeO, Pd',observable:'吸收谱 μ(E)',parents:v.id+'@'+v.sha256})}">报告问题 ${out}</a></div></div>`
}
function architecture(id,model,step){
 const [node,material]=(step||'response').split('?')
 const m=has(systems,material)?material:S.material
 const a=architectures[has(architectures,id)?id:byId(S.active).architecture]
 const group=models.filter(t=>t.architecture===a.id)
 const v=group.find(t=>t.id===(model||S.active))||group[0]
 if(!v){
  main.innerHTML=subtitle(esc(a.title))+'<section class="panel"><h2>待复算的架构提案</h2><p>'+esc(a.hypothesis)+'</p>'+a.stages.map(s=>'<div class="inforow"><b>'+esc(s.title)+'</b><span>'+esc(s.inputs.join(' + '))+' → '+esc(s.output)+'</span></div>').join('')+'</section>'
  return
 }
 S.active=v.id;S.material=m
 const key=has(stagesInfo,node)?node:'response',s=a.stages.find(t=>t.id===key),c=getStage(v,key),meta=stagesInfo[key]
 const url=(t,k,mat)=>'#architectures/'+t.architecture+'/'+t.id+'/'+k+'?'+mat
 history.replaceState(null,'',url(v,key,m))
 const total=stat(v,m).seconds,inline=moduleRows(v,key,m)
 const run=`<a class="primary" href="#submit/${v.id}/${m}">${icon('GitBranch',16)} 创建分支</a>`
 main.innerHTML=subtitle('计算图',`<a class="soft" href="#design/${a.id}">${icon('GitFork')} 设计新架构</a>${run}`,'XAS　/　FEFF10')+
 `<section class="panel composer"><div class="row">${operating(v)}${segments('mat',[['FeO','FeO'],['Pd','Pd']],m)}</div>
 <div class="graphlayout"><div class="workflow"><div class="floatrow"><div class="tools"><button class="iconbtn" id="zoomout" aria-label="缩小">${icon('ZoomOut')}</button><button id="fit" class="iconbtn" aria-label="适应画布">${icon('Maximize2')}</button><button class="iconbtn" id="zoomin" aria-label="放大">${icon('ZoomIn')}</button></div><button class="iconbtn" id="arrange" aria-label="重置布局">${icon('RotateCcw')}</button></div>
 <div class="stageview"><div id="plane"><svg viewBox="0 0 790 510" class="links"></svg>
 ${a.stages.map(t=>{
  const [name,ico]=stagesInfo[t.id],k=t.id,active=k===key,sec=stageTime(v,m,k)
  return `<button class="way ${active?'on':''}" data-node="${k}" aria-pressed="${active}">
  <span class="name">${icon(ico,20)}${name}</span><b>${esc(getStage(v,k).name)}</b>
  <span class="row"><span>${fmt(sec,3)} s</span><span>${fmt(sec/total*100,1)}%</span></span><i style="--share:${sec/total*100}%"></i></button>`
 }).join('')}
 <a class="way terminal" data-node="experiment" href="#reality/${v.id}/${v.id==='M05'?'M07':'M05'}/${m}"><span class="name">${icon('FlaskConical')}实验验证</span><b>${m} · ${systems[m].scans.length} 条实验谱</b><span>MAE　${fmt(stat(v,m).error,6)}　↗</span></a>
 </div></div>
 <div class="canvaslegend"><span>拖动节点 · 单击更换实现</span><b>整链 ${fmt(total)} s</b></div></div>
 <aside class="nodeInspect"><div class="row"><h2>${meta[0]}</h2>${tag(c.language,'light')}</div>
 <div class="stagebody"><b>${esc(c.name)}</b><div class="eq">${key==='potential'&&!a.feedback.length?'ρ(r) ≈ Σᵢ ρᵢ(r − Rᵢ)':meta[3]}</div>
 <p>${meta[4]}</p>${key==='potential'&&a.feedback.length?'<p>电荷密度反馈 · SCF 收敛，上限 35 轮。</p>':''}</div>
 <div class="row"><h3>同条件实现</h3><a href="#modules/${key}/${v.id}/${m}">模块排行 ${arrow}</a></div>
 ${inline.map(({t,tm})=>`<a class="switchimpl ${v===t?'active':''}" href="${url(t,key,m)}"><span>${esc(getStage(t,key).name)}</span><b>${fmt(tm)} s ${v===t?icon('Check',16):icon('ChevronRight',16)}</b></a>`).join('')}
 <a class="cmd" href="#software/${stageProcess[key]}/${v.id}/${m}">源码与调用 ${arrow}</a>
 <div class="tools footactions"><a class="primary" href="#join/component/${v.id}/${key}">${icon('GitFork',17)} 提议替换</a><a href="#history/${v.id}">版本对照 ${out}</a><button id="copyNode" class="plain">${icon('Copy')} 复制给 Agent</button></div>
 </aside></div>
 <details class="specmeta"><summary>接口、验收与维护</summary><div class="specgrid">
 <div><h3>数据依赖</h3><p>${esc(s.inputs.join(' + '))} → ${esc(s.output)}</p><code>${esc(c.entry)}</code></div><div><h3>验收条件</h3><p>${esc(c.check)}</p><a href="${docs}reality.md">完整标准 ${out}</a></div>${maintenance(v,key)}</div></details></section>
 <div class="duo"><section class="panel pale"><div class="row"><h2>${m} · 吸收位点</h2>${segments('geom',[['local','局域'],['cell','晶胞']],'local')}</div>
 <svg class="map3d" tabindex="0" aria-label="可拖动旋转的三维结构"></svg><div class="tools"><button class="soft" id="showPath" aria-pressed="false">几何路径</button><button class="plain" id="rotate">旋转</button><button class="plain" id="reset">复位</button></div><p id="dist"></p></section>
 ${runtime(v,m)}</div>
 ${m==='FeO'?'<details class="panel extra" id="probe"><summary>温度、缺氧与磁序对照</summary><div id="study"></div></details>':''}`
 $('#copyNode').onclick=()=>copyStudy(studiesDB().plans['window-control'],`复核 ${m} K 边的 ${display(v)} 方案中“${meta[0]}”模块。实现 ${c.name}；输入 ${s.inputs.join('、')}，输出 ${s.output}。按 ${c.check} 验收。请对照同物理假设下的完整流程，单独报告该模块占时。`)
 graphBind(v,key,m,(v,k,s)=>location.hash=url(v,k,s))
 lattice(m)
 if($('#probe'))$('#probe').ontoggle=()=>{if($('#probe')?.open)study('thermal')}
 const diagram=wireGraph(a,key,v,m,url)
 draw=()=>{diagram();if($('#conv'))mini($('#conv'),[v.systems[m].trials.find(t=>t.wall===total).scf.map(x=>Math.log10(Math.max(x,.00001)))])}
 draw()
}
function wireGraph(a,selected,v,m,url){
 const view=$('.stageview'),plane=$('#plane'),svg=$('.links')
 const compact=innerWidth<630,W=compact?505:790,H=compact?596:510
 svg.setAttribute('viewBox','0 0 '+W+' '+H)
 plane.style.width=W+'px';plane.style.height=H+'px'
 const pos=()=>compact?{geometry:[13,12],potential:[282,12],hole:[282,231],response:[13,231],spectrum:[13,452],experiment:[282,452]}:({geometry:[20,60],potential:[290,60],hole:[560,60],response:[560,309],spectrum:[290,309],experiment:[20,309]})
 let points=pos(),zoom=1,tx=0,ty=0,moving=null,changed=false,scale=1
 const name='ofp-graph-layout-3'+(compact?'-mobile':'')
 try{const saved=JSON.parse(localStorage.getItem(name));if(saved&&Object.keys(points).every(k=>saved[k]?.length===2&&saved[k].every(Number.isFinite)))points=saved}catch{}
 const link=(from,to,source)=>{
  const [x,y]=points[from],[u,w]=points[to],focus=from===selected||to===selected
  const k=from===to?2:focus?1:0
  let d,caption=''
  if(from===to){
   d=`M${x+158} ${y+128}v27q0 11 -12 11h-82q-12 0 -12 -11v-27`
   caption=label(x+105,y+190,'ρ · 自洽反馈','middle','flowtext')
  }else if(compact&&source==='phases'&&to==='spectrum'){
   d=`M${x+50} ${y+128}V${y+151}Q${x+50} ${y+173} ${x+30} ${y+173}H${u+175}Q${u+153} ${y+173} ${u+153} ${y+195}V${w}`
   caption=label(x-25,y+160,'相移','middle','flowtext')
  }else if(compact&&source==='sites'&&to==='response'){
   d=`M${x+93} ${y+128}C${x+93} ${y+167} ${u+93} ${w-39} ${u+93} ${w}`
   caption=label(x+105,y+177,'位点坐标','start','flowtext')
  }else if(source==='sites'&&to==='response'){
   d=`M${x+103} ${y+128}V${y+206}Q${x+103} ${y+220} ${x+120} ${y+220}H${u+90}Q${u+105} ${y+220} ${u+105} ${y+233}V${w}`
   caption=label(x+190,y+212,'位点坐标','middle','flowtext')
  }else if(source==='phases'&&to==='spectrum'){
   d=`M${x+54} ${y+128}V${y+147}Q${x+54} ${y+164} ${x+37} ${y+164}H${u+193}Q${u+175} ${y+164} ${u+175} ${y+183}V${w}`
   caption=label(x-15,y+155,'相移','middle','flowtext')
  }else if(Math.abs(x-u)<Math.abs(w-y)){
   const r=y<w,start=r?y+128:y,end=r?w:w+128,mid=(start+end)/2,offset=compact?(from==='potential'?191:45):173
   d=`M${x+offset} ${start}C${x+offset} ${mid} ${u+offset} ${mid} ${u+offset} ${end}`
  }else{
   const right=x<u,start=right?x+210:x,end=right?u:u+210,mid=(start+end)/2
   d=`M${start} ${y+64}C${mid} ${y+64} ${mid} ${w+64} ${end} ${w+64}`
  }
  return `<path class="link l${k}" d="${d}" marker-end="url(#end${k})"><title>${esc(source)}</title></path>`+caption
 }
 function wire(){
  for(const el of $$('[data-node]')){
   const [x,y]=points[el.dataset.node];el.style.transform='translate('+x+'px,'+y+'px)'
  }
  let html=['#98a6ba','#225ef9','#168362'].map((color,i)=>`<marker id="end${i}" markerWidth="6" markerHeight="6" refX="5.8" refY="3" orient="auto"><path fill="${color}" d="M0 0L6 3L0 6Z"/></marker>`).join('')
  for(const t of a.stages)for(const input of t.inputs){
   const src=a.stages.find(s=>s.output===input)
   if(src)html+=link(src.id,t.id,input)
  }
  for(const f of a.feedback)html+=link(f.stage,f.stage,f.state)
  svg.innerHTML=html+link('spectrum','experiment','μ(E)')
 }
 function layout(){
  if(compact!==(innerWidth<630)){architecture(a.id,v.id,selected+'?'+m);$('.title').insertAdjacentHTML('afterend',methodsNav('architectures'));return}
  scale=Math.min(view.clientWidth/W,view.clientHeight/H)*zoom
  plane.style.transform='translate('+(tx+(view.clientWidth-W*scale)/2)+'px,'+(ty+(view.clientHeight-H*scale)/2)+'px) scale('+scale+')'
 }
 const reset=()=>{tx=ty=0;zoom=1;layout()}
 $('#fit').onclick=reset
 $('#zoomin').onclick=()=>{zoom=Math.min(3.3,zoom*1.25);layout()}
 $('#zoomout').onclick=()=>{zoom=Math.max(.65,zoom/1.25);layout()}
 $('#arrange').onclick=()=>{points=pos();try{localStorage.removeItem(name)}catch{}wire();reset()}
 view.onpointerdown=e=>{
  const el=e.target.closest('[data-node]'),k=el?.dataset.node
  changed=false;moving={id:k,x:e.clientX,y:e.clientY,a:k?points[k]:[tx,ty]}
 }
 view.onpointermove=e=>{
  if(!moving)return
  const {x,y,id,a}=moving,dx=e.clientX-x,dy=e.clientY-y
  if(Math.hypot(dx,dy)<5)return
  changed=true;view.setPointerCapture(e.pointerId)
  if(!id){tx=a[0]+dx;ty=a[1]+dy;layout();return}
  points[id]=[Math.max(0,Math.min(W-210,a[0]+dx/scale)),Math.max(0,Math.min(H-132,a[1]+dy/scale))]
  wire()
 }
 view.onpointerup=view.onpointercancel=()=>{moving=null;if(changed)try{localStorage.setItem(name,JSON.stringify(points))}catch{}}
 bind('node',(k,el)=>{
  if(changed){changed=false;return}
  if(k!=='experiment')location.hash=url(v,k,m)
  if(k!=='experiment'&&innerWidth<900)requestAnimationFrame(()=>$('.nodeInspect')?.scrollIntoView())
 })
 wire();return layout
}

function designGraph(start){
 const origin=has(architectures,start)?architectures[start]:architectures[byId(S.active).architecture]
 const draftKey='ofp.graph.'+origin.id
 let {a,extras}=localRead(draftKey,null)||{a:{...structuredClone(origin),id:'',title:origin.title+' · 分支'},extras:[]}
 let index=0
 const word=x=>/^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$/.test(x)
 const valid=x=>typeof x==='string'&&x.trim()&&x.length<=500&&!/[<>]/.test(x)
 const check=()=>{
  if(!word(a.id)||has(architectures,a.id))return '请填写独立的英文架构标识，可含数字、点、连字符或下划线。'
  if(![a.title,a.method,a.experiment,a.hypothesis].every(valid))return '请填写完整的架构信息，避免使用尖括号。'
  const outputs=new Set(['structure']),ids=new Set()
  for(const n of a.stages){
   if(!word(n.id)||ids.has(n.id)||!valid(n.title))return '节点需要唯一的英文标识和可读名称。'
   if(!word(n.output)||outputs.has(n.output))return n.title+' 的输出名称无效或重复。'
   if(!n.inputs.length||n.inputs.some(x=>!outputs.has(x)))return n.title+' 必须只依赖上游已有输出。'
   if(!n.options.length)return n.title+' 尚未选择实现。'
   outputs.add(n.output);ids.add(n.id)
  }
  const used=new Set(['mu'])
  for(const n of [...a.stages].reverse()){
   if(!used.has(n.output))return n.title+' 尚未接入最终吸收谱 mu。'
   used.delete(n.output);n.inputs.forEach(t=>used.add(t))
  }
  if(!used.has('structure')||used.size>1)return '请连通 structure 与 mu。'
  if(a.feedback.some(f=>!ids.has(f.stage)||![f.state,f.stop].every(valid)))return '反馈需要指定状态与停止条件。'
  return ''
 }
 const box=(label,name,value,max=500)=>`<label>${label}<input id="${name}" value="${esc(value)}" maxlength="${max}" autocomplete="off"></label>`
 main.innerHTML=subtitle('架构设计',`<a class="soft" href="#reviews/design">通用架构投稿 ${arrow}</a><a class="soft" href="#architectures/${origin.id}">返回计算图</a><button class="primary" id="validateGraph">${icon('Check')} 校验并导出</button>`,'XAS　/　'+esc(origin.title))+
 `<section class="panel designbase"><div class="designfields">${box('架构名称','titleInput',a.title)}${box('新版本标识','idInput',a.id,64)}${box('算法或方法','methodInput',a.method)}${box('实验条件','experimentInput',a.experiment)}</div>
 <label>研究假设<input id="hypothesisInput" maxlength="500" value="${esc(a.hypothesis)}"></label><div class="row"><span id="designstate" role="status">草稿保存在当前浏览器</span><button class="plain" id="restartGraph">${icon('RotateCcw')} 恢复原图</button></div></section>
 <div class="designer related"><section class="panel"><div class="row"><h2>计算步骤</h2><button class="plain" id="insertStage">${icon('Plus')} 插入节点</button></div><div id="stageList"></div></section>
 <section class="panel" id="detailsStage"></section></div>`
 function persist(){
  if(localWrite(draftKey,{a,extras}))$('#designstate').textContent='已保存本地草稿'
  list()
 }
 function list(){
  $('#stageList').innerHTML=a.stages.map((n,i)=>`<button data-stepindex="${i}" class="draftstage ${i===index?'editing':''}"><b>${esc(n.title||'未命名节点')}</b>
   <span>${esc(n.inputs.join(' + ')||'待连接')} → ${esc(n.output||'待定义')}</span>
   ${a.feedback.some(f=>f.stage===n.id)?tag('循环','green'):''}</button>`).join('')
  bind('stepindex',i=>{index=+i;edit()})
 }
 function edit(){
  list()
  const n=a.stages[index],loop=a.feedback.find(f=>f.stage===n.id)
  const ports=['structure',...a.stages.slice(0,index).map(t=>t.output)]
  const choices=[...Object.values(components),...extras].filter(c=>c.stage===n.id)
  const checkbox=(k,val,label,sel)=>`<label class="inline"><input type="checkbox" data-${k}="${esc(val)}" ${sel?'checked':''}> ${esc(label)}</label>`
  $('#detailsStage').innerHTML=`<div class="row"><h2>节点与依赖</h2><button class="plain" id="dropNode" ${a.stages.length===1?'disabled':''}>移除节点</button></div>
   <div class="formgrid">${box('节点名称','nodeTitle',n.title)}${box('接口标识','nodeID',n.id,64)}</div>
   <h3>依赖输入</h3><div class="tools">${ports.map(t=>checkbox('port',t,t,n.inputs.includes(t))).join('')}</div>
   ${box('输出名称','nodeOut',n.output,64)}
   <h3>可用实现</h3><div class="tools">${choices.map(t=>checkbox('impl',t.id,t.name+' · '+t.language,n.options.includes(t.id))).join('')}<button class="plain" id="createImpl">新增实现 ＋</button></div>
   <h3>自洽与迭代</h3><label class="inline"><input id="enableLoop" type="checkbox" ${loop?'checked':''}> 允许节点反馈</label>
   ${loop?box('反馈状态','loopName',loop.state)+box('停止条件','stop',loop.stop):''}
   <p>节点按执行顺序排列。首个输入为 structure，最终输出为 mu。修改接口标识将解除已选实现。</p>`
  $('#nodeTitle').oninput=e=>{n.title=e.target.value;persist()}
  $('#nodeID').onchange=e=>{
   if(a.stages.some(t=>t!==n&&t.id===e.target.value)||!word(e.target.value)){msg('接口标识无效或重复');edit();return}
   n.id=e.target.value;n.options=[];if(loop)loop.stage=n.id;persist();edit()
  }
  $('#nodeOut').onchange=e=>{
   const value=e.target.value
   if(!word(value)||value==='structure'||a.stages.some(t=>t!==n&&t.output===value)){msg('输出名称无效或重复');edit();return}
   for(const x of a.stages.slice(index+1))x.inputs=x.inputs.map(t=>t===n.output?value:t)
   n.output=value;persist();edit()
  }
  for(const [attr,prop] of [['port','inputs'],['impl','options']]){
   for(const el of $$('[data-'+attr+']'))el.onchange=()=>{
    n[prop]=$$('[data-'+attr+']:checked').map(e=>e.dataset[attr]);persist()
   }
  }
  $('#enableLoop').onchange=e=>{
   a.feedback=a.feedback.filter(f=>f.stage!==n.id)
   if(e.target.checked)a.feedback.push({stage:n.id,state:'',stop:''})
   persist();edit()
  }
  if(loop){
   $('#loopName').oninput=e=>{loop.state=e.target.value;persist()}
   $('#stop').oninput=e=>{loop.stop=e.target.value;persist()}
  }
  $('#dropNode').onclick=()=>{
   a.stages.splice(index,1)
   a.feedback=a.feedback.filter(f=>f.stage!==n.id)
   for(const t of a.stages)t.inputs=t.inputs.filter(k=>k!==n.output)
   index=Math.max(index-1,0);persist();edit()
  }
  $('#createImpl').onclick=()=>{
   if(!word(n.id))return msg('请先填写接口标识。')
   const attrs={id:'实现标识',name:'名称',language:'语言或数值库',entry:'源码入口',description:'物理与数值方案',check:'验收条件'}
   pop('登记组件',`<form id="implForm">${Object.entries(attrs).map(([k,t])=>box(t,'impl_'+k,'',k==='id'?64:500)).join('')}<button class="primary">添加到图中</button><p id="implError" role="alert"></p></form>`)
   $('#implForm').onsubmit=e=>{
    e.preventDefault()
    const c=Object.fromEntries(Object.keys(attrs).map(k=>[k,$('#impl_'+k).value.trim()]))
    if(!Object.values(c).every(valid)||!word(c.id)||has(components,c.id)||extras.some(t=>t.id===c.id)){
     $('#implError').textContent='请填全字段，并使用唯一的英文标识。';return
    }
    extras.push({...c,stage:n.id});n.options.push(c.id);modal.close();persist();edit()
   }
  }
 }
 $('#insertStage').onclick=()=>{
  let i=1
  while(a.stages.some(t=>t.id==='stage-'+i||t.output==='value-'+i))i++
  const before=index===a.stages.length-1
  const upstream=before?a.stages[index].inputs.slice():[a.stages[index].output]
  if(!before)index++
  a.stages.splice(index,0,{id:'stage-'+i,title:'新节点',inputs:upstream,output:'value-'+i,options:[]})
  a.stages[index+1].inputs.push('value-'+i)
  persist();edit()
 }
 for(const k of ['id','title','method','experiment','hypothesis'])$('#'+k+'Input').oninput=e=>{a[k]=e.target.value.trim();persist()}
 $('#restartGraph').onclick=e=>{
  if(e.currentTarget.dataset.confirm!=='yes'){e.currentTarget.textContent='确认清除这份草稿';e.currentTarget.dataset.confirm='yes';return}
  localStorage.removeItem(draftKey);designGraph(origin.id)
 }
 $('#validateGraph').onclick=()=>{
  const error=check()
  if(error){$('#designstate').textContent=error;msg(error);return}
  const files=[a,...extras.filter(c=>a.stages.some(t=>t.options.includes(c.id)))]
  pop('计算图结构检查通过',`<p>下载图的声明和新增的组件接口。与实现代码、实验对照和验收提案一起提交。</p>
  ${files.map((x,i)=>`<button class="cmd" data-graphfile="${i}">${i?'components':'architectures'}/${esc(x.id)}.json ${icon('Download')}</button>`).join('')}
  <a class="soft" href="#reviews/prepare">提交架构代码</a><a class="primary" href="#join/architecture/xas-k">填写验收提案 ${arrow}</a>`)
  bind('graphfile',i=>save(files[i],files[i].id))
 }
 edit()
}
