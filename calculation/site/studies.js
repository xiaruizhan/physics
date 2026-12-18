'use strict'
// Each displayed research result has a sealed receipt. A submission never confers approval.
const studiesDB=()=>DB.research
const planList=()=>Object.values(studiesDB().plans)
function homeActivity(){
 const entries=Object.values(studiesDB().records)
 const links=`<a href="#research">全部项目 ${arrow}</a>`
 return `<div class="duo worklinks"><section class="panel"><div class="row"><h2>研究进展</h2>${links}</div>
 ${planList().map(p=>`<a href="#research/${p.id}" class="cmd">${esc(p.title)} ${tag(entries.some(r=>r.plan===p.id)?'待复验':'计划','light')}</a>`).join('')}</section>
 <section class="panel"><div class="row"><h2>开放问题</h2><a href="#community/open">查看题目 ${arrow}</a></div>
 <a class="cmd" href="#controls/Pd/M07">Pd 的谱形误差来自哪里？ ${arrow}</a>
 <a class="cmd" href="#samples/FeO/M07">FeO 的跨站差异有多大？ ${arrow}</a>
 <a class="cmd" href="#modules/potential/M07/FeO">自洽势可以减少多少耗时？ ${arrow}</a></section></div>`
}
function studyBar(selected){
 return subnav([['research','研究项目'],['researchers','研究者'],['community','研究记录'],['community/proposals','提案'],['community/github','讨论']],selected)
}
function peopleBoard(author){
 const {people,records,plans}=studiesDB()
 const list=Object.values(people).map(p=>({...p,runs:Object.values(records).filter(t=>t.author===p.id),verified:0}))
 list.sort((a,b)=>b.verified-a.verified||a.id.localeCompare(b.id))
 const user=list.find(t=>t.id===author)||list[0]
 main.innerHTML=subtitle('研究者榜',`<a href="#research" class="primary">研究项目 ${arrow}</a>`,'社区　/　独立复验成果')+
 `<div class="researchboard"><section class="panel"><div class="row"><h2>XAS 研究者</h2>${tag('按独立复验成果排序','light')}</div>
 <div class="scroll"><table class="people"><thead><tr><th>排名</th><th>研究者</th><th>登记研究</th><th>待复验</th><th>独立通过</th></tr></thead><tbody>
 ${list.map(t=>`<tr><td>${list.findIndex(q=>q.verified===t.verified)+1}</td><td><a href="#researchers/${t.id}">${esc(t.id)}</a></td><td>${new Set(t.runs.map(r=>r.plan)).size}</td><td>${t.runs.length}</td><td>${t.verified}</td></tr>`).join('')}</tbody></table></div>
 <details><summary>排名规则</summary><p>仅独立通过的成果计入排序。同分并列，同一研究只计一次。当前开发版未开放晋级。登记人经仓库维护者确认，研究提交、个人复算和计算速度均不增加独立通过数。</p></details></section>
 <aside class="panel profile"><div class="row"><span class="seal">${esc(user.id[0].toUpperCase())}</span><a href="https://github.com/${user.id}">GitHub ${out}</a></div>
 <h2>${esc(user.id)}</h2><p>${esc(user.role)}</p><strong>${esc(user.project)}</strong></aside></div>
 <section class="panel related"><h2>研究贡献</h2>${user.runs.map(r=>`<a class="cmd" href="#research/${r.plan}">${esc(plans[r.plan].title)} ${tag('待独立复验','amber')}</a>`).join('')||'<p>暂无已登记的运行。</p>'}</section>`
}
function agentText(p){
 const localData=p.access==='local'
 return [p.title,p.hypothesis,`方法　${p.tags.algorithm}　体系　${p.tags.systems.join('、')}　物理量　${p.tags.observable}`,
 p.condition,`计算预算 ${p.budget} 秒。保留失败和未覆盖项，严禁逐条利用目标拟合能移、修改冻结记录或自批结果。`,
 `读取 ${tree}research/plans/${p.id}.json，进入 calculation 目录。`,
 'python3 -B tools/build.py',`python3 -B tools/ofp.py plan ${p.id}`,
 localData?'仅使用获授权的本机资源。ATLAS 和 WORKSPACE 分别指向 Atlas 所在数据根目录与私人研究目录。请先阅读研究说明并核实依赖。':'本任务仅需 Python 标准库与公开快照。',
 `python3 -B tools/ofp.py run ${p.id} --author ${p.author} --agent Agent${localData?' --atlas "$ATLAS" --workspace "$WORKSPACE"':''}`,
 '用上一步返回的相对路径替换 RECEIPT，执行 python3 -B tools/ofp.py verify RECEIPT。',
 '回传结果、摘要、限制和下一项可证伪实验。请勿发送原始样品或本机路径，未经授权不提交仓库。'].join('\n')
}
function copyStudy(p){
 const snippet=agentText(p)
 const show=()=>{
  pop('复制给 Agent','<textarea id="agentPrompt" readonly rows="14" aria-label="Agent 任务">'+esc(snippet)+'</textarea><p>已选中任务说明，使用系统复制快捷键即可。</p>')
  $('#agentPrompt').select()
 }
 if(!navigator.clipboard)return show()
 navigator.clipboard.writeText(snippet).then(()=>msg('已复制研究任务与复算命令'),show)
}
function studyActions(p){
 return `<button id="copyStudy" class="primary">${icon('Copy')} 复制给 Agent</button><button id="studyFile" class="soft">${icon('Download')} 研究计划</button>`
}
function attachStudy(p){
 $('#copyStudy').onclick=()=>copyStudy(p)
 $('#studyFile').onclick=()=>save(p,p.id)
}
function friendly(v){
 return models.find(t=>t.variant===v)?display(models.find(t=>t.variant===v)):String(v)
}
function evidenceTable(t){
 return `<section class="panel related"><h2>${esc(t.title)}</h2><div class="scroll"><table class="people evidenceTable"><thead><tr>${t.headers.map(h=>'<th>'+esc(h)+'</th>').join('')}</tr></thead><tbody>
 ${t.rows.map(row=>'<tr>'+row.map(x=>'<td>'+esc(friendly(x))+'</td>').join('')+'</tr>').join('')}</tbody></table></div></section>`
}
function studySummary(r){
 if(!r)return '待运行'
 const o=r.output
 if(r.plan==='atlas-residuals')return '正确配对优于错配，仍需对照恒定谱'
 if(r.plan==='window-control')return '全部开发方案均未胜过恒定谱'
 if(r.plan==='cluster-response')return '网格误差仍会影响物理判断'
 if(r.plan==='scf-density')return 'Pd 迭代减少，FeO 迭代增加'
 return o.finding
}
function studyMini(r){
 if(!r)return ''
 const o=r.output
 let arrays=o.profiles?[o.profiles[0].lines[1]]:o.fieldProfiles?Object.values(o.fieldProfiles[0].lines):null
 if(!arrays){
  const scores=o.tables[0].rows.map(row=>+row[r.plan==='scf-density'?4:3])
  if(!scores.every(Number.isFinite))return ''
  const step=120/scores.length
  return `<svg viewBox="0 0 120 48" aria-hidden="true">${scores.map((v,i)=>`<rect x="${i*step+2}" width="${step-5}" y="${45-42*v/Math.max(...scores)}" height="${42*v/Math.max(...scores)}" rx="2" fill="${i%2?'#4576df':'#a0b9f0'}"/>`).join('')}</svg>`
 }
 const lo=Math.min(...arrays.flat()),hi=Math.max(...arrays.flat())
 return `<svg viewBox="0 0 120 48" aria-hidden="true">${arrays.map((t,i)=>`<path d="${line(t,j=>2+116*j/(t.length-1),v=>45-40*(v-lo)/(hi-lo||1))}" stroke="${['#2860df','#13a185','#dc873d'][i]}" fill="none" stroke-width="1.6"/>`).join('')}</svg>`
}
function studyVisual(r){
 const o=r.output
 if(o.profiles||o.fieldProfiles){
  const atlas=!!o.profiles,lines=o.profiles||o.fieldProfiles
  return `<section class="panel viz related"><div class="row"><h2>${atlas?'理论减实验':'偶极投影谱密度'}</h2>
  ${segments('plotgroup',lines.map((t,i)=>[String(i),t.label]),'0')}</div>
  <div class="plotkey"></div>
  <svg id="evidencePlot" tabindex="0" role="img" aria-label="使用左右箭头查看逐点数据"></svg>
  <output id="plotValues"></output>
  <div class="axisNote">${atlas?'相对各自首峰的能量 (eV) · 阴影为中间 50% 组合':'相对模型真空势的能量 (eV) · 归一化均值为 1'}</div></section>
  ${atlas?`<section class="panel related"><div class="row"><h2>Atlas 数据覆盖</h2>
  ${options('elementPick','吸收元素',[...new Set(o.coverage.map(x=>x[0].split('|')[0]))].filter(k=>/^[A-Z][a-z]?$/.test(k)).map(k=>[k,k]),'Fe')}</div>
  <div id="elementCounts"></div><details><summary>如何使用这些数据</summary><p>主目录与 MP 中可读且未列入复核的 XAS 系列曲线。条目可能重复，包含多种技术、处理与归一化方式。实验和理论两列的数量不能推算可配对样品数。</p></details></section>`:''}`
 }
 const scf=r.plan==='scf-density'
 if(!scf&&r.plan!=='window-control')return ''
 return `<section class="panel related viz"><div class="row"><h2>${scf?'新旧求解器对照':'开发集与负对照'}</h2>
 ${segments('measure',scf?[['4','全程耗时'],['2','迭代次数'],['5','实验误差']]:[['3','材料等权'],['1','FeO'],['2','Pd']],scf?'4':'3')}</div>
 <div id="researchBars"></div></section>`
}
function connectVisual(r){
 const o=r.output
 if($('#researchBars')){
  function redraw(k){
   togglePress('measure',k)
   const rows=o.tables[0].rows,m=Math.max(...rows.map(row=>+row[k])),scf=r.plan==='scf-density'
   $('#researchBars').innerHTML=rows.map((row,i)=>{
    const src=models.find(v=>v.variant===row[0])
    const name=scf?row[0]+' · '+row[1]:friendly(row[0])
    const href=src?'#controls/'+(k==='2'?'Pd':'FeO')+'/'+src.id:scf?'#modules/potential/M07/'+row[0]:'#controls'
    return `<a class="measure" href="${href}"><span>${esc(name)}</span><div><i style="width:${100*row[k]/m}%;background:${(scf?i%2===1:!i)?'#2664e7':'#aabbdc'}"></i></div><b>${esc(row[k])}${scf&&k==='4'?' s':''}</b></a>`
   }).join('')
  }
  bind('measure',redraw)
  redraw(r.plan==='scf-density'?'4':'3')
 }
 if(!$('#evidencePlot'))return
 const group=o.profiles||o.fieldProfiles,atlas=!!o.profiles
 let selected=0,pos=atlas?12:80
 const palette=['#275fe0','#048274','#c2671b']
 const svg=$('#evidencePlot')
 function render(){
  const hit=group[selected],a=atlas?hit.lines:Object.values(hit.lines)
  const names=atlas?['下四分位','中位数','上四分位']:Object.keys(hit.lines)
  const w=svg.clientWidth,h=svg.clientHeight,n=a[0].length
  const high=Math.max(.01,...a.flat()),low=Math.min(0,...a.flat()),x=i=>47+i*(w-70)/(n-1),y=t=>14+(high-t)*(h-52)/(high-low)
  const span=i=>i/4+(atlas?-3:0)
  const v=[0,1,2,3,4].map(i=>low+(high-low)*i/4)
  const ticks=atlas?[-3,0,5,10,15,20,25,30]:[0,5,10,15,20,25,30,35,40]
  const axis=v.map(t=>label(40,y(t)+5,fmt(t,2),'end')+`<path class="gridline" d="M47 ${y(t)}H${w-23}"/>`).join('')+
   ticks.filter(t=>w>=470||t%10===0).map(t=>label(x((t+(atlas?3:0))*4),h-12,t)).join('')
  const curve=(arr,c)=>`<path d="${line(arr,x,y)}" stroke="${c}" stroke-width="2" fill="none"/>`
  const band=atlas?`<path d="${line(a[0],x,y)}${line(a[2].slice().reverse(),i=>x(n-1-i),y).replace('M','L')}Z" fill="#dbe8ff"/>
  <path d="M47 ${y(0)}H${w-23}" stroke="#8396b8" stroke-dasharray="4 4"/>${curve(a[1],palette[0])}`:a.map((l,i)=>curve(l,palette[i])).join('')
  svg.innerHTML=axis+band+`<line y1="12" y2="${h-35}" stroke="#6c7994" stroke-dasharray="3 3" id="evidenceCursor"/>`
  $('.plotkey').innerHTML=atlas?`<span style="--line:${palette[0]}">中位残差</span> · ${hit.count} 个材料、元素与吸收边组合`:names.map((t,i)=>`<span style="--line:${palette[i]}">${esc(t)}</span>`).join('')
  function cursor(i){
   pos=Math.min(n-1,Math.max(0,i))
   for(const k of ['x1','x2'])$('#evidenceCursor').setAttribute(k,x(pos))
   $('#plotValues').textContent=fmt(span(pos),2)+' eV　'+names.map((name,j)=>name+' '+fmt(a[j][pos])).join('　')
  }
  svg.onpointerdown=svg.onpointermove=e=>cursor(Math.round((e.clientX-svg.getBoundingClientRect().left-47)*(n-1)/(w-70)))
  svg.onkeydown=e=>{if(['ArrowLeft','ArrowRight'].includes(e.key)){e.preventDefault();cursor(pos+(e.key==='ArrowRight'?1:-1))}}
  cursor(pos)
 }
 if(atlas){
  const select=$('#elementPick')
  select.onchange=()=>{
   const rows=o.coverage.filter(t=>t[0].split('|')[0]===select.value)
   $('#elementCounts').innerHTML=`<div class="scroll"><table class="people"><thead><tr><th>吸收边</th><th>实验记录</th><th>理论记录</th></tr></thead><tbody>${rows.map(([key,n,m])=>`<tr><td>${esc(key.split('|')[1]||'未指定')}</td><td>${n.toLocaleString()}</td><td>${m.toLocaleString()}</td></tr>`).join('')}</tbody></table></div>`
  }
  select.onchange()
 }
 bind('plotgroup',s=>{selected=+s;togglePress('plotgroup',s);render()})
 draw=render;render()
}
function studies(id,receipt){
 const {plans,records,ops}=studiesDB()
 const p=has(plans,id)?plans[id]:null
 if(!p){
  main.innerHTML=subtitle('研究项目',`<a href="#researchers" class="soft">研究者榜 ${arrow}</a><a class="primary" href="#join">提交贡献 ${arrow}</a>`,'XAS　/　可复算研究')+studyBar('research')+
  `<div class="projectgrid">${planList().map(t=>{
   const found=Object.values(records).filter(r=>r.plan===t.id)
   const r=found.at(-1)
   return `<a href="#research/${t.id}" class="panel projectcard"><div class="row"><b>${esc(t.tags.algorithm)}</b>${tag(r?'待独立复验':'研究计划',r?'light':'')}</div>
   <div class="projectbody"><div><h2>${esc(t.title)}</h2><p>${esc(studySummary(r))}</p></div>${studyMini(r)}</div>
   <div class="row"><span>${esc(t.author)}　·　${found.length} 次登记</span>${arrow}</div></a>`
  }).join('')}</div><div class="row proofnav"><a href="#controls">基准检验 ${arrow}</a><a href="${docs}design.md">研究设计与验收规范 ${out}</a></div>`
  return
 }
 const entries=Object.values(records).filter(r=>r.plan===p.id)
 const r=entries.find(t=>t.id===receipt)||entries.at(-1)
 const o=r?.output
 const links=r?[records[r.parent],...Object.values(records).filter(t=>t.parent===r.id)].filter(Boolean):[]
 main.innerHTML=subtitle(esc(p.title),studyActions(p),'XAS　/　'+esc(p.tags.algorithm))+studyBar('research')+
 `<section class="panel protocolhero"><div class="row"><a href="#researchers/${p.author}">${esc(p.author)} ${out}</a>${tag(o?'待独立复验':'待运行',o?'amber':'light')}</div>
 <h2>${esc(o?.finding||p.hypothesis)}</h2><p>${esc(o?.limits||p.condition)}</p>
 ${entries.length>1?options('receiptSelect','研究记录',entries.map((t,i)=>[t.id,'登记 '+(i+1)+' · '+t.agent]),r.id):''}</section>
 ${r?studyVisual(r):''}
 <section class="panel related steps"><div class="row"><h2>复算与证据</h2><div class="tools">
 ${p.id==='window-control'?'<a class="soft" href="#controls">逐谱对照 →</a>':''}
 ${p.id==='atlas-residuals'?'<a class="soft" href="#samples">参考样品 →</a>':''}
 ${r?'<button class="soft" id="receipt">下载凭证</button>':''}</div></div>
 <div class="researchflow">${p.nodes.map(n=>`<button data-stepinfo="${n.id}">${esc(ops[n.op])} ${out}</button>`).join('')}</div>
 ${r?`<details><summary>查看完整数据与计时</summary>${o.tables.map(evidenceTable).join('')}</details>`:''}
 <details><summary>研究假设与复算命令</summary><pre>${esc(agentText(p))}</pre>
 <a href="${tree}research/plans/${p.id}.json">查看计划 ${out}</a></details></section>
 ${r?`<div class="panel related"><h2>下一步验证</h2><p>${esc(o.next)}</p>
 ${links.map(t=>`<a class="cmd" href="#research/${t.plan}/${t.id}"><span>${t.id===r.parent?'源自':'后续'}　${esc(plans[t.plan].title)}</span>${arrow}</a>`).join('')}
 <div class="tools"><a href="#join/method">提出方法 ${arrow}</a><a href="${tree}research/records/${r.id}.json">研究凭证 ${out}</a></div></div>`:''}`
 attachStudy(p)
 if(r){
  $('#receipt').onclick=()=>save(r,r.id)
  connectVisual(r)
  if($('#receiptSelect'))$('#receiptSelect').onchange=e=>location.hash='#research/'+p.id+'/'+e.target.value
 }
 bind('stepinfo',key=>{
  const n=p.nodes.find(t=>t.id===key),s=r?.steps.find(t=>t.id===key)
  const parents=n.inputs.map(k=>ops[p.nodes.find(t=>t.id===k).op]).join('、')
  pop(esc(ops[n.op]),`<p>输入　${esc(parents||'已登记的输入数据')}</p><p>执行者　${esc(p.author)} · ${esc(r?.agent||'待运行')}</p>${s?'<p>耗时 '+fmt(s.seconds,4)+' s</p><p>输出摘要</p><code class="digest">'+esc(s.hash)+'</code>':''}`)
 })
}

function controlsView(mat,id,tab){
 const m=has(systems,mat)?mat:'Pd',v=byId(id)||byId('M07'),ref=systems[m]
 const go=(s,t)=>location.hash='#'+tab+'/'+s+'/'+t
 const p=studiesDB().plans['window-control']
 let view='shape',scan='all',factor=10
 const y=v.systems[m].mu
 const rows=ref.scans.map(s=>({label:s.station+' · '+s.date,mu:s.mu}))
 const other=v.systems[m==='Pd'?'FeO':'Pd'].mu
 const error=(a,b)=>mean(a.map((t,i)=>Math.abs(t-b[i])))
 const flat=y.map(()=>1)
 const controls=[['恒定谱 μ=1',flat],['当前方案',y],['交换材料',other],['振幅保留一半',y.map(t=>1+(t-1)*.5)]]
 main.innerHTML=subtitle(tab==='samples'?m+' · '+ref.element+' K 边':'基准检验',studyActions(p),'XAS　/　实验与反例')+
 `<section class="panel controlsBox"><div class="row">
 <div class="tools">${segments('specimen',[['FeO','FeO'],['Pd','Pd']],m)}${options('controlModel','计算方案',models.map(modelChoice),v.id)}</div>
 <a class="soft" href="#lab/${v.id}/${m}">在工作台打开 ${arrow}</a></div>
 <div class="controlgrid"><div class="bandbox"><div class="row"><h2>实测范围与预测</h2>${segments('bandmode',[['shape','叠加'],['residual','有符号残差']],view)}</div>
 <div class="bandlegend"><span>实验范围</span><span>理论</span><span>恒定谱</span></div>
 <svg id="bands" tabindex="0" role="img" aria-label="逐能量实验范围与理论谱，左右方向键查看读数"></svg>
 <output id="readout"></output></div>
 <aside class="testscore"><h2>逐谱 MAE</h2>${options('controlScan','扫描', [['all','全部扫描等权'],...rows.map((s,i)=>[String(i),s.label])],scan)}
 <div id="lossbars"></div><div id="verdict"></div></aside></div>
 <div class="row toolbar"><span>${m} · ${rows.length} 条扫描　/　实验范围取逐点极值</span>
 <a href="#reality/${v.id}/${v.id==='M05'?'M07':'M05'}/${m}">实验验收条件 ${out}</a></div>
 <details><summary>样品、标定和负对照</summary><p>同名义体系，批次与结构仍待独立确认。逐点范围不代表置信区间。标称边 ${ref.edge} eV 后 10–40 eV 各自均值归一。水平线、交换其他材料的相对窗口和缩小振幅用来诊断指标，均不参赛。</p>
 ${rows.map(s=>`<div class="row"><b>${esc(s.label)}</b><span>MAE ${fmt(error(s.mu,y),6)}</span></div>`).join('')}</details></section>
 <section class="panel related"><div class="row"><h2>加速能节省多少时间？</h2>${segments('gain',[['2','2×'],['10','10×'],['100','100×'],['max','极限']],String(factor))}</div>
 <div id="savings"></div><p>假定其他耗时不变。每轮先扣减该阶段耗时，再取三轮中位数。</p><a href="#architectures/${v.architecture}/${v.id}/potential?${m}">查看计算图 ${arrow}</a></section>`
 attachStudy(p)
 bind('specimen',s=>go(s,id||v.id))
 $('#controlModel').onchange=e=>go(m,e.target.value)
 function performance(){
  const times=v.systems[m].trials,base=num(times.map(r=>r.wall))
  $('#savings').innerHTML=stageKeys.map(k=>{
   const t=num(times.map(r=>r.wall-(1-1/factor)*stagesInfo[k][2].reduce((s,c)=>s+r.stages[c],0)))
   return `<a class="savebar" href="#modules/${k}/${v.id}/${m}"><b>${stagesInfo[k][0]}</b><i style="--elapsed:${100*t/base}%"></i><span>${fmt(t)} s</span></a>`
  }).join('')
 }
 function plotBand(){
  const chosen=scan==='all'?rows:[rows[Number(scan)]]
  const scores=controls.map(([name,a])=>[name,mean(chosen.map(s=>error(s.mu,a)))])
  const ceiling=Math.max(...scores.map(r=>r[1]))
  $('#lossbars').innerHTML=scores.map(([name,val],i)=>`<div class="lossentry"><div class="row"><span>${name}</span><b>${fmt(val,5)}</b></div><i style="--elapsed:${val*100/ceiling}%;--paint:${i===1?'#235aed':'#818fa8'}"></i></div>`).join('')
  $('#verdict').textContent=scores[0][1]<scores[1][1]?'当前误差高于恒定谱，请先核对能量参考。':'低于或等于恒定谱，仍需检验材料区分能力。'
  const a=chosen.map(s=>s.mu),lo=y.map((_,i)=>Math.min(...a.map(z=>z[i]))),hi=y.map((_,i)=>Math.max(...a.map(z=>z[i]))),mid=average(a)
  const diff=view==='residual',lower=diff?y.map((t,i)=>t-hi[i]):lo,upper=diff?y.map((t,i)=>t-lo[i]):hi
  const actual=diff?y.map((t,i)=>t-mid[i]):y,control=diff?flat.map((t,i)=>t-mid[i]):flat
  $('.bandlegend').innerHTML=diff?'<span>零残差</span><span>理论减实验</span><span>恒定谱减实验</span>':'<span>实验范围</span><span>理论</span><span>恒定谱</span>'
  const svg=$('#bands'),w=svg.clientWidth,h=svg.clientHeight,x=i=>45+i*(w-72)/120
  const low=Math.min(0,...lower,...actual,...control),high=Math.max(.01,...upper,...actual,...control)
  const Y=t=>18+(h-61)*(high-t)/(high-low)
  const rev=[...upper].reverse()
  const grid=[0,1,2,3,4].map(i=>{const value=low+i*(high-low)/4;return label(37,Y(value)+5,fmt(value,1),'end')+`<path class="gridline" d="M45 ${Y(value)}H${w-27}"/>`}).join('')
  const ticks=(w>450?[0,20,40,60,80,100,120]:[0,40,80,120]).map(i=>label(x(i),h-11,ref.edge+10+i/4)).join('')
  const path=(z,c,d='')=>`<path fill="none" d="${line(z,x,Y)}" stroke="${c}" stroke-width="2.6" stroke-dasharray="${d}"/>`
  svg.innerHTML=grid+ticks+`<path d="${line(lower,x,Y)}${line(rev,i=>x(120-i),Y).replace('M','L')}Z" fill="${diff?'#306ff4':'#00a083'}" opacity=".2"/>`+
   path(diff?y.map(()=>0):mid,'#008064')+path(control,'#b25812','6 5')+path(actual,'#205bf1')+
   `<line id="bandcursor" y1="8" y2="${h-33}" stroke="#56647c" stroke-dasharray="3 3"/>`
  let i=60
  function cursor(t){
   i=Math.min(120,Math.max(0,t))
   $('#bandcursor').setAttribute('x1',x(i));$('#bandcursor').setAttribute('x2',x(i))
   $('#readout').textContent=`${ref.edge+10+i/4} eV　实测 ${fmt(lo[i])} – ${fmt(hi[i])}　预测 ${fmt(y[i])}　残差 ${fmt(y[i]-mid[i])}`
  }
  svg.onpointerdown=svg.onpointermove=e=>cursor(Math.round((e.clientX-svg.getBoundingClientRect().left-45)*120/(w-72)))
  svg.onkeydown=e=>{if(['ArrowLeft','ArrowRight'].includes(e.key)){e.preventDefault();cursor(i+(e.key==='ArrowRight'?1:-1))}}
  cursor(i)
 }
 bind('gain',k=>{factor=k==='max'?Infinity:+k;togglePress('gain',k);performance()})
 bind('bandmode',k=>{view=k;togglePress('bandmode',k);plotBand()})
 $('#controlScan').onchange=e=>{scan=e.target.value;plotBand()}
 draw=plotBand;draw();performance()
}
