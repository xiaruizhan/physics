'use strict'

function directory(){
 const {systems:materials,methods,observables:obs,ti}=DB.catalog
 const priority=['FeO','Pd','NiO','Cr2O3','Cu2O','Co3O4','Fe2O3','SrTiO3','Ni','Cu','Zn','V','Fe','TiO2']
 const nominal=materials.map(([name,el])=>({id:name+'-'+el,name,el,kind:'solid',edge:el+' K',label:name+' · '+el+' K'}))
 const first=priority.map(f=>nominal.find(s=>s.name===f)).filter(Boolean)
 const crystals=ti.samples.map(([code,name],i)=>({id:'ti'+i,name,el:'Ti',edge:'Ti K',kind:'solid',label:name+' · Ti K',code}))
 const more=[['foilcu','Cu 箔','Cu','foil'],['foilpd','Pd 箔','Pd','foil'],['complex','铁氧化物混相','Fe','mixture'],
 ['aqua','H₂O','O','molecule'],['carbon','CO','C','molecule'],['ammonia','NH₃','N','molecule'],['nitrogen','N₂','N','molecule'],
 ['nio','NiO','Ni','shell'],['feo','FeO','Fe','shell'],['coo','CoO','Co','shell'],['cuo','CuO','Cu','shell'],['metalfe','Fe','Fe','shell']].map(([id,name,el,kind])=>{
  const edge=el+(kind==='shell'?' L₂,₃':' K')
  return {id,name,el,kind,edge,label:name+' · '+edge}
 })
 const rows=[...first.slice(0,2),...crystals.slice(0,3),...first.slice(2,6),...more,...first.slice(6),...crystals.slice(3),...nominal.filter(s=>!first.includes(s))]
 return {rows,methods,obs,ti}
}
function cleanName(x){return String(x).normalize('NFKC').toLowerCase().replace(/[\s·-]/g,'')}
function evidence(m,s,o){
 if(!m.targets.includes(o)||!m.classes.includes(s.kind))return 'na'
 if(o==='mu'&&m.id==='feff'&&['FeO-Fe','Pd-Pd'].includes(s.id))return 'score'
 if(o==='mu'&&s.code&&['ocean','xspectra','exciting'].includes(m.id))return 'paper'
 return 'pending'
}
const stateName={score:'实验评分',paper:'文献对照',pending:'待评测',na:'未关联'}
function searchAll(){
 const {rows,methods,obs}=directory()
 const links=[...planList().map(p=>[p.title+' '+p.tags.algorithm,'研究','#research/'+p.id]),...Object.keys(studiesDB().people).map(k=>[k,'研究者','#researchers/'+k]),...Object.entries(pages).map(([id,name])=>[name,'页面','#'+id]),...rows.map(s=>[s.label,'材料体系','#tasks/'+s.id+'/auto']),...methods.map(m=>[m.name+' · '+m.method,'方法','#methods/'+m.id]),...Object.entries(obs).map(([k,v])=>[v[0]+' '+v[1],'物理量','#tasks/auto/'+k]),...models.map(v=>[display(v),'计算图','#architectures/'+v.architecture+'/'+v.id])]
 pop('搜索',`<div class="finder">${icon('Search')}<input id="global" aria-label="全站搜索" placeholder="输入材料、方法或物理量"></div><div id="matches"></div>`)
 const el=$('#global')
 el.focus()
 el.oninput=()=>{
  const q=cleanName(el.value)
  const found=links.filter(r=>cleanName(r[0]).includes(q)).slice(0,15)
  $('#matches').innerHTML=found.map(([name,what,url])=>`<a class="cmd" href="${url}"><span>${esc(name)}</span><small>${what} ${arrow}</small></a>`).join('')||'<p>没有匹配结果，可从任务页提议新题。</p>'
  $$('#matches a').forEach(a=>a.onclick=()=>modal.close())
 }
 el.onkeydown=e=>{if(e.key==='Enter')$('#matches a')?.click()}
 el.oninput()
}
function systemSearch(label='搜索化学式、吸收元素或晶相'){
 return `<div class="finder">${icon('Search')}<input aria-label="${label}" placeholder="${label}" type="search" id="materialQuery"><div id="suggest" hidden></div></div>`
}
function findSystem(rows,onPick){
 const el=$('#materialQuery'),box=$('#suggest')
 const update=()=>{
  const q=cleanName(el.value)
  const list=rows.filter(t=>cleanName(t.label+' '+(t.code||'')).includes(q)).sort((a,b)=>Number(cleanName(b.name)===q)-Number(cleanName(a.name)===q)).slice(0,10)
  box.hidden=false
  box.innerHTML=list.map(t=>`<button class="cmd" data-hit="${t.id}">${esc(t.label)} ${arrow}</button>`).join('')||'<a href="#join/benchmark" class="cmd">添加材料体系 →</a>'
  bind('hit',id=>{el.value='';box.hidden=true;onPick(id)})
 }
 el.oninput=el.onfocus=update
 el.onkeydown=e=>{if(e.key==='Enter'){e.preventDefault();$('#suggest .cmd')?.click()}if(e.key==='Escape')box.hidden=true}
 el.parentElement.onfocusout=e=>{if(!el.parentElement.contains(e.relatedTarget))box.hidden=true}
}
function catalog(id,quantity,key){
 const {rows,methods,obs}=directory()
 const legacy=['foil','inverse','tio','kernel','xas-k'].includes(id)
 const group={foil:'foilcu',inverse:'complex',tio:'ti1',kernel:'FeO-Fe','xas-k':'FeO-Fe'}
 const [initialKey,layout]=(key||'').split('?')
 let view=['slice','list'].includes(layout)?layout:quantity==='list'?'list':'map',angle=-.61,pitch=.38
 let obsId=has(obs,quantity)?quantity:({foil:'edge',inverse:'mix',tio:'pre',kernel:'kernel'})[id]||'mu'
 let site=rows.find(s=>s.id===(legacy?group[id]:id))||rows.find(s=>methods.some(m=>evidence(m,s,obsId)!=='na'))||rows[0]
 let method=methods.find(m=>m.id===initialKey)||methods[0]
 const compatible=(m,s,q)=>evidence(m,s,q)!=='na'
 const getFor=(s,q)=>methods.filter(m=>compatible(m,s,q)).sort((m,n)=>['score','paper','pending'].indexOf(evidence(m,s,q))-['score','paper','pending'].indexOf(evidence(n,s,q)))
 function reconcile(which){
  if(which==='method'){
   if(!method.classes.includes(site.kind))site=rows.find(s=>method.classes.includes(s.kind))
   if(!method.targets.includes(obsId))obsId=method.targets[0]
  }else{
   if(!getFor(site,obsId).length){
    if(which==='obs')site=rows.find(s=>getFor(s,obsId).length)
    else obsId=Object.keys(obs).find(q=>getFor(site,q).length)
   }
   if(!compatible(method,site,obsId)||which==='site')method=getFor(site,obsId)[0]
  }
 }
 reconcile(initialKey?'method':'')
 main.innerHTML=subtitle('任务地图',`<a class="primary" href="${issueUrl('task')}">${icon('Plus')} 新建任务</a>`,'XAS　/　材料与方法')+
 `<div class="tasktools">${systemSearch()}${options('method','算法或方法',methods.map(m=>[m.id,m.name]),method.id)}${options('observable','物理量',Object.entries(obs).map(([k,d])=>[k,d[0]]),obsId)}
 ${segments('layout',[['map','三维地图'],['slice','矩阵'],['list','题目']],view)}</div>
 <div class="maplayout"><div class="panel maparea"><div class="row"><h2 id="maphead"></h2><div class="tools" id="viewtools"></div></div><div id="space"></div><div id="mapfoot"></div></div>
 <aside class="panel inspector" id="question"></aside></div>
 <div class="panel related"><div class="row"><h2 id="suggested"></h2><a href="#methods">全部方法 ${arrow}</a></div><div id="shortlist"></div></div>`
 function pick(s,o,m,source){
  site=s;obsId=o;method=m;reconcile(source)
  if(view==='list'&&source!=='list')view='map'
  refresh()
 }
 findSystem(rows,id=>pick(rows.find(s=>s.id===id),obsId,method,'site'))
 $('#method').onchange=e=>pick(site,obsId,methods.find(m=>m.id===e.target.value),'method')
 $('#observable').onchange=e=>pick(site,e.target.value,method,'obs')
 bind('layout',v=>{view=v;refresh()})
 function refresh(){
  const focus=obs[obsId],state=evidence(method,site,obsId)
  $('#method').value=method.id;$('#observable').value=obsId
  togglePress('layout',view)
  history.replaceState(null,'','#tasks/'+site.id+'/'+obsId+'/'+method.id+(view==='map'?'':'?'+view))
  const request=issueUrl('task',{title:'[benchmark] '+site.label+' · '+focus[0],algorithm:method.name,systems:site.label,observable:focus[0]+' '+focus[1],target:site.label+' / '+obsId,contribution:'benchmark',parents:'独立提案'})
  const judged=state==='score',paper=state==='paper'
  const best=judged?models.slice().sort((a,b)=>stat(a,site.name).error-stat(b,site.name).error)[0]:null
  $('#question').innerHTML=`<div class="row">${tag(stateName[state],judged?'green':paper?'light':'amber')}${icon('Box',24)}</div><h2>${esc(site.name)}</h2>
  <div class="meta">${site.edge} 边　/　${focus[0]}</div>
  <div class="insight"><b>${method.name}</b><span>${method.method}</span><p>${method.summary}</p></div>
  <div class="insight"><b>${judged?'最低实验 MAE':paper?'程序间谱形一致性':focus[3]}</b>
  ${judged?`<strong>${fmt(stat(best,site.name).error,6)}</strong><span>${display(best)}</span>`:paper?'<p>Ti–O–10 · '+site.code+'。只比较程序之间的计算谱。</p>':'<p>'+focus[4]+'</p>'}</div>
  ${baselineLink(method,site,obsId)}
  <div class="actionstack">
  ${judged?`<a class="primary" href="#front/${best.id}/${site.name}/variant">查看排名 ${arrow}</a><a class="soft" href="#samples/${site.name}/${best.id}">样品与残差</a><a class="soft" href="#lab/${best.id}/${site.name}">打开实验</a>`:paper?`<a class="primary" href="#literature/${site.id}">查看文献对照 ${arrow}</a>`:`<a class="primary" href="${request}">补充评测 ${out}</a>`}
  ${!judged&&method.id==='feff'&&site.kind==='solid'&&obsId==='mu'?`<a href="#lab/M05/custom/${site.id}" class="soft">新建实验 ${arrow}</a>`:''}
  <a href="#methods/${method.id}/${site.id}" class="soft">查看计算方法 ${arrow}</a>
  </div>`
  const available=getFor(site,obsId)
  $('#suggested').textContent=site.name+' · '+focus[0]+'候选方法'
  $('#shortlist').innerHTML=available.map(m=>`<button data-suggest="${m.id}" class="listopt ${method.id===m.id?'current':''}"><b>${m.name}</b><span>${m.method}</span>${tag(stateName[evidence(m,site,obsId)],evidence(m,site,obsId)==='pending'?'':'green')}</button>`).join('')
  bind('suggest',id=>pick(site,obsId,methods.find(m=>m.id===id),'method'))
  $('#maphead').textContent=view==='list'?'评测任务':view==='slice'?focus[0]:'方法 × 体系 × 物理量'
  $('#viewtools').innerHTML=view==='map'?`<button class="iconbtn" aria-label="重置视角" id="rotateBack">${icon('RotateCcw')}</button>`:''
  $('#mapfoot').innerHTML=view==='list'?'':`<div class="row maplegend"><div class="tools">${['score','paper','pending'].map(k=>`<span><i class="dot ${k}"></i>${stateName[k]}</span>`).join('')}</div><span>${view==='map'?'拖动旋转 · 点选任务':'空白表示未关联'}</span></div>`
  if(view==='list'){
   $('#space').innerHTML=Object.values(tasks).sort((a,b)=>a.status.localeCompare(b.status)).map(t=>`<button class="taskrow" data-task="${t.id}"><span><strong>${esc(t.title)}</strong>${esc(t.systems.join(' · '))}　/　${esc(t.observable)}</span>${tag(t.status==='development'?'开发集':'征集数据',t.status==='development'?'green':'')}</button>`).join('')
    +`<a class="taskrow" href="#literature"><span><strong>Ti–O–10 多程序一致性</strong>10 种晶体 · 13 个位点</span>${tag('文献','light')}</a>`
   bind('task',k=>{
    const t=tasks[k]
    $('#question').innerHTML=`<h2>${esc(t.title)}</h2><p>${esc(t.summary)}</p><div class="insight"><b>${esc(t.metric)}</b><p>${esc(t.requirement)}</p></div><div class="actionstack"><a class="primary" href="#tasks/${k}/map">打开任务地图</a><a class="soft" href="#join/benchmark/${k}">贡献评测</a><a href="${esc(t.source)}">参考资料 ${out}</a></div>`
    if(innerWidth<850)$('#question').scrollIntoView()
   })
   return
  }
  if(view==='slice'){
   const all=rows.filter(s=>getFor(s,obsId).length)
   const tools=methods.filter(m=>all.some(s=>compatible(m,s,obsId)))
   $('#viewtools').textContent=all.length+' 个体系 × '+tools.length+' 种方法'
   const matrixRows=all.map((s,i)=>'<tr><th>'+esc(s.label)+'</th>'+tools.map((m,j)=>{
    const result=evidence(m,s,obsId)
    if(result==='na')return '<td>—</td>'
    const status=result==='score'?fmt(Math.min(...models.map(t=>stat(t,s.name).error)),4):stateName[result]
    return `<td><button data-grid="${i}-${j}" aria-label="${esc(s.label)} · ${esc(m.name)} · ${stateName[result]}" class="${result} ${s===site&&method===m?'is':''}">${status}</button></td>`
   }).join('')+'</tr>').join('')
   $('#space').innerHTML=`<div class="scroll matrixclip"><table class="maptable"><thead><tr><th>体系 · 吸收边</th>${tools.map(m=>'<th>'+esc(m.name)+'</th>').join('')}</tr></thead><tbody>${matrixRows}</tbody></table></div>`
   const clip=$('.matrixclip'),selected=clip.querySelector('.is')
   if(selected){
    clip.scrollTop=Math.max(0,selected.offsetTop-clip.clientHeight/2)
    clip.scrollLeft=Math.max(0,selected.offsetLeft-clip.clientWidth/2-40)
   }
   clip.onclick=e=>{
    const btn=e.target.closest('[data-grid]')
    if(!btn)return
    const [i,j]=btn.dataset.grid.split('-')
    choose({s:all[i],m:tools[j],q:obsId})
   }
   return
  }
  const keep=(items,item,n)=>{const pack=items.slice(0,n);if(!pack.includes(item))pack[n-1]=item;return pack}
  const focusRows=keep(rows.filter(s=>getFor(s,obsId).length),site,5)
  const focusMethods=keep(methods.filter(m=>focusRows.some(s=>compatible(m,s,obsId))),method,5)
  const allKeys=keep(Object.keys(obs).filter(q=>focusMethods.some(m=>focusRows.some(s=>compatible(m,s,q)))),obsId,4)
  const cells=[]
  for(const [i,m] of focusMethods.entries())for(const [j,s] of focusRows.entries())for(const [k,q] of allKeys.entries()){
   const value=evidence(m,s,q)
   if(value!=='na')cells.push({i,j,k,m,s,q,value,on:s===site&&q===obsId&&m===method})
  }
  function choose(c){pick(c.s,c.q,c.m,'point');if(innerWidth<840)$('#question').scrollIntoView({behavior:'smooth'})}
  $('#space').innerHTML=`<svg class="cube" role="group" aria-label="旋转三维任务地图"></svg><div hidden id="tooltip"></div>`
  const svg=$('.cube'),tip=$('#tooltip')
  let drag=null,moved=false
  function cube(){
   const narrow=innerWidth<620
   const W=narrow?520:840,H=narrow?580:530
   svg.setAttribute('viewBox','0 0 '+W+' '+H)
   const u=(n,k)=>n<=1?0:2*k/(n-1)-1
   const xyz=(i,j,k)=>[u(focusMethods.length,i),u(focusRows.length,j),u(allKeys.length,k)]
   const point=([x,y,z])=>{
    const a=angle,b=pitch,l=narrow?119:191,d=narrow?92:135
    const depth=x*l*Math.sin(a)+y*d*Math.cos(a)
    return [W/2+x*l*Math.cos(a)-y*d*Math.sin(a),H/2+depth*Math.sin(b)-z*(narrow?112:128)*Math.cos(b),depth]
   }
   const P=(x,y,z)=>point([x,y,z]).slice(0,2).join(',')
   const seg=(a,b,cls='')=>`<path class="wire ${cls}" d="M${P(...a)}L${P(...b)}"/>`
   const focus=xyz(focusMethods.indexOf(method),focusRows.indexOf(site),allKeys.indexOf(obsId))
   const [x0,y0,z0]=focus
   let out=`<polygon class="slice" points="${P(-1,-1,z0)} ${P(-1,1,z0)} ${P(1,1,z0)} ${P(1,-1,z0)}"/>`
   for(let k=0;k<allKeys.length;k++){
    const z=u(allKeys.length,k)
    for(let i=0;i<focusMethods.length;i++)out+=seg([u(focusMethods.length,i),-1,z],[u(focusMethods.length,i),1,z])
    for(let j=0;j<focusRows.length;j++)out+=seg([-1,u(focusRows.length,j),z],[1,u(focusRows.length,j),z])
   }
   for(let i=0;i<focusMethods.length;i++)for(let j=0;j<focusRows.length;j++){
    const a=xyz(i,j,0)
    out+=seg(a,[a[0],a[1],allKeys.length>1?1:0])
   }
   out+=seg([-1,y0,z0],[1,y0,z0],'highlight')+seg([x0,-1,z0],[x0,1,z0],'highlight')+seg([x0,y0,-1],[x0,y0,1],'highlight')
   for(const [n,items] of [focusMethods,focusRows,allKeys].entries())items.forEach((item,k)=>{
    const value=u(items.length,k)
    const coords=[[value,1,-1],[1,value,-1],[-1,-1,value]][n]
    const [x,y]=point(coords),t=[item.name,item.name,obs[item]?.[0]][n]
    const hot=[method,site,obsId][n]===item
    const l=t?.split(' · ').at(-1)||t,anchor=n===1?'start':n===2?'end':'middle'
    if(narrow&&!hot&&k%2&&items.length>3&&n!==1)return
    const px=Math.max(n===2?96:39,Math.min(W-(n===1?72:36),x+(n===1?17:n===2?-15:0)))
    const end=n===1?W-(narrow?72:103):px
    if(n===1)out+='<path class="leader" d="M'+(x+9)+' '+y+'H'+(end-6)+'"/>'
    out+=label(end,y+(n===0?29:4),l,anchor,hot?'bright':'cubeLabel')
   })
   out+=cells.map((c,i)=>({...c,index:i,xyz:point(xyz(c.i,c.j,c.k))})).sort((a,b)=>a.on-b.on||a.xyz[2]-b.xyz[2]).map(c=>{
    const [x,y]=c.xyz,r=c.on?10:c.value==='pending'?4.8:7
    return `<g class="voxel ${c.value} ${c.on?'is':''}" data-cell="${c.index}" tabindex="0" role="button" aria-label="${c.m.name} · ${c.s.label} · ${obs[c.q][0]} · ${stateName[c.value]}" transform="translate(${x},${y})">
     <circle r="13" fill="transparent"/>${c.on?'<circle r="19" fill="#3772ff35" stroke="#2361fa"/>':''}<circle class="bead" r="${r}"/></g>`
   }).join('')
   svg.innerHTML=out
   for(const el of $$('.voxel')){
    const c=cells[el.dataset.cell]
    el.onclick=()=>{if(!moved)choose(c)}
    el.onkeydown=e=>{if([' ','Enter'].includes(e.key)){e.preventDefault();choose(c)}}
    el.onpointerenter=el.onfocus=()=>{
     if(drag)return
     tip.textContent=c.m.name+'　/　'+c.s.name+'　/　'+obs[c.q][0]+' · '+stateName[c.value]
     tip.hidden=false
    }
    el.onpointerleave=el.onblur=()=>tip.hidden=true
   }
  }
  svg.onpointerdown=e=>{drag=[e.clientX,e.clientY,angle,pitch];moved=false}
  svg.onpointermove=e=>{
   if(!drag)return
   const dx=e.clientX-drag[0],dy=e.clientY-drag[1]
   if(Math.abs(dx)+Math.abs(dy)<5)return
   svg.setPointerCapture(e.pointerId);moved=true;tip.hidden=true
   angle=drag[2]+dx*.008;pitch=Math.min(.61,Math.max(.17,drag[3]-dy*.004));cube()
  }
  svg.onpointercancel=svg.onpointerup=()=>drag=null
  $('#rotateBack').onclick=()=>{angle=-.61;pitch=.38;cube()}
  draw=()=>{if(svg.isConnected)cube()}
  cube()
 }
 refresh()
}

function library(id,siteId){
 const {rows,methods,obs}=directory()
 let site=rows.find(t=>t.id===siteId),choice=methods.find(m=>m.id===id),target=''
 main.innerHTML=subtitle('方法库','<a class="primary" href="#join/method">'+icon('Plus')+' 提交方法</a>','XAS　/　选用计算工具')+
 `<div class="tasktools">${systemSearch()}${options('observable','目标物理量',[['','全部物理量'],...Object.entries(obs).map(([key,t])=>[key,t[0]])],target)}${options('family','方法类别',[['','全部类别'],...[...new Set(methods.map(m=>m.category))].map(n=>[n,n])],'')}<button id="allmethods" class="soft">清除筛选</button></div>
 <div class="row subline" id="filterfeedback"></div>
 <div class="methodlayout"><div class="results" id="methodrows"></div><div id="methodcard"></div></div>`
 const render=()=>{
  const group=$('#family').value
  const matches=methods.filter(m=>(!group||m.category===group)&&(!site||m.classes.includes(site.kind))&&(!target||m.targets.includes(target)))
  if(!matches.includes(choice))choice=matches[0]
  $('#filterfeedback').innerHTML=`<span>${site?'<b>'+site.label+'</b>　':''}${matches.length} 种候选工具</span><span>具体可用性取决于吸收边、输入和实现版本</span>`
  $('#methodrows').innerHTML=matches.map(m=>`<button data-tool="${m.id}" class="toolitem ${choice===m?'active':''}"><div class="symbol">${icon(m.category==='机器学习'?'Network':m.category==='数据分析'?'Activity':m.category==='多体响应'?'Orbit':'Atom',23)}</div><div><strong>${esc(m.name)}</strong><span>${esc(m.method)}</span></div>${icon('ChevronRight')}</button>`).join('')
  const m=choice,card=$('#methodcard')
  if(!m){card.innerHTML='<div class="panel empty"><h2>该组合暂无已登记方法</h2><a href="#join/method">补充方法 →</a></div>';return}
  const q=target||m.targets[0]
  const sys=site||rows.find(s=>s.id===DB.catalog.baselines[m.id].target&&evidence(m,s,q)!=='na')||rows.find(s=>s.code&&evidence(m,s,q)==='paper')||rows.find(s=>evidence(m,s,q)!=='na')
  const state=evidence(m,sys,q)
  history.replaceState(null,'','#methods/'+m.id+'/'+(site?.id||''))
  const first=m.id==='feff'
  card.innerHTML=`<section class="panel toolcard"><div class="row"><span class="chip">${icon('Layers3')} ${m.category}</span>${tag(stateName[state],state==='score'?'green':state==='paper'?'light':'')}</div>
  <h2>${esc(m.name)}</h2><p>${esc(m.summary)}</p>
  <div class="pathgraph">${m.chain.map((stage,i)=>`<span>${esc(stage)}</span>${i===3?'':icon('ArrowRight',18)}`).join('')}</div>
  ${baselineLink(m,sys,q)}
  <div class="inforow"><b>所需输入</b><span>${esc(m.inputs)}</span></div>
  <div class="inforow"><b>需要核对</b><span>${esc(m.limits)}</span></div>
  <div class="inforow"><b>研究任务</b><div class="tools">${m.targets.map(k=>`<a class="pill" href="#tasks/${sys.id}/${k}/${m.id}">${obs[k][0]} ${out}</a>`).join('')}</div></div>
  <div class="tools footactions">
  ${first?`<a class="primary" href="#architectures">查看计算图 ${arrow}</a><a href="#lab/M05/${['FeO-Fe','Pd-Pd'].includes(sys.id)?sys.name:'custom/'+sys.id}" class="soft">在工作台打开</a>`:`<a class="primary" href="#tasks/${sys.id}/${q}/${m.id}">在任务地图查看 ${arrow}</a>${state==='paper'?`<a class="soft" href="#literature/${sys.id}">文献对照</a>`:''}`}
  <a href="${esc(m.url)}" target="_blank" rel="noopener">方法文档 ${out}</a></div></section>`
  bind('tool',id=>{choice=methods.find(m=>m.id===id);render();if(innerWidth<850)card.scrollIntoView()})
 }
 findSystem(rows,id=>{site=rows.find(t=>t.id===id);render()})
 $('#family').onchange=render
 $('#observable').onchange=e=>{target=e.target.value;render()}
 $('#allmethods').onclick=()=>{site=null;target='';$('#family').value='';$('#observable').value='';render()}
 render()
}
function literature(id,mode='interaction'){
 const {ti,methods}=directory()
 const names=ti.pairs.map(pair=>pair.map(id=>methods.find(m=>id===m.id).name).join(' × '))
 let site=ti.samples.find((_,i)=>id==='ti'+i),metric='rho',sort=null
 main.innerHTML=subtitle('Ti–O–10 对照',`<a class="soft" href="${ti.url}">原文表 V ${out}</a><a class="primary" href="#tasks/ti1/mu/ocean">打开任务地图 ${arrow}</a>`,'Ti K 边　/　文献数据')+
 `<section class="panel literature"><div class="row"><h2>程序间谱形一致性</h2>${segments('particle',[['interaction','考虑相互作用'],['independent','独立粒子']],mode)}</div>
 <div class="row toolbar">${options('litSite','晶体与位点',[['','全部 13 个位点'],...ti.samples.map(([k,name])=>[k,name])],site?.[0]||'')}
 ${options('litMetric','指标',[['rho','Spearman 相关系数 ↑'],['raw','原文对数差异 ↓']],metric)}</div>
 <div id="paperTable"></div><p>来自 Ti–O–10 研究。相关系数按原文 s = log₁₀(1 − ρ) 反算，受舍入影响。每格比较两份理论谱，不代表实验准确性。</p></section>`
 function paint(){
  const index=i=>2+2*i+(mode==='independent'?0:1)
  const score=(t,i)=>metric==='raw'?fmt(t[index(i)],2):fmt(1-10**t[index(i)],4)
  let list=site?[site]:[...ti.samples]
  if(sort!==null)list.sort((a,b)=>a[index(sort)]-b[index(sort)])
  $('#paperTable').innerHTML=`<div class="scroll"><table><thead><tr><th>晶体 · 位点</th>${names.map((n,i)=>`<th><button data-pair="${i}" class="plain">${n} ${sort===i?'↓':''}</button></th>`).join('')}</tr></thead><tbody>
  ${list.map(t=>`<tr><td><a href="#tasks/ti${ti.samples.indexOf(t)}/mu/ocean">${t[1]} ${out}</a></td>${names.map((_,i)=>`<td style="background:rgba(50,111,248,${.02+Math.max(0,-t[index(i)]-1)*.092})">${score(t,i)}</td>`).join('')}</tr>`).join('')}</tbody></table></div>`
  bind('pair',id=>{sort=+id;paint()})
  history.replaceState(null,'','#literature/'+(site?'ti'+ti.samples.indexOf(site):'all')+'/'+mode)
 }
 $('#litSite').onchange=e=>{site=ti.samples.find(t=>t[0]===e.target.value);paint()}
 $('#litMetric').onchange=e=>{metric=e.target.value;paint()}
 bind('particle',key=>{mode=key;togglePress('particle',key);paint()})
 paint()
}
function baselineLink(method,site,obs){
 const item=DB.catalog.baselines[method.id]
 const state=evidence(method,site,obs)
 const value=state==='score'?`MAE ${fmt(stat(byId(item.model),site.name).error,5)}`:
   state==='paper'?'文献对照':item.kind==='pending'?'待复算':'当前任务待复算'
 return `<a class="baselineLink" href="#baselines/${method.id}"><span>工具基线</span><b>${value} ${arrow}</b></a>`
}
function baselines(id){
 const {methods,ti,obs,rows}=directory(),refs=DB.catalog.baselines
 const names={measured:'实验实测',paper:'文献对照',pending:'待复算'}
 const pick=methods.find(t=>t.id===id)||methods[0]
 let selected=pick,mode='all',filter='all',text=''
 main.innerHTML=subtitle('工具基线',`<a class="soft" href="${docs}baselines.md">基线规则 ${out}</a>`)+
 `<div class="row basefilters"><div class="finder">${icon('Search')}<input id="baseQuery" type="search" aria-label="查找基线" placeholder="搜索工具或材料"></div>
 ${segments('basefilter',[['all','全部'],['measured','实验实测'],['paper','文献对照'],['pending','待复算']],'all')}</div>
 <div class="basegrid"><div id="baseTools" aria-label="工具"></div><section class="panel" id="baseInspect"></section></div>`
 const bar=(title,value,top,units,n,colour)=>`<div class="measure"><span>${esc(title)}</span><div><i style="width:${Math.min(100,value/top*100)}%;background:${colour}"></i></div><b>${fmt(value,n)}${units}</b></div>`
 function paint(){
  const list=methods.filter(t=>(filter==='all'||refs[t.id].kind===filter)&&cleanName([t.name,t.category,refs[t.id].system,t.method,obs[refs[t.id].observable][0]].join(' ')).includes(text))
  if(!list.includes(selected))selected=list[0]
  $('#baseTools').innerHTML=list.map(m=>`<button data-baseid="${m.id}" aria-pressed="${selected===m}"><span>${esc(m.name)}</span><span class="baseState ${refs[m.id].kind}">${names[refs[m.id].kind]}</span></button>`).join('')
  if(innerWidth<830&&selected)$('#baseTools').scrollLeft=Math.max(0,$('#baseTools button[aria-pressed=true]').offsetLeft-55)
  const pane=$('#baseInspect')
  if(!selected){pane.innerHTML='<h2>未找到基线</h2><p>换一个材料或状态试试。</p>';return}
  bind('baseid',k=>{selected=methods.find(t=>t.id===k);mode='all';paint();if(innerWidth<800)pane.scrollIntoView({block:'nearest'})})
  const m=selected,b=refs[m.id],measured=b.kind==='measured',paper=b.kind==='paper'
  history.replaceState(null,'','#baselines/'+m.id)
  const sys=measured?'FeO-Fe':paper?'ti1':b.target
  const parameters={algorithm:m.name,systems:b.system,observable:obs[b.observable][0],target:b.protocol,title:'[baseline] '+m.name}
  pane.innerHTML=`<div class="row"><h2>${esc(m.name)}</h2>${tag(names[b.kind],measured?'green':paper?'light':'')}</div>
  <div class="baseintro"><h3>${esc(b.protocol)}</h3><p>${esc(b.system)}　·　${esc(obs[b.observable][0])}</p></div>
  <div id="baseCompare"></div>
  <details><summary>基线条件与来源</summary><p>${esc(b.conditions)}</p><a href="${esc(paper?ti.url:m.url)}">${paper?'论文表 V':'工具文档'} ${out}</a></details>
  <div class="tools footactions"><a class="primary" id="baselineNext" href="${measured?'#front/M05/all/variant?ref='+b.model:paper?'#literature':issueUrl('task',parameters)}">${measured?'在前沿图对比':paper?'逐位点对比':'提出复算'} ${measured||paper?arrow:out}</a>
  <a href="#tasks/${sys}/${b.observable}/${m.id}" class="soft">对应任务 ${arrow}</a>
  <button class="plain" id="copyBase">${icon('Copy')} 复制给 Agent</button></div>`
  $('#copyBase').onclick=()=>copyToAgent([`为 ${m.name} 复核基线版本 ${b.version}。读取 ${tree}catalog/baselines.json 中的 ${m.id}。`,
   b.protocol,b.system,obs[b.observable][0],b.conditions,
   measured?agentText(studiesDB().plans['window-control']):paper?`核对 ${ti.url} 中各位点与同一程序对的数据，不换算为实验精度。`:
   '先确认授权、软件版本、输入、独立参考和环境。缺失条件请明确报告，不要用其他工具代跑或编造耗时。',
   '回传版本、输入摘要、实验误差与重复计时，保留失败记录。不得上传私有输入。'].join('\n'))
  const body=$('#baseCompare')
  if(measured){
   body.innerHTML=`<div class="row">${segments('basescope',[['all','全部材料'],['FeO','FeO'],['Pd','Pd']],mode)}
   ${options('baselineCandidate','对比计算方法',models.map(modelChoice),'M05')}</div><div id="baselineValues"></div>`
   function compare(){
    const ref=byId(b.model),v=byId($('#baselineCandidate').value)
    const a=stat(ref,mode),c=stat(v,mode)
    $('#baselineValues').innerHTML=[['error','谱形 MAE','',6],['seconds','运行时间',' s',3]].map(([k,title,u,n])=>
     `<div class="row baseMetric"><h3>${title}</h3><b>${relativeDelta(k==='error'?sortKey(c[k]):c[k],k==='error'?sortKey(a[k]):a[k])}</b></div>`+
     bar('基线',a[k],Math.max(a[k],c[k]),u,n,'#b57221')+bar('当前方法',c[k],Math.max(a[k],c[k]),u,n,'#215ade')).join('')+
     `<p>同一实验窗口和硬件，数值越低越好。该基线仍未通过恒定谱检验。</p>`
    $('#baselineNext').href=`#front/${v.id}/${mode}/variant?ref=${b.model}`
   }
   bind('basescope',s=>{mode=s;togglePress('basescope',s);compare()})
   $('#baselineCandidate').onchange=compare;compare()
  }else if(paper){
   body.innerHTML=`<h3>与其他程序的谱形相关性</h3><div class="row paperControls">${segments('basephysics',[['3','相互作用'],['2','独立粒子']],'3')}
   ${options('baseSite','吸收位点',[['all','13 个位点中位数'],...ti.samples.map((s,i)=>[String(i),s[1]])],'all')}</div><div id="baselineValues"></div>
   <p>Spearman 相关系数由论文表 V 反算。只能读出程序间一致性，实验误差和统一计时均待复算。</p>`
   let which=3
   function show(){
    const site=$('#baseSite').value
    $('#baselineValues').innerHTML=b.pairs.map(i=>{
     const other=ti.pairs[i].find(t=>t!==m.id)
     const rho=t=>1-10**t[which+2*i]
     const score=site==='all'?num(ti.samples.map(rho)):rho(ti.samples[+site])
     return bar('与 '+methods.find(x=>x.id===other).name,score,1,'',4,'#3471de')
    }).join('')
    $('#baselineNext').href='#literature/'+(site==='all'?'all':'ti'+site)+'/'+(which===3?'interaction':'independent')
   }
   bind('basephysics',k=>{which=+k;togglePress('basephysics',k);show()})
   $('#baseSite').onchange=show;show()
  }else{
   body.innerHTML=`<div class="pendingChart"><div><b>${esc(obs[b.observable][3])}</b><span>待复算</span></div><div><b>运行时间</b><span>待计时</span></div></div><p>${esc(b.conditions)} 需固定版本、输入与参考后再计分。</p>`
  }
 }
 bind('basefilter',k=>{filter=k;mode='all';togglePress('basefilter',k);paint()})
 $('#baseQuery').oninput=e=>{text=cleanName(e.target.value);mode='all';paint()}
 paint()
}
