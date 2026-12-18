'use strict'
const modelChoice=v=>[v.id,v.id+'　'+mName(v)+' · '+field(v)]
const has=(table,key)=>Object.hasOwn(table,key)
function architecture(key,id,step){
 const a=architectures[has(architectures,key)?key:byId(S.active).architecture]
 const family=models.filter(r=>r.architecture===a.id)
 const v=family.find(r=>r.id===(id||S.active))||family.sort(accurate)[0]
 if(v)S.active=v.id
 const m=S.material
 const stage=a.stages.find(s=>s.id===step)||a.stages.find(s=>s.id==='response')||a.stages[0]
 const impl=s=>components[v?v.components[s.id]:s.options[0]]
 const comp=impl(stage)
 const url='#architectures/'+a.id+'/'+(v?.id||'proposal')+'/'
 history.replaceState(null,'',url+stage.id)
 main.innerHTML=subtitle('计算架构','<a class="soft" href="#front/'+S.active+'/'+S.scope+'/arch">架构排名 ↗</a><a class="primary" href="#join/architecture">＋ 新架构</a>','XAS　/　架构与实现')+
 '<section class="panel arch"><div class="row">'+options('architecture','选择架构',Object.values(architectures).map(a=>[a.id,a.id+'　'+a.title]),a.id)+
 (v?options('implementation','选择实现',family.map(modelChoice),v.id):tag('设计提案'))+'</div><p>'+esc(a.hypothesis)+'</p>'+
 '<div class="graphframe"><svg id="edges" aria-hidden="true"></svg><div class="pipeline">'+a.stages.map((s,i)=>{
  const loop=a.feedback.find(f=>f.stage===s.id)
  return '<a href="'+url+s.id+'" class="node '+(s===stage?'on':'')+'"><span class="num">'+String(i+1).padStart(2,'0')+(loop?'　↻ 反馈':'')+'</span><strong>'+esc(s.title)+'</strong><span>'+esc(impl(s).name)+'</span></a>'
 }).join('')+'</div></div><div class="row archlinks"><span>选择节点查看计算原理和替换条件</span>'+(v?'<a href="#history/'+v.id+'">版本对照 →</a>':'')+'</div></section>'+
 '<div class="duo"><section class="panel stage"><div class="row"><h2>'+esc(comp.name)+'</h2>'+tag(comp.language,'light')+'</div><p>'+esc(comp.description)+'</p>'+
 '<div class="io">'+esc(stage.inputs.join(' + '))+'　→　'+esc(stage.output)+'</div>'+
 a.feedback.filter(f=>f.stage===stage.id).map(f=>'<p>↻ '+esc(f.state)+' · '+esc(f.stop)+'</p>').join('')+
 '<p><b>验收</b>　'+esc(comp.check)+'</p><p><b>实验</b>　'+esc(a.experiment)+'</p>'+
 '<details><summary>实现与依赖</summary><p><code>'+esc(comp.entry)+'</code></p>'+
 a.stages.map(s=>'<p>'+esc(s.inputs.join(' + '))+' → <b>'+esc(s.title)+'</b> → '+esc(s.output)+'</p>').join('')+
 '<a href="'+tree+'architectures/'+a.id+'.json">架构文件 ↗</a></details>'+
 '<div class="tools"><a class="primary" href="#join/component/'+(v?.id||S.active)+'/'+stage.id+'">改进这个环节 ＋</a>'+
 (v?'<a class="soft" href="#reality/'+v.id+'/'+(v.id==='M05'?'M07':'M05')+'/'+m+'">查看实验误差 ↗</a>':'')+'</div></section>'+
 '<section class="panel pale"><div class="row"><h2>'+m+' · 吸收位点</h2>'+segments('mat',[['FeO','FeO'],['Pd','Pd']],m)+'</div><svg class="map3d" tabindex="0" role="img" aria-label="晶格结构，可拖动或用方向键旋转"></svg><div class="tools">'+segments('geom',[['local','局域'],['cell','晶胞']],'local')+'<button class="soft" id="showPath" aria-pressed="false">几何路径</button><button class="plain" id="rotate">旋转</button><button class="plain" id="reset">复位</button></div><p id="dist"></p></section></div>'+
 (v?runtime(v,m):'')+(m==='FeO'?'<details class="panel extra" id="probe"><summary>温度、缺氧与磁序对照</summary><div id="study"></div></details>':'')
 $('#architecture').onchange=e=>location.hash='#architectures/'+e.target.value+'//'+stage.id
 if(v)$('#implementation').onchange=e=>location.hash='#architectures/'+a.id+'/'+e.target.value+'/'+stage.id
 bind('mat',choice=>{S.material=choice;if(S.scope!=='all'){S.scope=choice;S.limit=null}architecture(a.id,v?.id,stage.id)})
 lattice(m)
 $$('.node').forEach(node=>node.addEventListener('click',()=>{
  if(innerWidth<=700)requestAnimationFrame(()=>{if($('.stage'))$('.stage').scrollIntoView({block:'start'})})
 }))
 if($('#probe'))$('#probe').ontoggle=()=>{if($('#probe')?.open)study('thermal')}
 draw=()=>{
  drawGraph(a,stage)
  if($('#conv'))mini($('#conv'),[v.systems[m].trials.find(t=>t.wall===stat(v,m).seconds).scf.map(x=>Math.log10(Math.max(x,.00001)))])
 }
 draw()
}
function runtime(v,m){
 const r=v.systems[m].trials.find(t=>t.wall===stat(v,m).seconds)
 const labels={atomic:'原子势',pot:'电子势',xsph:'相移',fms:'多重散射',mkgtr:'吸收截面'}
 const stages=Object.entries(r.stages).sort((a,b)=>b[1]-a[1])
 const localLog=local?'<a href="workbench.html#chain/'+v.variant+'/'+m+'">原始日志 ↗</a>':''
 return '<section class="panel performance"><div class="row"><h2>'+v.id+' · '+m+' 耗时</h2><a href="#spectra/'+v.id+'/'+m+'">对照光谱 ↗</a></div>'+
 stages.slice(0,3).map(([k,t])=>'<div class="timebar"><span>'+esc(labels[k]||k)+'</span><div><i style="width:'+100*t/r.wall+'%"></i></div><strong>'+fmt(t,2)+' s</strong></div>').join('')+
 (r.scf.length?'<div class="conv"><strong>自洽电荷距离<br>log₁₀ · 按迭代顺序</strong><svg id="conv" role="img" aria-label="自洽迭代收敛过程"></svg></div>':'')+
 '<details><summary>展开分模块计时</summary><p>中位轮次 '+fmt(r.wall)+' 秒</p><div class="timelog">'+stages.map(([k,t])=>'<span>'+esc(k)+'　'+fmt(t,4)+' s</span>').join('')+'</div>'+localLog+'</details></section>'
}
function study(which,diff=false){
 const choices={thermal:['温度','T100','T300','100 K','300 K','相关 Debye 近似，假设 Θᴅ 为 400 K。'],defect:['缺氧','perfect','vacancy','完整','少一个近邻氧','静态移除一个近邻氧，未做弛豫和电荷补偿。'],spin:['磁序','aligned','alternate','平行','逐层反向','固定 spinph 幅值 4，仅自旋向上通道。']}
 const [_,a,b,n1,n2,note]=choices[which],y1=DB.probes[a],y2=DB.probes[b]
 $('#study').innerHTML='<div class="row">'+segments('probe',Object.entries(choices).map(([k,v])=>[k,v[0]]),which)+'<button class="soft" id="diff">'+(diff?'叠加':'两谱之差')+'</button></div>'+plotFrame()+'<p>FeO · M05 独立条件对照，不计分。'+note+'　横轴为标称边相对能量（eV）。</p>'
 const prev=draw?.base||draw
 const fn=()=>{prev?.();if($('#probe')?.open)plot(diff?[[n2+' − '+n1,y2.map((y,i)=>y-y1[i])]]:[[n1,y1],[n2,y2]])}
 fn.base=prev||(()=>{});draw=fn;draw()
 bind('probe',k=>study(k,diff))
 $('#diff').onclick=()=>study(which,!diff)
}
function lattice(m){
 const a=systems[m].lattice,cell={lengths:[a],edges:[],atoms:[],corners:[],sites:m==='Pd'?4:8},atoms=[]
 for(let i=-2;i<=2;i++)for(let j=-2;j<=2;j++)for(let k=-2;k<=2;k++){
  const coord=[i,j,k].map(t=>t*a/2),r=Math.hypot(...coord)
  const el=(i+j+k)%2?'O':systems[m].element
  if(m==='Pd'&&el==='O')continue
  if(r<=4)atoms.push([...coord,el,r])
  if([i,j,k].every(n=>n>=0))cell.atoms.push([...coord.map(t=>t-a/2),el])
 }
 for(let i=0;i<8;i++){
  cell.corners.push([1,2,4].map(j=>i&j?a/2:-a/2))
  for(let j=0;j<i;j++)if([1,2,4].includes(i^j))cell.edges.push([i,j])
 }
 structure(atoms.sort((a,b)=>a[4]-b[4]),cell)
}
function catalog(id,mode){
 const list=['xas-k','foil','tio','kernel','inverse'].map(k=>tasks[k]).concat(Object.values(tasks).filter(t=>!['xas-k','foil','tio','kernel','inverse'].includes(t.id)))
 let asMap=mode==='map'
 const observables=[...new Set(list.map(t=>t.observable))]
 const methods=[...new Set(list.flatMap(t=>t.methods))],materials=[...new Set(list.flatMap(t=>t.systems))]
 main.innerHTML=subtitle('XAS 题库',segments('layout',[['list','题目'],['map','关系图']],asMap?'map':'list')+'<a class="primary" href="'+repo+'/issues/new?template=task.yml">＋ 提议新题</a>','Open First Principles　/　研究问题')+
 '<div class="library"><section class="panel"><div class="tools">'+options('system','物质体系',[['','全部体系'],...materials.map(m=>[m,m])],'')+options('method','方法',[['','全部方法'],...methods.map(m=>[m,m])],'')+options('observable','物理量',[['','全部物理量'],...observables.map(m=>[m,m])],'')+'</div><div id="taskrows"></div></section><section class="panel pale" id="question"></section></div>'
 function show(key){
  const el=$('#question'),items=list.filter(t=>(!$('#system').value||t.systems.includes($('#system').value))&&(!$('#method').value||t.methods.includes($('#method').value))&&(!$('#observable').value||t.observable===$('#observable').value))
  const t=items.find(t=>t.id===key)||items[0]
  $('#taskrows').innerHTML=items.map(r=>'<button class="taskrow '+(r===t?'selected':'')+'" data-task="'+r.id+'"><span><strong>'+esc(r.title)+'</strong><span>'+esc(r.systems.join(' · '))+'　/　'+esc(r.observable)+'</span></span>'+tag(r.status==='development'?'开发集':'征集数据',r.status==='development'?'green':'')+'</button>').join('')||'<p>当前组合还没有题目。<button id="undo" class="plain">清除筛选</button></p>'
  el.innerHTML=t?'<h2>'+esc(t.title)+'</h2><p>'+esc(t.summary)+'</p><h3>目标物理量</h3><p>'+esc(t.observable)+'</p><h3>可探索的方法</h3><div class="tools">'+t.methods.map(k=>tag(k,'white')).join('')+'</div><h3>验收</h3><p>'+esc(t.metric)+'</p><p>'+esc(t.requirement)+'</p><div class="tools">'+(t.id==='xas-k'?'<a href="#front" class="primary">查看前沿 ↗</a>':'<a href="#join/benchmark/'+t.id+'" class="primary">补充数据 ↗</a>')+'<a href="'+esc(t.source)+'">参考文献 ↗</a></div>':'<h2>待补充的研究问题</h2>'
  if(asMap&&items.length)mapTasks(items,t,show)
  if(t)history.replaceState(null,'','#tasks/'+t.id+(asMap?'/map':''))
  id=t?.id
  bind('task',k=>{show(k);if(innerWidth<920)el.scrollIntoView()})
  if($('#undo'))$('#undo').onclick=()=>catalog()
 }
 bind('layout',val=>{
   asMap=val==='map'
   $$('.title [data-layout]').forEach(e=>e.setAttribute('aria-pressed',e.dataset.layout===val))
   $('.library').classList.toggle('expanded',asMap)
   show(id)
 })
 $('#observable').onchange=$('#system').onchange=$('#method').onchange=()=>show(id)
 $('.library').classList.toggle('expanded',asMap)
 show(id)
}
function mapTasks(items,focus,show){
 const left=[...new Set(items.flatMap(t=>t.methods))],right=[...new Set(items.map(t=>t.observable))]
 const levels=Math.max(3,left.length,right.length,items.length),h=levels*74+56
 const nodes=[left,items.map(t=>t.systems.join(' · ')),right]
 const center=(k,i)=>42+(h-42)*(i+.5)/nodes[k].length
 const pos=[0,300,600]
 const curve=(k,i,j,on)=>{
   const x=pos[k]+195,b=pos[k+1],y=center(k,i),z=center(k+1,j)
   return '<path d="M'+x+' '+y+'C'+(x+58)+' '+y+' '+(b-58)+' '+z+' '+b+' '+z+'" stroke="'+(on?'#2750ce':'#c8d3e8')+'" stroke-width="'+(on?3:1.8)+'" fill="none"/>'
 }
 let links='',content=''
 for(const active of [false,true])items.forEach((t,i)=>{
   if((t===focus)!==active)return
   t.methods.forEach(method=>links+=curve(0,left.indexOf(method),i,active))
   links+=curve(1,i,right.indexOf(t.observable),active)
 })
 nodes.forEach((col,k)=>{
   content+=label(pos[k]+97,24,['方法','体系与题目','物理量'][k],'middle','mapname')
   col.forEach((n,i)=>{
    const chosen=k===0?focus.methods.includes(n):k===2?n===focus.observable:items[i]===focus
    const y=center(k,i),x=pos[k],key=k+'-'+i
    content+='<g class="mapnode '+(chosen?'hot':'')+'" role="button" tabindex="0" aria-label="'+esc(n)+'" data-map="'+key+'"><rect x="'+x+'" y="'+(y-28)+'" rx="11" width="195" height="56"/>'+
      label(x+97,y+(k===1?-3:5),n,'middle','maptext')+(k===1?label(x+97,y+17,items[i].title,'middle','mapdesc'):'')+'</g>'
   })
 })
 $('#taskrows').innerHTML='<div class="scroll"><svg class="network" role="group" aria-label="候选方法、题目与物理量之间的对应关系" viewBox="-2 0 799 '+h+'">'+links+content+'</svg></div><p>蓝线标出当前题目可探索的方法。选择两侧节点可筛选，选中间查看验收。</p>'
 bind('map',key=>{
  const [k,i]=key.split('-').map(Number)
  if(k===1){show(items[i].id);return}
  const el=$(k===0?'#method':'#observable')
  el.value=el.value===nodes[k][i]?'':nodes[k][i];show(focus.id)
 })
 $$('[data-map]').forEach(g=>g.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();g.onclick()}})
}
function plotFrame(){return '<div id="key"></div><div class="drawing"><svg id="plot" tabindex="0" role="img" aria-label="光谱对比图，左右键查值"></svg><div id="tip" hidden></div></div>'}
function spectra(id,mat,qp=''){
 const v=byId(id)||byId(S.active),m=has(systems,mat)?mat:S.material,meta=systems[m]
 S.active=v.id;S.material=m
 if(S.scope!=='all'&&S.scope!==m){S.scope=m;S.limit=null}
 const query=new URLSearchParams(qp),other=models.filter(t=>t!==v)
 const b=other.find(t=>t.id===query.get('vs'))||other.find(t=>t.id===(v.id==='M05'?'M07':'M05'))||other[0]
 const mode=['diff','derivative'].includes(query.get('view'))?query.get('view'):'overlay'
 const scan=meta.scans.find(s=>s.id===query.get('scan'))
 const peak=query.get('norm')==='peak',abs=query.get('axis')==='absolute'
 const scale=a=>peak?a.map(v=>v/Math.max(...a)):a
 const exp=average((scan?[scan]:meta.scans).map(s=>scale(s.mu)))
 let series=[[v.id,scale(v.systems[m].mu)],[b.id,scale(b.systems[m].mu)],['实验',exp]]
 if(mode==='diff')series=series.slice(0,2).map(([k,a])=>[k+' − 实验',a.map((x,i)=>x-exp[i])])
 if(mode==='derivative')series=series.map(([k,a])=>[k,a.map((x,i)=>{const p=Math.max(0,i-1),n=Math.min(120,i+1);return (a[n]-a[p])/((n-p)*.25)})])
 const changed=Object.keys(v.components).filter(k=>v.components[k]!==b.components[k])
 const unit=abs?meta.edge:0
 const caption=mode==='derivative'?'一阶导数（eV⁻¹）':mode==='diff'?'强度差':'归一化强度'
 const set=(name,val,newId=v.id,newMat=m)=>{
  query.set(name,val);spectra(newId,newMat,query.toString())
 }
 query.set('vs',b.id)
 if(!scan)query.delete('scan')
 history.replaceState(null,'','#spectra/'+v.id+'/'+m+'/'+query.toString())
 main.innerHTML=subtitle('光谱对照',segments('mat',[['FeO','FeO'],['Pd','Pd']],m)+'<a href="#reality/'+v.id+'/'+b.id+'/'+m+'" class="soft">实验误差 ↗</a><button id="export" class="soft">导出光谱 ↓</button>','XAS　/　'+m+' · '+meta.element+' K')+
 '<div class="feature"><section class="panel specplot"><div class="tools compare">'+options('model','主方案',models.map(modelChoice),v.id)+'<b>对比</b>'+options('other','对照',other.map(modelChoice),b.id)+'</div>'+
 '<div class="row">'+segments('view',[['overlay','叠加'],['diff','残差'],['derivative','一阶导数']],mode)+options('scan','实验谱',[['mean','全部实验均值'],...meta.scans.map(s=>[s.id,s.station+' · '+s.date])],scan?.id||'mean')+'</div>'+
 plotFrame()+'<div class="tools">'+options('axis','横坐标',[['offset','相对能量 · eV'],['absolute','绝对能量 · eV']],abs?'absolute':'offset')+options('norm','归一化',[['area','窗口均值'],['peak','峰高归一']],peak?'peak':'area')+'<span>'+caption+'</span></div></section>'+
 '<aside class="panel pale compareinfo"><h2>组件消融</h2><p>'+esc(changed.length===1?'只改变'+(components[v.components[changed[0]]]?.stage==='potential'?'电子势':changed[0]==='hole'?'芯空穴模型':'求解器'):'多项同时变化，无法分离贡献')+'</p>'+
 [v,b].map(t=>'<div class="summary"><a href="#architectures/'+t.architecture+'/'+t.id+'">'+t.id+' · '+mName(t)+' ↗</a><p>'+field(t)+'</p><div class="row"><strong>'+fmt(stat(t,m).error,6)+'</strong><span>'+fmt(stat(t,m).seconds)+' s</span></div></div>').join('')+
 '<p>固定评分口径，显示 '+m+' 全部实验的 MAE 和时间。</p>'+
 '<a href="#front/'+v.id+'/'+m+'/variant">返回材料前沿 →</a></aside></div>'+
 heatMap(v)+repeat(v,m)+(local?'<div class="strip"><a href="workbench.html#evidence/'+v.variant+'/'+m+'">逐轮日志与复核 ↗</a><a href="workbench.html#spectra">跨站实验库 ↗</a></div>':'')
 $('#model').onchange=e=>set('vs',e.target.value===b.id?v.id:b.id,e.target.value)
 $('#other').onchange=e=>set('vs',e.target.value)
 for(const name of ['axis','norm','scan'])$('#'+name).onchange=e=>set(name,e.target.value)
 bind('mat',choice=>set('scan','mean',v.id,choice));bind('view',k=>set('view',k))
 bind('trace',key=>{const [mat,scan]=key.split('/');query.set('view','diff');set('scan',scan,v.id,mat);window.scrollTo(0,0)})
 $('#export').onclick=()=>save({method:v.id,control:b.id,material:m,experiment:scan?.id||'mean',mode,normalization:peak?'peak':'window',energy_eV:exp.map((_,i)=>unit+10+i/4),series,credit:docs+'data.md',authors:(scan?[scan]:meta.scans).map(({id,authors,doi})=>({id,authors,doi})),license:'CC BY 4.0 · processed XASDB experiment'},'xas-'+m+'-'+v.id)
 draw=()=>plot(series,unit);draw()
}
function heatMap(v){
 const records=[]
 for(const [m,x] of Object.entries(systems))for(const t of x.scans){
  const diff=t.mu.map((y,i)=>v.systems[m].mu[i]-y)
  records.push({m,t,diff:Array.from({length:6},(_,i)=>mean(diff.slice(i*20,i===5?121:i*20+20)))})
 }
 const max=Math.max(...records.flatMap(r=>r.diff.map(Math.abs)))
 return '<section class="panel heat"><div class="row"><h2>材料残差 · '+v.id+'</h2><span>计算减实验　蓝低 · 橙高</span></div><div class="scroll"><table><thead><tr><th>实验</th>'+Array.from({length:6},(_,i)=>'<th>'+(10+i*5)+'–'+(15+i*5)+' eV</th>').join('')+'</tr></thead><tbody>'+
 records.map(r=>'<tr><td><button class="plain" data-trace="'+r.m+'/'+r.t.id+'">'+r.m+' · '+esc(r.t.station)+' '+r.t.date.slice(0,4)+'</button></td>'+r.diff.map(x=>'<td style="background:rgba('+(x>0?'241,155,74':'81,131,235')+','+(.06+.4*Math.abs(x)/(max||1))+')">'+fmt(x)+'</td>').join('')+'</tr>').join('')+'</tbody></table></div></section>'
}
function repeat(v,m){
 const pairs=[],scans=systems[m].scans
 for(let i=0;i<scans.length;i++)for(const b of scans.slice(0,i)){
  const a=scans[i]
  pairs.push([a.station+' '+a.date+' / '+b.station+' '+b.date,mean(a.mu.map((y,k)=>Math.abs(y-b.mu[k])))])
 }
 return '<details class="panel extra"><summary>'+m+' 实验间差异 · '+pairs.length+' 对</summary><p>同一标称材料可能来自不同批次，沿用固定窗归一化。</p>'+pairs.map(([k,t])=>'<div class="row"><span>'+esc(k)+'</span><strong>MAE '+fmt(t,6)+'</strong></div>').join('')+'</details>'
}

function structure(atoms,cell){
 const svg=$('.map3d');svg.setAttribute('viewBox','0 0 314 264')
 let yaw=.42,pitch=.5,path=false,crystal=false,drag
 const near=atoms.filter(t=>Math.abs(t[4]-atoms[1][4])<.02)
 const other=near.slice(1).sort((a,b)=>distance(a,near[0])-distance(b,near[0]))[0]
 function distance(a,b){return Math.hypot(a[0]-b[0],a[1]-b[1],a[2]-b[2])}
 function draw(){
  function project([a,b,c,el,r],i){
   const x=a*Math.cos(yaw)-c*Math.sin(yaw),z=a*Math.sin(yaw)+c*Math.cos(yaw)
   return {x:157+28*x,y:131+28*(b*Math.cos(pitch)-z*Math.sin(pitch)),z:b*Math.sin(pitch)+z*Math.cos(pitch),el,i,r}
  }
  const pts=atoms.map(project)
  function bond(p,q,highlight=false){return '<line x1="'+p.x+'" y1="'+p.y+'" x2="'+q.x+'" y2="'+q.y+'" stroke="'+(highlight?'#dc511d':'#a6bbd3')+'" stroke-width="'+(highlight?3:1.4)+'"/>'}
  if(crystal && cell){
   const frame=cell.corners.map(project)
   let scene=cell.edges.map(([i,j])=>bond(frame[i],frame[j])).join('')
   for(const p of cell.atoms.map(project).sort((a,b)=>a.z-b.z)){
    const radius=(p.el==='O'?6.8:9.5)*(1+.04*p.z)
    scene+='<g><title>'+p.el+'</title><circle cx="'+p.x+'" cy="'+p.y+'" r="'+radius+'" fill="'+(p.el==='O'?'#dc652c':'#2259ac')+'" stroke="white" stroke-width="1"/><circle cx="'+(p.x-.3*radius)+'" cy="'+(p.y-.32*radius)+'" r="'+.32*radius+'" fill="#ffffff55"/></g>'
   }
   svg.innerHTML=scene
   $('#dist').textContent='a = '+fmt(cell.lengths[0],4)+' Å　晶胞内 '+cell.sites+' 个原子。边界包含周期像。'+(cell.atoms.some(x=>x[3]==='O')?'蓝色为金属，橙色为氧。':'')
   return
  }
  let out=near.map(a=>bond(pts[0],pts[atoms.indexOf(a)])).join('')
  if(path){const a=pts[1],b=pts[atoms.indexOf(other)];out+=bond(pts[0],a,true)+bond(a,b,true)+bond(b,pts[0],true)}
  for(const p of [...pts].sort((a,b)=>a.z-b.z)){
   const radius=p.i===0?15:(p.r<near[0][4]+.02?9:6)*(1+.043*p.z)
   out+='<g><title>'+p.el+' · '+fmt(p.r,3)+' Å</title><circle cx="'+p.x+'" cy="'+p.y+'" r="'+radius+'" fill="'+(!p.i?'#0b388c':p.el==='O'?'#dc652c':p.r<near[0][4]+.02?'#087e80':'#859fce')+'" stroke="white" stroke-width="1.2"/><circle cx="'+(p.x-radius*.28)+'" cy="'+(p.y-radius*.29)+'" r="'+(radius*.31)+'" fill="#ffffff44"/></g>'
  }
  svg.innerHTML=out+'<text x="157" y="135" font-weight="600" fill="white" text-anchor="middle" font-size="12">'+pts[0].el+'</text>'
  $('#dist').textContent=path?'中心 → '+near[0][3]+' → '+other[3]+' → 中心　几何总长 '+fmt(near[0][4]+distance(near[0],other)+other[4],3)+' Å':atoms.length+' 个原子　第一壳层　'+near.length+' × '+near[0][3]+'　'+fmt(near[0][4],3)+' Å'
 }
 svg.onpointerdown=e=>{drag=[e.clientX,e.clientY];svg.setPointerCapture(e.pointerId)}
 svg.onpointermove=e=>{if(drag){yaw+=(e.clientX-drag[0])*.012;pitch+=(e.clientY-drag[1])*.012;drag=[e.clientX,e.clientY];draw()}}
 svg.onpointerup=svg.onpointercancel=()=>drag=null
 svg.onkeydown=e=>{if(e.key.startsWith('Arrow')){e.preventDefault();yaw+=e.key==='ArrowLeft'?-.15:e.key==='ArrowRight'?.15:0;pitch+=e.key==='ArrowUp'?-.15:e.key==='ArrowDown'?.15:0;draw()}}
 bind('geom',v=>{
   crystal=v==='cell'&&!!cell
   document.querySelectorAll('[data-geom]').forEach(el=>el.setAttribute('aria-pressed',el.dataset.geom===(crystal?'cell':'local')))
   $('#showPath').disabled=crystal
   draw()
 })
 $('#reset').onclick=()=>{yaw=.42;pitch=.5;draw()}
 $('#rotate').onclick=()=>{yaw+=Math.PI/6;draw()}
 $('#showPath').onclick=e=>{path=!path;e.target.setAttribute('aria-pressed',path);draw()}
 draw()
}

// Draw dependencies from declared data ports. A feedback edge is a bounded inner loop.
function drawGraph(a,active){
 const svg=$('#edges')
 if(!svg)return
 const frame=svg.getBoundingClientRect(),vertical=matchMedia('(max-width:920px)').matches
 const boxes=$$('.pipeline .node').map(el=>{
  const b=el.getBoundingClientRect(),l=b.left-frame.left,r=b.right-frame.left,t=b.top-frame.top,z=b.bottom-frame.top
  return vertical?{l:t,r:z,t:l,z:r,c:(z+t)/2,h:(l+r)/2}:{l,r,t,z,c:(l+r)/2,h:(t+z)/2}
 })
 const xy=(x,y)=>vertical?y+','+x:x+','+y
 let html=['#92a4c1','#275ed4','#087663'].map((fill,i)=>'<marker id="arrow'+i+'" markerWidth="6" markerHeight="6" refX="5.6" refY="3" orient="auto"><path d="M0 0L6 3L0 6Z" fill="'+fill+'"/></marker>').join('')
 const link=(p,k,t)=>'<path class="link l'+k+'" d="'+p+'" marker-end="url(#arrow'+k+')"><title>'+esc(t)+'</title></path>'
 let lane=0
 a.stages.forEach((node,j)=>{
  const dest=boxes[j]
  for(const input of node.inputs){
   const i=a.stages.findIndex(s=>s.output===input)
   if(i<0)continue
   const src=boxes[i],k=node.id===active.id||a.stages[i].id===active.id?1:0
   if(j===i+1){
    html+=link('M'+xy(src.r,src.h)+'L'+xy(dest.l,dest.h),k,input)
   }else{
    const top=lane++%2===0
    const a=top?src.t:src.z,b=top?dest.t:dest.z,y=top?a-(vertical?16:31):a+(vertical?16:31)
    const s=top?-1:1
    html+=link('M'+xy(src.c,a)+'L'+xy(src.c,y-8*s)+'Q'+xy(src.c,y)+' '+xy(src.c+8,y)+'L'+xy(dest.c-8,y)+'Q'+xy(dest.c,y)+' '+xy(dest.c,y-8*s)+'L'+xy(dest.c,b),k,input)
    if(!vertical)html+=label((src.c+dest.c)/2,top?y-9:y+21,({sites:'位点坐标',phases:'散射相移'})[input]||input,'middle','wirelabel')
   }
  }
  for(const f of a.feedback.filter(x=>x.stage===node.id)){
   const {c,z}=dest,h=z+(vertical?21:40),w=vertical?16:35
   html+=link('M'+xy(c+w,z)+'C'+xy(c+w,h)+' '+xy(c-w,h)+' '+xy(c-w,z),2,f.state)
   if(!vertical)html+=label(c,z+52,f.state,'middle','wirelabel feedback')
  }
 })
 svg.innerHTML=html
}
