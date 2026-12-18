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
 main.innerHTML=subtitle('计算架构','<a class="soft" href="#front/'+S.active+'/'+S.scope+'/arch">架构排名 ↗</a><a class="primary" href="'+repo+'/issues/new?template=architecture.yml">＋ 新架构</a>','XAS　/　架构与实现')+
 '<section class="panel arch"><div class="row">'+options('architecture','选择架构',Object.values(architectures).map(a=>[a.id,a.id+'　'+a.title]),a.id)+
 (v?options('implementation','选择实现',family.map(modelChoice),v.id):tag('设计提案'))+'</div><p>'+esc(a.hypothesis)+'</p>'+
 '<div class="pipeline">'+a.stages.map((s,i)=>{
  const loop=a.feedback.find(f=>f.stage===s.id)
  return '<a href="'+url+s.id+'" class="node '+(s===stage?'on':'')+'"><span class="num">'+String(i+1).padStart(2,'0')+(loop?'　↻ 反馈':'')+'</span><strong>'+esc(s.title)+'</strong><span>'+esc(impl(s).name)+'</span></a>'
 }).join('')+'</div></section>'+
 '<div class="duo"><section class="panel stage"><div class="row"><h2>'+esc(comp.name)+'</h2>'+tag(comp.language,'light')+'</div><p>'+esc(comp.description)+'</p>'+
 '<div class="io">'+esc(stage.inputs.join(' + '))+'　→　'+esc(stage.output)+'</div>'+
 a.feedback.filter(f=>f.stage===stage.id).map(f=>'<p>↻ '+esc(f.state)+' · '+esc(f.stop)+'</p>').join('')+
 '<p><b>验收</b>　'+esc(comp.check)+'</p><p><b>实验</b>　'+esc(a.experiment)+'</p>'+
 '<details><summary>实现与依赖</summary><p><code>'+esc(comp.entry)+'</code></p>'+
 a.stages.map(s=>'<p>'+esc(s.inputs.join(' + '))+' → <b>'+esc(s.title)+'</b> → '+esc(s.output)+'</p>').join('')+
 '<a href="'+tree+'architectures/'+a.id+'.json">架构文件 ↗</a></details>'+
 '<a class="primary" href="'+repo+'/issues/new?template=component.yml&amp;architecture='+a.id+'&amp;stage='+stage.id+'">改进这个环节 ↗</a></section>'+
 '<section class="panel pale"><div class="row"><h2>'+m+' · 吸收位点</h2>'+segments('mat',[['FeO','FeO'],['Pd','Pd']],m)+'</div><svg class="map3d" tabindex="0" role="img" aria-label="晶格结构，可拖动或用方向键旋转"></svg><div class="tools">'+segments('geom',[['local','局域'],['cell','晶胞']],'local')+'<button class="soft" id="showPath" aria-pressed="false">几何路径</button><button class="plain" id="rotate">旋转</button><button class="plain" id="reset">复位</button></div><p id="dist"></p></section></div>'+
 (v?runtime(v,m):'')+(m==='FeO'?'<details class="panel extra" id="probe"><summary>温度、缺氧与磁序对照</summary><div id="study"></div></details>':'')
 $('#architecture').onchange=e=>location.hash='#architectures/'+e.target.value+'//'+stage.id
 if(v)$('#implementation').onchange=e=>location.hash='#architectures/'+a.id+'/'+e.target.value+'/'+stage.id
 bind('mat',choice=>{S.material=choice;if(S.scope!=='all'){S.scope=choice;S.limit=null}architecture(a.id,v?.id,stage.id)})
 lattice(m)
 if($('#probe'))$('#probe').ontoggle=()=>{if($('#probe')?.open)study('thermal')}
 if($('#conv')){
  draw=()=>mini($('#conv'),[v.systems[m].trials.find(t=>t.wall===stat(v,m).seconds).scf.map(x=>Math.log10(Math.max(x,.00001)))])
  draw()
 }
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
function catalog(id){
 const list=['xas-k','foil','tio','kernel','inverse'].map(k=>tasks[k]).concat(Object.values(tasks).filter(t=>!['xas-k','foil','tio','kernel','inverse'].includes(t.id)))
 const methods=[...new Set(list.flatMap(t=>t.methods))],materials=[...new Set(list.flatMap(t=>t.systems))]
 main.innerHTML=subtitle('XAS 题库','<a class="primary" href="'+repo+'/issues/new?template=task.yml">＋ 提议新题</a>','Open First Principles　/　研究问题')+
 '<div class="library"><section class="panel"><div class="tools">'+options('system','物质体系',[['','全部体系'],...materials.map(m=>[m,m])],'')+options('method','方法',[['','全部方法'],...methods.map(m=>[m,m])],'')+'</div><div id="taskrows"></div></section><section class="panel pale" id="question"></section></div>'
 function show(key){
  const el=$('#question'),items=list.filter(t=>(!$('#system').value||t.systems.includes($('#system').value))&&(!$('#method').value||t.methods.includes($('#method').value)))
  const t=items.find(t=>t.id===key)||items[0]
  $('#taskrows').innerHTML=items.map(r=>'<button class="taskrow '+(r===t?'selected':'')+'" data-task="'+r.id+'"><span><strong>'+esc(r.title)+'</strong><span>'+esc(r.systems.join(' · '))+'　/　'+esc(r.observable)+'</span></span>'+tag(r.status==='development'?'开发集':'征集数据',r.status==='development'?'green':'')+'</button>').join('')||'<p>当前组合还没有题目。<button id="undo" class="plain">清除筛选</button></p>'
  el.innerHTML=t?'<h2>'+esc(t.title)+'</h2><p>'+esc(t.summary)+'</p><h3>目标物理量</h3><p>'+esc(t.observable)+'</p><h3>可探索的方法</h3><div class="tools">'+t.methods.map(k=>tag(k,'white')).join('')+'</div><h3>验收</h3><p>'+esc(t.metric)+'</p><p>'+esc(t.requirement)+'</p><div class="tools">'+(t.id==='xas-k'?'<a href="#front" class="primary">查看前沿 ↗</a>':'<a href="'+repo+'/issues/new?template=task.yml" class="primary">补充数据 ↗</a>')+'<a href="'+esc(t.source)+'">参考文献 ↗</a></div>':'<h2>待补充的研究问题</h2>'
  if(t)history.replaceState(null,'','#tasks/'+t.id)
  bind('task',k=>{show(k);if(innerWidth<920)el.scrollIntoView()})
  if($('#undo'))$('#undo').onclick=()=>catalog()
 }
 $('#system').onchange=$('#method').onchange=()=>show()
 show(id)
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
 main.innerHTML=subtitle('光谱对照',segments('mat',[['FeO','FeO'],['Pd','Pd']],m)+'<button id="export" class="soft">导出光谱 ↓</button>','XAS　/　'+m+' · '+meta.element+' K')+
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
