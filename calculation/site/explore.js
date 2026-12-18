'use strict'
const modelChoice=v=>[v.id,display(v)]
const has=(table,key)=>Object.hasOwn(table,key)
function runtime(v,m){
 const r=v.systems[m].trials.find(t=>t.wall===stat(v,m).seconds)
 const labels={atomic:'原子势',pot:'电子势',xsph:'相移',fms:'多重散射',mkgtr:'吸收截面'}
 const stages=Object.entries(r.stages).sort((a,b)=>b[1]-a[1])
 const localLog=local?'<a href="workbench.html#chain/'+v.variant+'/'+m+'">原始日志 ↗</a>':''
 return '<section class="panel performance"><div class="row"><h2>'+display(v)+' · '+m+' 耗时</h2><a href="#spectra/'+v.id+'/'+m+'">对照光谱 ↗</a></div>'+
 stages.slice(0,3).map(([k,t])=>'<div class="timebar"><span>'+esc(labels[k]||k)+'</span><div><i style="width:'+100*t/r.wall+'%"></i></div><strong>'+fmt(t,2)+' s</strong></div>').join('')+
 (r.scf.length?'<div class="conv"><strong>自洽电荷距离<br>log₁₀ · 按迭代顺序</strong><svg id="conv" role="img" aria-label="自洽迭代收敛过程"></svg></div>':'')+
 '<details><summary>展开分模块计时</summary><p>中位轮次 '+fmt(r.wall)+' 秒</p><div class="timelog">'+stages.map(([k,t])=>'<span>'+esc(k)+'　'+fmt(t,4)+' s</span>').join('')+'</div>'+localLog+'</details></section>'
}
function study(which,diff=false){
 const choices={thermal:['温度','T100','T300','100 K','300 K','相关 Debye 近似，假设 Θᴅ 为 400 K。'],defect:['缺氧','perfect','vacancy','完整','少一个近邻氧','静态移除一个近邻氧，未做弛豫和电荷补偿。'],spin:['磁序','aligned','alternate','平行','逐层反向','固定 spinph 幅值 4，仅自旋向上通道。']}
 const [_,a,b,n1,n2,note]=choices[which],y1=DB.probes[a],y2=DB.probes[b]
 $('#study').innerHTML='<div class="row">'+segments('probe',Object.entries(choices).map(([k,v])=>[k,v[0]]),which)+'<button class="soft" id="diff">'+(diff?'叠加':'两谱之差')+'</button></div>'+plotFrame()+'<p>FeO · 加速 LU 与终态芯空穴对照，不计分。'+note+'　横轴为标称边相对能量（eV）。</p>'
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
 let series=[[display(v),scale(v.systems[m].mu)],[display(b),scale(b.systems[m].mu)],['实验',exp]]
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
 [v,b].map(t=>'<div class="summary"><a href="#architectures/'+t.architecture+'/'+t.id+'">'+mName(t)+' ↗</a><p>'+field(t)+'</p><div class="row"><strong>'+fmt(stat(t,m).error,6)+'</strong><span>'+fmt(stat(t,m).seconds)+' s</span></div></div>').join('')+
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
 return '<section class="panel heat"><div class="row"><h2>材料残差 · '+display(v)+'</h2><span>计算减实验　蓝低 · 橙高</span></div><div class="scroll"><table><thead><tr><th>实验</th>'+Array.from({length:6},(_,i)=>'<th>'+(10+i*5)+'–'+(15+i*5)+' eV</th>').join('')+'</tr></thead><tbody>'+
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
