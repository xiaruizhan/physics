'use strict'

// Draft references stay in this tab. Only explicit saves reach local storage.
// The hash contains at most a public model, material or an opaque local key.
const labDrafts = (() => {
 const memory=new Map(),key='ofp.instrument/'
 let latest=''
 const failed=new Set(), edits=new Map()
 try{for(const [id,name] of JSON.parse(sessionStorage.getItem(key+'edits')||'[]'))edits.set(id,name)}catch{}
 function remember(){try{sessionStorage.setItem(key+'edits',JSON.stringify([...edits]))}catch{}}
 const id=()=>globalThis.crypto?.randomUUID?.()||String(Date.now())+Math.random().toString(36).slice(2)
 function get(k){
  if(!k)try{k=latest||sessionStorage.getItem(key+'last')}catch{k=latest}
  if(!k)return null
  let raw=memory.get(k)
  if(!raw)try{raw=sessionStorage.getItem(key+k)}catch{}
  if(!raw)return null
  try{
   const p=JSON.parse(raw)
   return {...validateProject(p),id:p.id,job:p.job}
  }catch{return null}
 }
 function saveDraft(p,storeRoute=true){
  const raw=JSON.stringify(p)
  memory.set(p.id,raw);latest=p.id
  if(storeRoute){edits.delete(p.id);edits.set(p.id,p.name);remember()}
  if(storeRoute&&location.hash.startsWith('#lab')&&location.hash!=='#lab/project/'+p.id)
   history.replaceState(null,'','#lab/project/'+p.id)
  try{
   sessionStorage.setItem(key+p.id,raw)
   sessionStorage.setItem(key+'last',p.id)
   failed.delete(p.id)
  }catch{failed.add(p.id)}
  return !failed.has(p.id)
 }
 function forget(k){
  memory.delete(k);failed.delete(k);edits.delete(k);remember()
  if(k===latest)latest=''
  try{sessionStorage.removeItem(key+k);if(sessionStorage.getItem(key+'last')===k)sessionStorage.removeItem(key+'last')}catch{}
 }
 const drafts=()=>[...edits].reverse().map(([id,name])=>({id,name}))
 const saved=id=>{edits.delete(id);remember()}
 addEventListener('beforeunload',e=>{if(failed.size){e.preventDefault();e.returnValue=''}})
 return {get,save:saveDraft,id,forget,drafts,saved}
})()

function instrumentTable(rows,chosen){
 if(!rows.length)return ''
 const label=rows.length>1?'逐条比较':'单条扫描'
 const guide=rows.length>1?'选中一条扫描，在主图上与理论谱对照。':''
 return `<div class="row"><h2>${label}</h2><span>${guide}</span></div>
 <div class="scroll"><table class="clean"><thead><tr><th>实验来源</th><th>测量日期</th><th>归一化谱</th><th>MAE</th><th>恒定谱 MAE</th></tr></thead><tbody>
 ${rows.map((r,i)=>{
  const lo=Math.min(...r.y),hi=Math.max(...r.y)
  const d=line(r.y,n=>n*.72,t=>26-22*(t-lo)/(hi-lo||1))
  return `<tr class="${chosen===r.id?'chosen':''}"><td><button class="plain" data-inspect="${i}" aria-pressed="${chosen===r.id}">${esc(r.label)}</button></td><td>${esc(r.date||'—')}</td><td><svg width="90" height="28" viewBox="0 0 90 28" aria-hidden="true"><path stroke="#007968" stroke-width="1.5" fill="none" d="${d}"/></svg></td><td class="${r.mae!==null&&r.mae>r.flat?'aboveFlat':''}">${r.mae===null?'—':fmt(r.mae,5)}</td><td>${fmt(r.flat,5)}</td></tr>`
 }).join('')}</tbody></table></div>`
}

function instrumentFrame(){
 return `<div id="key"></div><svg id="plot" tabindex="0" role="slider" aria-label="能量游标，方向键移动，加减键缩放"></svg>
 <div class="probeLine"><output id="labProbe"></output><div class="tools"><button aria-label="缩小" id="labMinus">−</button><button id="labReset" aria-label="恢复能区">全窗</button><button id="labPlus" aria-label="放大">+</button></div></div>`
}

// The display range and cursor do not enter scoring, exports or admission.
function instrumentPlot(series,scanLines,band,origin,mode,viewport){
 const svg=$('#plot')
 if(!svg||!svg.isConnected)return
 const width=svg.clientWidth,height=svg.clientHeight
 if(!width||!height)return
 const left=width<420?44:55,right=width-18,top=26,bottom=height-30
 const {lo,hi}=viewport
 const displays=series.concat(scanLines)
 const values=displays.flatMap(s=>s.y.slice(lo,hi+1))
 let high=Math.max(...values),low=Math.min(...values)
 if(mode==='diff'){high=Math.max(high,0);low=Math.min(low,0)}
 const pad=(high-low||.2)*.1
 high+=pad;low-=pad
 const X=i=>left+(right-left)*(i-lo)/(hi-lo)
 const Y=y=>bottom-((y-low)/(high-low))*(bottom-top)
 const point=(y,i)=>fmt(X(i),1)+','+fmt(Y(y),2)
 const section=y=>y.slice(lo,hi+1).map((v,i)=>point(v,lo+i))
 const clamp=i=>Math.max(lo,Math.min(hi,i))
 const energy=i=>origin+10+i*.25
 let html=''
 const intensity=mode==='derivative'?'dμ / dE (eV⁻¹)':mode==='diff'?'Δμ · 理论 − 实测':'归一化 μ(E)'
 html+=label(left,13,intensity,'start')+label(right,13,origin?'光子能量 (eV)':'相对标称边 (eV)','end')
 for(let i=0;i<=4;i++){
  const value=low+(high-low)*i/4
  const y=fmt(Y(value),2)
  html+=`<path stroke="#36415e" stroke-width="1" d="M${left} ${y} H${right}"/>`+
    label(left-8,+y+4,fmt(value,high-low<.1?3:2),'end')
 }
 const steps=width>=550?6:width>365?4:3
 for(let i=0;i<=steps;i++){
  const ix=Math.round(lo+(hi-lo)*i/steps)
  html+=label(X(ix),bottom+20,Number(energy(ix).toFixed(3)),i===steps?'end':i===0?'start':'middle')
 }
 if(low<0&&high>0)html+=`<path stroke="#8798bb" stroke-dasharray="3 5" d="M${left} ${Y(0)} H${right}"/>`
 if(band&&scanLines.length>=2){
  const boundary=fn=>Array.from({length:121},(_,i)=>fn(...scanLines.map(r=>r.y[i])))
  const pts=section(boundary(Math.max)).concat(section(boundary(Math.min)).reverse())
  html+=`<polygon fill="#55deca" fill-opacity=".19" points="${pts.join(' ')}"/>`
 }else if(!band&&scanLines.length){
  for(const s of scanLines)html+=`<polyline points="${section(s.y).join(' ')}" stroke="#77cfd4" stroke-width="1.4" opacity=".55" fill="none"/>`
 }
 series.forEach((s,i)=>{
  html+=`<polyline data-trace="${i}" stroke="${s.color}" stroke-width="2.35" fill="none" stroke-linejoin="round" stroke-linecap="round" stroke-dasharray="${s.dash||'none'}" points="${section(s.y).join(' ')}"/>`
 })
 html+=`<rect id="labBrush" y="${top}" height="${bottom-top}" width="0" fill="#acbcff" fill-opacity=".18"/>
 <g id="labGuide"><line y1="${top}" y2="${bottom}" stroke="#ccdafa" stroke-width="1" stroke-dasharray="3 3"/>${series.map(s=>`<circle fill="${s.color}" stroke="#19203d" stroke-width="1.6" r="4.3"/>`).join('')}</g>`
 svg.innerHTML=html
 $('#key').innerHTML=series.map(s=>`<span title="${esc(s.name)}"><i style="color:${s.color};border-style:${s.dash?'dashed':'solid'}"></i>${esc(s.label||s.name)}</span>`).join('')+
  (scanLines.length>1?`<span><i class="bandKey"></i>${scanLines.length} 条实测${band?'范围':'明细'}</span>`:'')
 const read=i=>{
  viewport.at=clamp(i)
  const j=viewport.at
  const guide=$('#labGuide')
  guide.setAttribute('transform','translate('+X(j)+',0)')
  ;[...guide.querySelectorAll('circle')].forEach((c,n)=>c.setAttribute('cy',Y(series[n].y[j])))
  const output=$('#labProbe')
  output.innerHTML=`<b>${fmt(energy(j),2)} eV</b>`+
   series.map(s=>`<span style="color:${s.color}">${s.short} ${fmt(s.y[j],4)}</span>`).join('')+
   (mode==='overlay'&&series[0].short==='实测'&&series.length===2?`<span>Δμ ${fmt(series[1].y[j]-series[0].y[j],4)}</span>`:'')
  svg.setAttribute('aria-valuenow',String(energy(j)))
  svg.setAttribute('aria-valuetext',output.innerText)
 }
 const zoom=(span,center=viewport.at)=>{
  const n=Math.min(120,Math.max(8,span))
  viewport.lo=Math.max(0,Math.min(Math.round(center-n/2),120-n))
  viewport.hi=viewport.lo+n
  draw();viewport.onzoom()
 }
 svg.setAttribute('aria-valuemin',String(energy(lo)))
 svg.setAttribute('aria-valuemax',String(energy(hi)))
 $('#labPlus').disabled=hi-lo<=8
 $('#labMinus').disabled=$('#labReset').disabled=hi-lo===120
 $('#labPlus').onclick=()=>zoom(Math.floor((hi-lo)/2))
 $('#labMinus').onclick=()=>zoom((hi-lo)*2)
 $('#labReset').onclick=svg.ondblclick=()=>zoom(120)
 const loc=e=>clamp(Math.round((e.clientX-svg.getBoundingClientRect().left-left)/(right-left)*(hi-lo)+lo))
 let drag=null
 svg.onpointerdown=e=>{
  drag=loc(e);read(drag);svg.setPointerCapture(e.pointerId)
 }
 svg.onpointermove=e=>{
  const at=loc(e)
  read(at)
  if(drag!==null){
   $('#labBrush').setAttribute('x',X(Math.min(at,drag)))
   $('#labBrush').setAttribute('width',Math.abs(X(at)-X(drag)))
  }
 }
 svg.onpointerup=e=>{
  const at=loc(e),from=drag
  drag=null
  $('#labBrush').setAttribute('width','0')
  if(from!==null&&Math.abs(at-from)>=8)zoom(Math.abs(at-from),(at+from)*.5)
 }
 svg.onpointercancel=()=>{drag=null;$('#labBrush').setAttribute('width','0')}
 svg.onkeydown=e=>{
  const n=e.shiftKey?4:1
  const commands={ArrowLeft:()=>read(viewport.at-n),ArrowRight:()=>read(viewport.at+n),Home:()=>read(lo),End:()=>read(hi),
    '+':()=>$('#labPlus').click(),'=':()=>$('#labPlus').click(),'-':()=>$('#labMinus').click(),Escape:()=>zoom(120)}
  if(Object.hasOwn(commands,e.key)){e.preventDefault();commands[e.key]()}
 }
 read(viewport.at)
}

function chooseInstrumentSample(model,preserve){
 pop('选择材料与 K 边',`<div class="sampleChooser"><div class="row"><b>可直接分析的公开实测</b></div>
 ${Object.entries(systems).map(([name,m])=>`<button class="cmd" data-samplehref="#lab/${model}/${name}"><strong>${name} · ${m.element} K</strong><span>${m.scans.length} 条实测 · ${m.edge} eV ${arrow}</span></button>`).join('')}
 <h3>从材料库建立项目</h3><div class="finder">${icon('Search')}<input type="search" maxlength="96" id="chooseQuery" aria-label="按名义化学式搜索" placeholder="输入化学式，例如 NiO"></div><div id="sampleHits"></div></div>`)
 const hits=$('#sampleHits'),query=$('#chooseQuery')
 function pick(){
  bind('samplehref',(_,el)=>{
   if(!hits.isConnected)return
   try{preserve()}catch(e){return msg(e.message)}
   const href=el.dataset.samplehref
   modal.close()
   if(href===location.hash)studio(...href.slice(1).split('/').slice(1))
   else location.hash=href
  })
 }
 pick()
 let seq=0
 const refresh=async()=>{
  const current=++seq
  hits.textContent='正在检索…'
  try{
   const data=await atlasQuery({q:query.value.trim(),edge:'K',limit:10})
   if(seq!==current||!hits.isConnected)return
   const rows=data.rows.flatMap(r=>r.groups.flatMap(c=>{
    if(!r.formula||!c.absorber||standard(r.formula,c.absorber,c.edge))return []
    const url='#lab/'+model+'/custom/catalog?'+new URLSearchParams({formula:r.formula,absorber:c.absorber})
    return [`<button class="cmd" data-samplehref="${esc(url)}"><strong>${esc(r.formula)} · ${c.absorber} K</strong><span>${c.experiment} 条实测索引 · 自行导入 ${arrow}</span></button>`]
   }))
   hits.innerHTML=rows.slice(0,14).join('')||'<p>没有其他匹配的 K 边。可新建自定义材料。</p>'
   pick()
  }catch{if(hits.isConnected)hits.textContent='索引未载入。仍可导入本机文件。'}
 }
 query.oninput=refresh
 refresh();query.focus()
}
