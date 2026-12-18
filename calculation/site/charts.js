'use strict'
function average(all){return all[0].map((_,i)=>mean(all.map(a=>a[i])))}
function line(ys,x,y){
 return ys.map((v,i)=>(i?'L':'M')+fmt(x(i),2)+' '+fmt(y(v),2)).join('')
}
function label(x,y,s,anchor='middle',cls=''){
 return '<text class="'+cls+'" x="'+x+'" y="'+y+'" text-anchor="'+anchor+'">'+esc(s)+'</text>'
}
function mini(svg,series){
 const w=svg.clientWidth,h=svg.clientHeight,min=Math.min(...series.flat()),max=Math.max(...series.flat())
 const x=i=>1+i*(w-2)/(series[0].length-1),y=n=>8+(max-n)/(max-min||1)*(h-16)
 svg.innerHTML='<defs><linearGradient id="tint" x2="0" y2="1"><stop stop-color="#75a5ff" stop-opacity=".22"/><stop offset="1" stop-color="#75a5ff" stop-opacity="0"/></linearGradient></defs>'+
 [0.25,.5,.75].map(k=>'<path stroke="currentColor" opacity=".16" stroke-dasharray="3 5" d="M0 '+h*k+'h'+w+'"/>').join('')+
 '<path fill="url(#tint)" d="'+line(series[0],x,y)+'V'+h+'H0Z"/>'+
 series.map((a,i)=>'<path stroke="'+(i?'#dc6a17':'currentColor')+'" stroke-width="2.6" stroke-dasharray="'+(i?'7 4':'none')+'" fill="none" d="'+line(a,x,y)+'"/>').join('')
}
function plot(series,origin=0){
 const svg=$('#plot'),w=svg.clientWidth,h=svg.clientHeight,L=54,R=w-26,T=12,B=h-40
 const vals=series.flatMap(s=>s[1]),min=Math.min(...vals),max=Math.max(...vals)
 const X=i=>L+(R-L)*i/120,Y=v=>T+14+(B-T-28)*(max-v)/(max-min||1)
 let html=''
 for(let i=0;i<=4;i++){
  const v=min+(max-min)*i/4
  html+='<path class="gridline" d="M'+L+' '+Y(v)+'H'+R+'"/>'+label(L-8,Y(v)+5,fmt(v,2),'end')
 }
 for(let i=0;i<=120;i+=w>550?20:40)html+=label(X(i),B+22,origin+10+i/4)
 if(min<0&&max>0)html+='<path d="M'+L+' '+Y(0)+'H'+R+'" stroke="#90a0b8"/>'
 const palette=['#3158ce','#c36313','#00826b']
 $('#key').innerHTML=series.map(([name],i)=>'<span style="color:'+palette[i]+';border-color:'+palette[i]+'">'+esc(name)+'</span>').join('')
 svg.innerHTML=html+series.map(([,a],i)=>'<path stroke="'+palette[i]+'" d="'+line(a,X,Y)+'" fill="none" stroke-width="2.8" stroke-dasharray="'+['none','8 4','3 4'][i]+'"/>').join('')+'<line id="guide" y1="'+T+'" y2="'+B+'" stroke="#697b90" visibility="hidden"/>'
 let ix=0
 const tip=$('#tip')
 function move(i){
  ix=Math.min(120,Math.max(0,i))
  $('#guide').setAttribute('x1',X(ix));$('#guide').setAttribute('x2',X(ix));$('#guide').setAttribute('visibility','visible')
  tip.innerHTML=fmt(origin+10+ix/4,2)+' eV<br>'+series.map(([t,a])=>esc(t)+'　'+fmt(a[ix],4)).join('<br>')
  tip.hidden=false;tip.style.top='12px';tip.style.left=Math.max(0,Math.min(w-tip.offsetWidth,X(ix)+(ix>60?-tip.offsetWidth-8:8)))+'px'
 }
 svg.onpointermove=svg.onpointerdown=e=>move(Math.round((e.clientX-svg.getBoundingClientRect().left-L)/(R-L)*120))
 svg.onpointerleave=svg.onblur=()=>{tip.hidden=true;$('#guide').setAttribute('visibility','hidden')}
 svg.onkeydown=e=>{if(['ArrowLeft','ArrowRight'].includes(e.key)){e.preventDefault();move(ix+(e.key==='ArrowRight'?1:-1))}}
}

function pareto(fronts,selected){
 const svg=$('#pareto'),w=svg.clientWidth,h=svg.clientHeight,small=w<530,L=small?53:69,R=w-(small?15:27),T=41,B=h-42
 const times=models.map(secs).sort(cmp),vals=models.map(err)
 const gaps=times.slice(1).map((v,i)=>v-times[i]),j=gaps.indexOf(Math.max(...gaps))
 const lo=times[0],hi=times.at(-1),l=times[j],r=times[j+1],mid=L+(R-L)*.61,g=small?9:15
 const low=Math.min(...vals),high=Math.max(...vals),span=high-low||.01
 const split=S.cut&&gaps[j]>(hi-lo)*.62
 const lerp=(t,a,b,x,y)=>x+(y-x)*(t-a)/(b-a||1)
 const X=t=>split?(t<=l?lerp(t,lo,l,L+17,mid-g-17):lerp(t,r,hi,mid+g+18,R-13)):lerp(t,lo,hi,L+18,R-13)
 const Y=n=>lerp(n,low-span*.17,high+span*.33,B,T)
 let html=label(0,21,scoreTypes[S.metric]+(S.metric.startsWith('area')?' (百分点)':'')+' ↓','start','axis')+label(R,21,'时间 (s) ↓','end','axis')
 for(let i=0;i<5;i++){
  const n=low+span*(i*.30-.09)
  html+=label(L-12,Y(n)+5,fmt(n,small?3:4),'end')+`<path class="gridline" d="M${L} ${Y(n)}H${R}"/>`
 }
 let last=-90
 for(const t of (split?[lo,...(small?[]:[(l+lo)/2]),l,r,hi]:Array.from({length:small?3:6},(_,i)=>lo+(hi-lo)*i/(small?2:5)))){
  if(X(t)-last<48)continue
  last=X(t);html+=label(X(t),B+28,fmt(t,2))+`<path class="gridline" d="M${last} ${T}V${B}"/>`
 }
 const groups=S.group==='arch'?Object.keys(architectures).map(id=>nonDominated(models.filter(v=>v.architecture===id))).filter(g=>g.length):[fronts]
 const cs=['#235af5','#c66a13']
 for(const [i,vs] of groups.entries()){
  let d='M'+X(secs(vs[0]))+' '+T
  for(const v of vs)d+='H'+X(secs(v))+'V'+Y(err(v))
  d+='H'+R
  if(groups.length===1)html+=`<defs><linearGradient id="sweep" x2="0" y2="1"><stop stop-color="#deeaff" stop-opacity=".12"/><stop offset="1" stop-color="#91b7ff" stop-opacity=".36"/></linearGradient></defs><path d="${d}V${T}Z" fill="url(#sweep)"/>`
  html+=`<path class="archline" d="${d}" fill="none" stroke="${cs[i]}" stroke-width="3" stroke-linejoin="round"/>`
 }
 if(split)html+=`<rect x="${mid-g}" y="${T}" width="${2*g}" height="${B-T+2}" fill="#fff"/><path stroke="#dae0e7" d="M${mid-g} ${T}V${B}M${mid+g} ${T}V${B}"/>`+label(mid,B,'//')
 const nodes=models.map(v=>({x:X(secs(v)),y:Y(err(v)),v,group:groups.findIndex(g=>g.includes(v))})).sort((a,b)=>a.group-b.group)
 const origin=nodes.find(p=>p.v===anchor())
 if(origin){
  const {x,y}=origin
  html+=`<g class="baseCross" pointer-events="none"><path d="M${L} ${y}H${R} M${x} ${T}V${B}" stroke="#ab6420" stroke-width="1.35" stroke-dasharray="4 5" opacity=".72"/>
  <path transform="translate(${x} ${y})" d="M0 -12 L12 0 L0 12 L-12 0Z" fill="#fff5df" stroke="#ae5c09" stroke-width="2"/></g>`
 }
 let used=[]
 for(const p of nodes.slice().sort((a,b)=>(a.v===selected)-(b.v===selected))){
  const active=selected===p.v,c=cs[p.group]||'#94a3bc'
  html+=`<g class="point" role="button" tabindex="0" transform="translate(${p.x} ${p.y})" data-point="${p.v.id}" aria-label="${p.v===anchor()?'基线，':''}${display(p.v)}，${fmt(secs(p.v))} 秒，误差 ${fmt(err(p.v),6)}"><circle fill="transparent" r="18"/>
  ${active?'<circle r="15" fill="#2b63f921" stroke="#2865f9"/>':''}<circle class="marker" r="${active?8:6}" fill="${p.group<0?'white':c}" stroke="${p.group<0?c:'white'}" stroke-width="2.5"/></g>`
 }
 for(const p of nodes.filter(p=>p.group>=0).sort((a,b)=>(b.v===selected)-(a.v===selected))){
  const txt=small?(targetName(p.v)==='自洽势'?'自洽':p.v.components.hole==='none'?'无空穴':'终态')+' '+(p.v.components.response==='schur'?'Schur':'LU'):display(p.v)
  let right=p.x>w*.62,x=p.x+(right?6:-5),y=p.y-22
  const width=small?81:166,start=x-(right?width:0)
  if(used.some(u=>Math.abs(u.start-start)<width&&Math.abs(u.y-y)<18))continue
  used.push({start,y});html+=label(x,y,txt,right?'end':'start','pointname')
 }
 svg.innerHTML=html
 const tip=$('#hint')
 for(const el of $$('.point')){
  const p=nodes.find(t=>t.v.id===el.dataset.point)
  const near=nodes.filter(t=>Math.abs(t.x-p.x)<19&&Math.abs(t.y-p.y)<19).map(t=>t.v)
  el.onfocus=el.onmouseenter=()=>{
   tip.innerHTML=near.map(v=>`<b>${v===anchor()?'基线 · ':''}${display(v)}</b><br>${fmt(secs(v))} s　${fmt(err(v),6)}`).join('<br>')
   tip.hidden=false;tip.style.left=Math.max(0,Math.min(w-tip.offsetWidth,p.x+14))+'px';tip.style.top=Math.max(0,Math.min(h-tip.offsetHeight,p.y+12))+'px'
  }
  el.onmouseleave=el.onblur=()=>tip.hidden=true
  el.onclick=()=>{
   if(near.length===1)return selectPoint(p.v.id)
   pop('选择方案',near.map(v=>`<button class="choice" data-near="${v.id}">${display(v)} <b>${fmt(secs(v))} s</b></button>`).join(''))
   bind('near',id=>{modal.close();selectPoint(id)})
  }
  el.onkeydown=e=>{if([' ','Enter'].includes(e.key)){e.preventDefault();selectPoint(p.v.id)}}
 }
}
