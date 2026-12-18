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
 svg.innerHTML='<defs><linearGradient id="tint" x2="0" y2="1"><stop stop-color="#65e8c1" stop-opacity=".22"/><stop offset="1" stop-color="#65e8c1" stop-opacity="0"/></linearGradient></defs>'+
 [0.25,.5,.75].map(k=>'<path stroke="currentColor" opacity=".16" stroke-dasharray="3 5" d="M0 '+h*k+'h'+w+'"/>').join('')+
 '<path fill="url(#tint)" d="'+line(series[0],x,y)+'V'+h+'H0Z"/>'+
 series.map((a,i)=>'<path stroke="'+(i?'#ffc684':'currentColor')+'" stroke-width="2.6" stroke-dasharray="'+(i?'7 4':'none')+'" fill="none" d="'+line(a,x,y)+'"/>').join('')
}
function pareto(fronts,current){
 const svg=$('#pareto'),W=svg.clientWidth,H=svg.clientHeight,sm=W<510,L=sm?58:74,R=W-(sm?16:24),T=35,B=H-40
 const times=models.map(m=>stat(m).seconds).sort(cmp),err=models.map(v=>stat(v).error)
 const low=Math.min(...err),high=Math.max(...err),range=high-low||.01
 const gap=times.slice(1).map((x,i)=>x-times[i]),j=gap.indexOf(Math.max(...gap))
 const split=S.cut&&gap[j]>(times.at(-1)-times[0])*.62
 const u=times[j],v=times[j+1],left=times[0],right=times.at(-1),mid=L+(R-L)*.61,g=sm?10:16
 const lerp=(t,a,b,c,d)=>c+(d-c)*(t-a)/(b-a||1)
 const x=t=>split?(t<=u?lerp(t,left,u,L+(mid-L)*.12,mid-g-18):lerp(t,v,right,mid+g+(R-mid)*.19,R-(R-mid)*.18)):lerp(t,left,right,L+20,R-16)
 const y=t=>lerp(t,low-.18*range,high+.32*range,B,T)
 let html=label(0,18,'误差 MAE ↓','start','axis')+label(R,18,'耗时 / s','end','axis')
 const grid=(x1,y1,x2,y2)=>'<path class="gridline" d="M'+x1+' '+y1+'L'+x2+' '+y2+'"/>'
 for(let i=0;i<=4;i++){
   const val=low+range*(i/4*1.28-.13)
   html+=grid(L,y(val),R,y(val))+label(L-9,y(val)+5,fmt(val,4),'end')
 }
 const ticks=split?[left,...(sm?[]:[(left+u)/2]),u,v,right]:Array.from({length:sm?3:5},(_,i)=>left+(right-left)*i/(sm?2:4))
 let last=-99
 for(const t of ticks)if(x(t)-last>(sm?41:47)){html+=grid(x(t),T,x(t),B)+label(x(t),B+26,fmt(t,2));last=x(t)}
 const inArch=S.group==='arch'
 const better=(m,b)=>sortKey(stat(m).error)<=sortKey(stat(b).error)&&stat(m).seconds<=stat(b).seconds&&
   (sortKey(stat(m).error)<sortKey(stat(b).error)||stat(m).seconds<stat(b).seconds)
 const archFront=models.filter(b=>!models.some(m=>m.architecture===b.architecture&&better(m,b))).sort(fast)
 let d='M'+x(stat(fronts[0]).seconds)+' '+T
 for(const p of fronts)d+='H'+x(stat(p).seconds)+'V'+y(stat(p).error)
 d+='H'+R
 html+='<defs><linearGradient id="shade" x2="0" y2="1"><stop stop-color="#f7f9ff"/><stop offset="1" stop-color="#d7e1ff"/></linearGradient></defs><path fill="url(#shade)" opacity=".78" d="'+d+'V'+T+'Z"/><path fill="none" stroke="#315ce2" stroke-width="3.2" d="'+d+'"/><path stroke="#b2bed1" d="M'+L+' '+B+'H'+R+'"/>'
 if(inArch){
   html=html.split('<defs>')[0]
   for(const key of Object.keys(architectures)){
    const best=archFront.filter(t=>t.architecture===key)
    if(!best.length)continue
    const color=key==='A01'?'#315ce2':'#b5570e'
    let step='M'+x(stat(best[0]).seconds)+' '+T
    for(const t of best)step+='H'+x(stat(t).seconds)+'V'+y(stat(t).error)
    html+='<path class="archline" d="'+step+'H'+R+'" fill="none" stroke="'+color+'" stroke-width="3"/>'
   }
 }
 if(split)html+='<rect x="'+(mid-g)+'" y="'+T+'" width="'+2*g+'" height="'+(B-T+2)+'" fill="white"/><path stroke="#a6b3c7" fill="none" d="M'+(mid-g)+' '+T+'V'+(B-4)+' M'+(mid+g)+' '+T+'V'+(B-4)+'"/>'+label(mid,B+5,'//','middle','axis')
 const points=models.map(model=>({model,...stat(model),front:inArch?archFront.includes(model):stat(model).front,x:x(stat(model).seconds),y:y(stat(model).error)}))
 const ordered=[...points].sort((a,b)=>(a.model===current)-(b.model===current)||Number(a.front)-Number(b.front))
 for(const p of ordered){
  const m=p.model,on=m===current,color=p.front?(inArch&&m.architecture==='A02'?'#b5570e':'#3059df'):'#8290aa'
  html+='<g class="point" tabindex="0" role="button" aria-label="'+m.id+'，'+fmt(p.seconds)+' 秒，误差 '+fmt(p.error,6)+'" data-point="'+m.id+'" transform="translate('+p.x+' '+p.y+')"><circle r="16" fill="transparent"/>'+
    (on?'<circle r="13" fill="#b9f2df" stroke="#008264" stroke-width="1.5"/>':'')+
    '<circle class="marker" r="'+(p.front||on?7:5.5)+'" stroke="'+(p.front||on?'white':color)+'" stroke-width="2.6" fill="'+(on?'#007c66':p.front?color:'white')+'"/></g>'
 }
 for(const p of points.filter(p=>p.front)){
  const end=p.x>(split?mid:W*.66),m=p.model
  html+=label(p.x+(end?3:-2),p.y-20,m.id+(sm?'':inArch?' · '+m.architecture:' · '+fmt(p.seconds,2)+' s'),end?'end':'start','pointname')
 }
 svg.innerHTML=html
 const tip=$('#hint')
 tip.hidden=true
 for(const el of $$('#pareto [data-point]')){
  const item=points.find(p=>p.model.id===el.dataset.point)
  const group=points.filter(p=>Math.abs(p.x-item.x)<22&&Math.abs(p.y-item.y)<20).sort((a,b)=>a.seconds-b.seconds)
  el.onfocus=el.onmouseenter=()=>{
   tip.innerHTML=group.map(p=>'<b>'+p.model.id+' · '+esc(mName(p.model))+'</b><br>'+fmt(p.seconds)+' s　'+fmt(p.error,6)).join('<br>')
   tip.hidden=false;tip.style.left=Math.max(0,Math.min(W-tip.offsetWidth,item.x+14))+'px'
   tip.style.top=Math.max(0,Math.min(H-tip.offsetHeight,item.y+16))+'px'
  }
  el.onblur=el.onmouseleave=()=>tip.hidden=true
  el.onclick=()=>{
   tip.hidden=true
   if(group.length===1)return selectPoint(item.model.id)
   pop('选择相邻方案',group.map(p=>'<button class="choice" data-near="'+p.model.id+'"><b>'+p.model.id+' · '+esc(mName(p.model))+'</b><span>'+fmt(p.seconds)+' s　'+fmt(p.error,6)+'</span></button>').join(''))
   bind('near',id=>{modal.close();selectPoint(id)})
  }
  el.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();selectPoint(item.model.id)}}
 }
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
