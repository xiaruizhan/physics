'use strict'

// Editable proposal, never an executable driver. Keep the frozen outer
// contract intact. Internal links are typed by quantity, unit and shape.
function designContract(id,pane){
 const registry=DB.contributions,items=registry.items
 const architectures=items.filter(t=>t.kind==='architecture'),tasks=items.filter(t=>t.kind==='task')
 const banks=[...architectures,...tasks]
 const current=banks.find(t=>t.id===id)||(!id&&banks[0])
 if(!current){
  pane.innerHTML=`<div class="panel"><h2>请选择已登记的架构或任务</h2><a href="#reviews/registry/architecture">浏览可派生的架构 ${arrow}</a></div>`
  return
 }
 const clone=structuredClone,ref=t=>({id:t.id,sha256:t.sha256})
 const contract=current.contract,ports=p=>p.quantity+' · '+p.unit+' · '+p.shape
 const same=(a,b)=>a&&b&&a.quantity===b.quantity&&a.unit===b.unit&&a.shape===b.shape
 const subset=(a,b)=>a.every(p=>b.some(s=>same(p,s)))
 const compatible=t=>[t.tags.algorithm==='*'||t.tags.algorithm===current.tags.algorithm,
  t.tags.systems.every(s=>current.tags.systems.includes(s)),t.tags.observable===current.tags.observable,
  subset(contract.inputs,t.contract.inputs),subset(t.contract.outputs,contract.outputs),
  Object.keys(t.contract.conditions).length===Object.keys(contract.conditions).length,
  Object.entries(t.contract.conditions).every(([k,v])=>contract.conditions[k]===v)].every(Boolean)
 const methods=items.filter(t=>t.kind==='method'&&compatible(t))
 const bank=architectures.filter(t=>compatible(t)&&subset(t.contract.inputs,contract.inputs)&&subset(contract.outputs,t.contract.outputs))
 const initial=current.kind==='architecture'?current:null
 const templateLabel=t=>t.title+' · v'+t.version
 const key='ofp.graph.draft/'+current.sha256
 const defaultGraph=()=>[{id:'response',title:'由输入求解目标物理量',inputs:clone(contract.inputs),outputs:clone(contract.outputs),iteration:null}]
 const init=t=>({base:t?.id||'',method:t?.details.method?.id||'',graph:t?clone(t.details.graph):defaultGraph(),selected:0,
  id:'',title:'',summary:'',author:'',agent:'human',version:(t?.version||0)+1,license:''})
 let saved=null
 try{
  const raw=JSON.parse(sessionStorage.getItem(key))
  if(raw&&Array.isArray(raw.graph)&&raw.graph[raw.selected]&&(!raw.base||bank.some(t=>t.id===raw.base)))saved=raw
 }catch{}
 let state=saved||init(initial),undo=[],redo=[]
 const node=()=>state.graph[state.selected]
 const graph=()=>state.graph
 const el=k=>pane.querySelector('#'+k)
 const base=()=>bank.find(t=>t.id===state.base)
 const slug=v=>typeof v==='string'&&/^[a-z0-9][a-z0-9-]{0,62}$/.test(v)
 const check=contributionArchive.text
 const valid=(ok,why)=>{if(!ok)throw Error(why)}
 const final=p=>contract.outputs.some(s=>same(p,s))
 const producer=p=>graph().findIndex(t=>t.outputs.some(s=>same(p,s)))
 const persist=()=>{
  try{sessionStorage.setItem(key,JSON.stringify(state))}catch{el('draftNotice').textContent='浏览器空间不足，刷新前请导出。'}
 }
 const remember=()=>{
  undo.push(clone(state))
  if(undo.length>48)undo.shift()
  redo=[]
 }
 const modify=fn=>{remember();fn();render()}
 const feasible=()=>{
  const known=new Map(contract.inputs.map(p=>[p.quantity,p])),ids=new Set(),outputs=new Map()
  valid(graph().length&&graph().length<=128,'架构需包含 1 至 128 个节点。')
  for(const [i,t] of graph().entries()){
   valid(slug(t.id)&&!ids.has(t.id),'节点标识需唯一，使用小写英文、数字和连字符。')
   valid(check(t.title),'请为每个节点填写可公开的名称。')
   ids.add(t.id)
   valid(t.outputs.length&&t.outputs.length<=64&&t.inputs.length<=64,t.title+' 需要至少一个输出，每类最多 64 个端口。')
   valid(new Set(t.inputs.map(p=>p.quantity)).size===t.inputs.length,t.title+' 有重复的输入。')
   for(const p of t.outputs){
    valid([p.quantity,p.unit,p.shape].every(v=>check(v,100)),t.title+' 输出需要完整的物理量、单位和形状。')
    valid(!known.has(p.quantity),'重复定义了 '+p.quantity+'，请为不同阶段的输出分别命名。')
    outputs.set(p.quantity,i);known.set(p.quantity,p)
   }
   if(t.iteration){
    const {state:x,stop,limit}=t.iteration
    valid(check(x)&&check(stop)&&Number.isInteger(limit)&&limit>0&&limit<=1000000,'请写明反馈变量、停止条件和 1 至 1,000,000 之间的迭代上限。')
   }
  }
  const used=new Set(),seen=new Set(),visiting=new Set(),order=[]
  function visit(i){
   if(seen.has(i))return
   const t=graph()[i]
   valid(!visiting.has(i),'存在跨节点循环。请用节点内的有限反馈。')
   visiting.add(i)
   for(const p of t.inputs){
    valid(same(p,known.get(p.quantity)),t.title+' 缺少 '+p.quantity+' 的对应输入或单位、形状不符。')
    used.add(p.quantity)
    if(outputs.has(p.quantity))visit(outputs.get(p.quantity))
   }
   visiting.delete(i);seen.add(i);order.push(i)
  }
  for(const p of contract.outputs){
   valid(outputs.has(p.quantity)&&same(known.get(p.quantity),p),'未生成规定输出 '+ports(p))
   visit(outputs.get(p.quantity))
  }
  valid(seen.size===graph().length,'孤立节点未连接到目标输出，请连线或删除。')
  valid(contract.inputs.every(p=>used.has(p.quantity)),'仍有顶层输入未被使用。')
  if(state.method)valid(methods.some(m=>m.id===state.method),'所选方法与当前任务条件不兼容。')
  return order
 }
 function archive(){
  feasible()
  const {id,author,agent,version,title,summary,license}=state
  valid(slug(id)&&!items.some(t=>t.id===id),'请输入未使用的标识，限小写英文、数字与连字符。')
  valid(/^[a-zA-Z0-9][a-zA-Z0-9_-]{0,62}$/.test(author),'请填写实际作者的 GitHub 用户名。')
  valid(Number.isSafeInteger(version)&&version>(base()?.version||0),'版本号应为高于父版本的正整数。')
  valid(check(agent,100)&&check(title)&&check(summary,2000)&&check(license),'请补全公开说明和许可，避免路径、尖括号与不可打印字符。')
  valid(!base()||JSON.stringify(base().details.graph)!==JSON.stringify(graph())||state.method!==(base().details.method?.id||''),'尚未改变模板。请先编辑节点、连接或方法。')
  const method=methods.find(t=>t.id===state.method)
  return {schema:registry.schema,kind:'architecture',id,version,title,author,agent,summary,license,
   roles:{[author]:['theory']},tags:clone(current.tags),contract:clone(contract),source:[],
   parents:base()?[ref(base())]:[],details:{graph:clone(graph()),method:method?ref(method):null,
    ...(current.kind==='task'?{task:ref(current)}:current.details.task?{task:clone(current.details.task)}:{})}}
 }
 function field(k,title,value,hint='',max=100,type='text'){
  return `<label>${esc(title)}<input id="${k}" type="${type}" maxlength="${max}" aria-label="${esc(title)}" placeholder="${esc(hint)}" value="${esc(value??'')}" autocomplete="off"></label>`
 }
 function bindField(id,get,set,isNumber=false){
  const input=el(id)
  let dirty=false
  input.oninput=()=>{
   if(!dirty){remember();dirty=true}
   const value=isNumber?Number(input.value):input.value.trim()
   if(get()!==value)set(value)
   status();draw();persist()
  }
  input.onblur=()=>{dirty=false}
 }
 function candidates(){
  return [...contract.inputs,...graph().flatMap((t,i)=>i===state.selected?[]:t.outputs)]
 }
 const usedBy=p=>graph().filter(t=>t.inputs.some(s=>same(p,s)))
 const rename=(p,k,value)=>{
  const consumers=graph().flatMap(t=>t.inputs.filter(s=>same(s,p)))
  p[k]=value
  consumers.forEach(s=>s[k]=value)
 }
 const unique=(from,taken)=>{
  let word=from,n=1
  while(taken.has(word))word=from+'-'+(++n)
  return word
 }
 function insert(after,portIndex=0,parallel=false){
  if(graph().length>=128)return
  const inputs=graph().flatMap(t=>t.outputs)
  const i=state.selected,t=node(),out=t.outputs[after?portIndex:0]
  if(!out)return
  const key=unique('stage',new Set(graph().map(n=>n.id)))
  const quantity=unique('中间量',new Set([...contract.inputs,...inputs].map(p=>p.quantity)))
  const middle={...out,quantity}
  const step={id:key,title:'新计算步骤',inputs:[],outputs:[],iteration:null}
  if(parallel){
   // A second path supplies a distinct quantity to the selected node.
   const source=t.inputs[portIndex]
   step.inputs=source?[clone(source)]:[]
   if(source){middle.unit=source.unit;middle.shape=source.shape}
   step.title='并行计算';step.outputs=[middle]
   t.inputs.push(clone(middle))
  }else if(after){
   // Keep each previous consumer attached to the same named quantity.
   step.inputs=[clone(middle)];step.outputs=[out];t.outputs[portIndex]=middle
  }else{
   const source=t.inputs[portIndex]||contract.inputs[0]
   if(source){step.inputs=[clone(source)];middle.unit=source.unit;middle.shape=source.shape}
   step.outputs=[middle]
   t.inputs[portIndex]=clone(middle)
  }
  state.selected=i+Number(after);graph().splice(state.selected,0,step)
 }
 function remove(){
  if(graph().length===1)return
  const n=node(),i=state.selected
  if(n.outputs.length===1&&n.inputs.length===1){
   const from=producer(n.inputs[0]),target=n.outputs[0],source=n.inputs[0]
   if(from>=0&&from!==i&&usedBy(source).length===1&&!final(source)){
    const upstream=graph()[from]
    upstream.outputs[upstream.outputs.findIndex(s=>same(s,source))]=target
   }else if(!final(target)){
    for(const t of usedBy(target))t.inputs=t.inputs.some(p=>same(p,source))?t.inputs.filter(p=>!same(p,target)):t.inputs.map(p=>same(p,target)?clone(source):p)
   }
  }
  graph().splice(i,1);state.selected=Math.max(0,i-1)
 }
 function draw(){
  const board=el('proposalMap')
  if(!board)return
  const origin=board.getBoundingClientRect()
  const buttons=[...board.querySelectorAll('[data-stageindex]')]
  const sources=new Map()
  graph().forEach((t,i)=>{
   const button=buttons[i]
   button.querySelector('b').textContent=t.title||'未命名节点'
   if(t.iteration)button.querySelector('em').textContent='反馈最多 '+Number(t.iteration.limit)+' 次'
   button.querySelector('span').textContent=t.outputs.map(p=>p.quantity).join('、')||'未定义输出'
   for(const p of t.outputs)sources.set(p.quantity,i)
  })
  const edges=new Map()
  const add=(a,b,p)=>{
   if(a===undefined)return
   const key=a+':'+b
   if(!edges.has(key))edges.set(key,{a,b,names:[]})
   edges.get(key).names.push(ports(p))
  }
  for(const [i,t] of graph().entries()){
   for(const p of t.inputs)add(sources.get(p.quantity)??(contract.inputs.some(s=>same(p,s))?-1:undefined),i,p)
  }
  for(const p of contract.outputs)add(sources.get(p.quantity),buttons.length,p)
  const all=[...edges.values()]
  const siblings=new Map()
  for(const e of all){
   if(!siblings.has(e.b))siblings.set(e.b,[])
   siblings.get(e.b).push(e)
  }
  const position=i=>{
   const box=(i<0?el('archInput'):i>=buttons.length?el('archOutput'):buttons[i]).getBoundingClientRect()
   return {x:box.left-origin.left,y:box.top+box.height/2-origin.top}
  }
  el('proposalEdges').innerHTML=all.map(edge=>{
   const {a,b,names}=edge,p=position(a),q=position(b),group=siblings.get(b)
   const delta=Math.sign(b-a)||1
   p.y+=delta*8
   q.y+=-delta*8+(group.indexOf(edge)-(group.length-1)/2)*Math.min(9,28/group.length)
   const x=Math.max(7,p.x-13-9*Math.min(4,Math.abs(a-b)))
   const color=state.selected===a||state.selected===b?'#79e5cb':'#7283ad'
   return `<g><title>${esc(names.join('，'))}</title><path stroke="${color}" d="M${p.x} ${p.y} H${x+5} Q${x} ${p.y} ${x} ${p.y+delta*5} V${q.y-delta*5} Q${x} ${q.y} ${x+5} ${q.y} H${q.x-4}" stroke-width="1.65" fill="none"/>
    <circle r="2.6" cx="${p.x}" cy="${p.y}" fill="${color}"/><path fill="${color}" d="M${q.x} ${q.y} l-7 -4 v8Z"/></g>`
  }).join('')
 }
 function status(){
  let error=''
  try{feasible()}catch(ex){error=ex.message}
  el('proposalAlert').textContent=error
  el('archNotice').textContent=error?'待修正':'连接已核对'
  el('archNotice').className=error?'tag amber':'tag green'
  el('proposalZip').disabled=!!error
  el('undoGraph').disabled=!undo.length;el('redoGraph').disabled=!redo.length
  el('archProblem').textContent=''
  const compare=base()
  const prior=compare?.details.graph||[]
  const byKey=new Map(prior.map(t=>[t.id,t]))
  const fresh=graph().filter(n=>!byKey.has(n.id)).length
  const changed=graph().filter(n=>byKey.has(n.id)&&JSON.stringify(n)!==JSON.stringify(byKey.get(n.id))).length
  const removed=prior.filter(n=>!graph().some(t=>t.id===n.id)).length
  const update=compare?'新增 '+fresh+' · 修改 '+changed+' · 删除 '+removed+(state.method!==(compare.details.method?.id||'')?' · 更换方法':''):
   graph().length+' 个节点 · '+graph().filter(n=>n.iteration).length+' 个反馈环节'
  el('graphChanges').textContent=update
  for(const button of pane.querySelectorAll('[data-goal]'))button.disabled=producer(contract.outputs[+button.dataset.goal])!==-1
 }
 function select(index){
  state.selected=index;render()
  if(innerWidth<820)el('stepEditor').scrollIntoView({block:'start'})
 }
 function render(){
  if(!pane.isConnected)return
  const expanded=el('proposalConstraints')?.open
  const t=node(),available=candidates(),parent=base()
  const point=(ports,id,label)=>ports.length>1?`<label>${label}${options(id,label,ports.map((p,i)=>[String(i),p.quantity]),'0')}</label>`:''
  pane.innerHTML=`<div class="archProposal">
   <section class="panel archOrigin">
    <div class="row"><h2>设计计算架构</h2><a href="${entryLink(current)}">查看${initial?'原架构':'任务条件'} ${arrow}</a></div>
    <div class="archPair"><label>输入与验收条件${options('contractSource','起点',banks.map(a=>[a.id,(a.kind==='task'?'任务 · ':'架构 · ')+templateLabel(a)]),current.id)}</label>
     <label>复用模板${options('graphTemplate','复用模板',[['','从输入和目标量开始'],...bank.map(t=>[t.id,templateLabel(t)])],state.base)}</label>
     <label>关联方法${options('graphMethod','关联方法',[['','独立设计 · 暂不关联'],...methods.map(m=>[m.id,m.title])],state.method)}</label>
    </div>
    <details id="proposalConstraints" ${expanded?'open':''}><summary>${esc(current.tags.systems.join('、'))}　·　${esc(current.tags.observable)}　·　固定物理条件</summary>
    <p>${esc(Object.values(contract.conditions).join('　·　'))}</p><p>${esc(contract.inputs.map(ports).join('、'))} → ${esc(contract.outputs.map(ports).join('、'))}</p></details>
   </section>
   <div class="archEditor">
    <section class="panel diagramColumn">
     <div class="row"><h2>计算图</h2><div class="tools"><button id="undoGraph" class="plain">撤销</button><button id="redoGraph" class="plain">重做</button></div></div>
     <div class="diagramScroll"><div id="proposalMap"><svg id="proposalEdges" aria-hidden="true"></svg>
      <div class="archEnd" id="archInput">输入 · ${esc(contract.inputs.map(p=>p.quantity).join('、'))}</div>
      ${graph().map((n,i)=>`<button class="archNode" data-stageindex="${i}" aria-pressed="${i===state.selected}"><b></b><span></span>${n.iteration?`<em>反馈 ≤ ${Number(n.iteration.limit)} 次</em>`:''}</button>`).join('')}
      <div class="archEnd" id="archOutput">目标 · ${esc(contract.outputs.map(p=>p.quantity).join('、'))}</div>
     </div></div>
     ${t.inputs.length>1||t.outputs.length>1?`<div class="wireChoice">${point(t.inputs,'insertInput','前插 / 并行 · 输入')}${point(t.outputs,'insertOutput','后插 · 输出')}</div>`:''}
     <div class="row archOps"><button class="soft" id="archBefore">${icon('Plus',15)} 前插</button><button class="soft" id="archAfter">${icon('Plus',15)} 后插</button><button class="soft" id="archParallel">${icon('GitBranch',15)} 并行</button><button class="plain" id="archDelete" ${graph().length===1?'disabled':''}>移除节点</button></div>
    </section>
    <section class="panel" id="stepEditor">
     <div class="row"><h2>节点与连接</h2><span id="archNotice"></span></div>
     <div class="archPair">${field('stepTitle','节点名称',t.title,'',250)}${field('stepId','节点标识',t.id,'',63)}</div>
     <div class="row"><h3>输入 · 按量和单位连接</h3><button id="archAddInput" class="plain">${icon('Plus',15)} 连接</button></div>
     ${t.inputs.map((p,i)=>{
      const index=available.findIndex(q=>same(p,q))
      return `<div class="portSource">${options('inputPort'+i,'上游物理量 '+(i+1),[...(index<0?[['-1','连接缺失 · '+ports(p)]]:[]),...available.map((s,j)=>[String(j),(graph()[producer(s)]?.title||'外部输入')+' → '+ports(s)])],String(index))}
       <button class="plain" data-cut="${i}" aria-label="移除输入 ${i+1}">${icon('X',16)}</button>
       <span>${esc(ports(p))}</span></div>`
     }).join('')||'<p>无输入。可选择上游物理量。</p>'}
     <div class="row"><h3>输出 · 下游自动同步</h3><button id="archAddOutput" class="plain">${icon('Plus',15)} 输出</button></div>
     ${t.outputs.map((p,i)=>`<div class="portFields">${field('outName'+i,'物理量',p.quantity)}${field('outUnit'+i,'单位',p.unit)}${field('outShape'+i,'形状',p.shape)}
      <button class="plain" data-cutout="${i}" aria-label="移除输出 ${i+1}" ${t.outputs.length===1?'disabled':''}>${icon('X',16)}</button></div>`).join('')}
     <div class="tools requiredPorts">${contract.outputs.map((p,i)=>`<button class="soft" data-goal="${i}" ${producer(p)!==-1?'disabled':''}>设为目标 · ${esc(p.quantity)}</button>`).join('')}</div>
     <label class="archLoop"><input type="checkbox" id="boundedLoop" ${t.iteration?'checked':''}> 节点内反馈迭代</label>
     ${t.iteration?`<div class="archPair">${field('loopState','反馈变量',t.iteration.state,'电子密度',250)}${field('loopStop','停止条件',t.iteration.stop,'残差 ≤ 误差阈值',250)}${field('loopLimit','迭代上限',t.iteration.limit,'',7,'number')}</div>`:''}
     <p role="alert" id="proposalAlert"></p>
    </section></div>
    <section class="panel archArchive"><div class="row"><h2>架构提案</h2>${parent?`<a href="${entryLink(parent)}">继承 ${esc(templateLabel(parent))} ${arrow}</a>`:tag('独立架构')}</div>
     <div class="row contractChanges"><span id="graphChanges"></span><button class="plain" id="resetDiagram">${icon('RotateCcw',15)} 恢复起点</button></div>
     <div class="archPair">${field('archTitle','标题',state.title,'说明主要改动',250)}${field('archId','全新投稿标识',state.id,'my-response-v2',63)}${field('archVersion','版本号',state.version,'',12,'number')}</div>
     ${field('archSummary','科学依据与验收设想',state.summary,'改动的物理近似、预期影响、可证伪的反例',2000)}
     <div class="archPair">${field('archAuthor','作者 · GitHub 用户名',state.author,'实际贡献者',63)}${field('archAgent','执行者',state.agent,'本人或智能体',100)}${field('archLicense','许可与使用范围',state.license,'核对可公开的内容和授权',250)}</div>
     <p>此包仅登记架构。实现需另外提交源码并完成复核，提案不计成绩。</p>
     <p id="archProblem" role="alert"></p><div class="row"><span id="draftNotice">草稿保留在当前标签页</span><div class="tools"><button id="previewContract" class="soft">预览接口</button><button id="proposalZip" class="primary">${icon('Download')} 导出架构 ZIP</button></div></div>
    </section></div>`
  el('contractSource').onchange=e=>location.hash='#reviews/design/'+e.target.value
  el('graphTemplate').onchange=e=>modify(()=>{
   const next=init(bank.find(t=>t.id===e.target.value))
   state={...next,id:state.id,title:state.title,summary:state.summary,author:state.author,agent:state.agent,license:state.license}
  })
  el('graphMethod').onchange=e=>modify(()=>state.method=e.target.value)
  el('resetDiagram').onclick=()=>modify(()=>{
   const source=init(initial)
   state={...state,base:source.base,graph:source.graph,method:source.method,selected:0,version:source.version}
  })
  el('undoGraph').onclick=()=>{if(undo.length){redo.push(clone(state));state=undo.pop();render()}}
  el('redoGraph').onclick=()=>{if(redo.length){undo.push(clone(state));state=redo.pop();render()}}
  bind('stageindex',i=>select(+i))
  const portIndex=key=>Number(el(key)?.value||0)
  el('archBefore').onclick=()=>modify(()=>insert(false,portIndex('insertInput')))
  el('archAfter').onclick=()=>modify(()=>insert(true,portIndex('insertOutput')))
  el('archParallel').onclick=()=>modify(()=>insert(false,portIndex('insertInput'),true))
  for(const id of ['archBefore','archAfter','archParallel'])el(id).disabled=graph().length>=128
  if(!t.inputs.length)el('archParallel').disabled=true
  el('archDelete').onclick=()=>modify(remove)
  el('archAddInput').disabled=t.inputs.length>=64||!available.some(p=>!t.inputs.some(s=>same(p,s)))
  el('archAddInput').onclick=()=>modify(()=>t.inputs.push(clone(available.find(p=>!t.inputs.some(s=>same(p,s))))))
  bind('cut',k=>modify(()=>t.inputs.splice(+k,1)))
  t.inputs.forEach((p,i)=>{
   const port=el('inputPort'+i)
   port.title=port.selectedOptions[0]?.textContent||''
   port.onchange=e=>modify(()=>t.inputs[i]=clone(available[+e.target.value]))
  })
  el('archAddOutput').disabled=t.outputs.length>=64
  el('archAddOutput').onclick=()=>modify(()=>t.outputs.push({quantity:'',unit:'',shape:''}))
  bind('cutout',k=>modify(()=>t.outputs.splice(+k,1)))
  bind('goal',k=>modify(()=>t.outputs.push(clone(contract.outputs[+k]))))
  t.outputs.forEach((p,i)=>{
   for(const [prefix,key] of [['outName','quantity'],['outUnit','unit'],['outShape','shape']])
    bindField(prefix+i,()=>p[key],v=>rename(p,key,v))
  })
  el('boundedLoop').onchange=e=>modify(()=>t.iteration=e.target.checked?{state:'',stop:'',limit:50}:null)
  if(t.iteration)for(const [key,k] of [['loopState','state'],['loopStop','stop'],['loopLimit','limit']])
   bindField(key,()=>t.iteration[k],v=>t.iteration[k]=v,k==='limit')
  bindField('stepTitle',()=>t.title,v=>t.title=v)
  bindField('stepId',()=>t.id,v=>t.id=v)
  for(const k of ['title','id','version','summary','author','agent','license'])
   bindField('arch'+k[0].toUpperCase()+k.slice(1),()=>state[k],v=>state[k]=v,k==='version')
  el('previewContract').onclick=()=>{
   try{
    const order=feasible()
    pop('架构接口',`<p>${esc(order.map(i=>graph()[i].title).join(' → '))}</p><pre>${esc(JSON.stringify({contract,graph:graph()},null,2))}</pre>`)
   }catch(e){el('archProblem').textContent=e.message}
  }
  el('proposalZip').onclick=async()=>{
   try{
    const item=archive()
    await saveContributionZip(item,{})
    if(pane.isConnected)readyToReview(item.id,item.author,'架构')
   }catch(e){if(pane.isConnected)el('archProblem').textContent=e.message}
  }
  status();draw();persist()
  const b=el('proposalMap').querySelector('[aria-pressed="true"]')
  const viewer=el('proposalMap').parentElement
  if(b.offsetTop+b.offsetHeight>viewer.clientHeight)viewer.scrollTop=b.offsetTop-viewer.clientHeight/3
 }
 render()
 const resizer=new ResizeObserver(()=>{if(pane.isConnected)draw();else resizer.disconnect()})
 resizer.observe(pane)
}
