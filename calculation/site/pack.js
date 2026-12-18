'use strict'

// ZIP32, stored entries, fixed timestamps. No source is evaluated or sent over the network.
const contributionArchive = (() => {
 const utf8 = new TextEncoder()
 const crc = Uint32Array.from({length:256},(_,i)=>{
  for(let k=0;k<8;k++)i=(i>>>1)^((i&1)?0xedb88320:0)
  return i>>>0
 })
 function crc32(data){
  let x=0xffffffff
  for(const b of data)x=(x>>>8)^crc[(x^b)&255]
  return (x^0xffffffff)>>>0
 }
 function require(ok,reason){if(!ok)throw new Error(reason)}
 async function sha(data){
  require(globalThis.crypto?.subtle,'请通过 HTTPS 或 localhost 打开，浏览器才能计算 SHA-256。')
  const bytes=new Uint8Array(await crypto.subtle.digest('SHA-256',data))
  return Array.from(bytes,b=>b.toString(16).padStart(2,'0')).join('')
 }
 function validPath(name){
  return typeof name==='string' && name.length<=300 &&
    name.split('/').every(part=>/^[A-Za-z0-9_-][A-Za-z0-9_.-]*$/.test(part))
 }
 function text(value,limit=250){
  return typeof value==='string' && value.trim()===value && value.length>0 && value.length<=limit &&
   !/[<>]|\/Users\/|\/home\/|file:\/\/|[A-Za-z]:\\|[\p{C}\p{Zl}\p{Zp}]|[^\S ]/u.test(value)
 }
 function asSource(bytes){
  let body
  try{body=new TextDecoder('utf-8',{fatal:true}).decode(bytes)}
  catch{throw Error('源码需要 UTF-8 编码。')}
  require(body.trim().length && !body.includes('\0'),'不能打包空白源码或二进制文件。')
 }
 function encodeZip(entries){
  const parts=Object.keys(entries).sort().map(key=>{
   const name=utf8.encode(key), data=entries[key]
   return {name,data,check:crc32(data)}
  })
  const length=parts.reduce((n,f)=>n+76+2*f.name.length+f.data.length,22)
  const result=new Uint8Array(length), view=new DataView(result.buffer)
  let cursor=0
  const u16=n=>{view.setUint16(cursor,n,true);cursor+=2}
  const u32=n=>{view.setUint32(cursor,n,true);cursor+=4}
  const append=bytes=>{result.set(bytes,cursor);cursor+=bytes.length}
  function header(f){
   u16(20);u16(0x0800);u16(0);u16(0);u16(33)
   u32(f.check);u32(f.data.length);u32(f.data.length)
   u16(f.name.length);u16(0)
  }
  for(const f of parts){
   f.offset=cursor;u32(0x04034b50);header(f);append(f.name);append(f.data)
  }
  const central=cursor
  for(const f of parts){
   u32(0x02014b50);u16(0x0314);header(f);u16(0);u16(0);u16(0);u32(0x81a40000);u32(f.offset);append(f.name)
  }
  const size=cursor-central
  u32(0x06054b50);u16(0);u16(0);u16(parts.length);u16(parts.length);u32(size);u32(central);u16(0)
  require(cursor===length,'ZIP 目录长度异常。')
  return result
 }
 async function pack(manifest,files,{download=true}={}){
  require(manifest?.schema==='ofp-contribution/1' && typeof manifest.id==='string' &&
          /^[a-z0-9][a-z0-9-]{0,62}$/.test(manifest.id),'投稿版本标识无效。')
  require(Array.isArray(manifest.source) && files && typeof files==='object','缺少投稿清单或文件。')
  const folder='contributions/'+manifest.id+'/'
  const entries=Object.create(null), expected=new Map(), seen=new Set()
  const meta=utf8.encode(JSON.stringify(manifest,null,2)+'\n')
  let total=meta.length
  require(total<=2000000,'版本清单超过 2 MB。')
  entries[folder+'manifest.json']=meta
  for(const d of [...manifest.source,manifest.details?.evidence,manifest.details?.reference,manifest.details?.structure]){
   if(!d)continue
   require(validPath(d.path) && /^[a-f0-9]{64}$/.test(d.sha256),'清单路径或文件摘要无效。')
   if(!d.path.startsWith(folder)){
    require(!d.path.startsWith('contributions/'),'请使用当前条目的文件路径。')
    continue
   }
   require(/^(src|evidence|reference)\//.test(d.path.slice(folder.length)),'请选择源码、证据或参考文件。')
   require(!seen.has(d.path.toLowerCase()),'文件名重复或大小写冲突。')
   seen.add(d.path.toLowerCase())
   expected.set(d.path,d.sha256)
  }
  require(Object.keys(files).length<128,'投稿包最多包含 127 份文件和一份清单。')
  for(const [path,bytes] of Object.entries(files)){
   require(expected.has(path),'文件未在当前清单中登记。')
   require(bytes instanceof Uint8Array && bytes.length>0 && bytes.length<=2000000,'每个文件必须非空且不超过 2 MB。')
   total+=bytes.length
   require(total<=12000000,'投稿包文件总量超过 12 MB。')
   entries[path]=bytes.slice()
  }
  for(const [path,pin] of expected){
   require(entries[path],'清单中存在缺失文件。')
   if(path.startsWith(folder+'src/'))asSource(entries[path])
   require(await sha(entries[path])===pin,'文件摘要不符，请重新选择文件。')
  }
  const zip=encodeZip(entries)
  if(download){
   const a=document.createElement('a')
   a.download=manifest.id+'.zip'
   a.href=URL.createObjectURL(new Blob([zip],{type:'application/zip'}))
   a.click()
   setTimeout(()=>URL.revokeObjectURL(a.href),30000)
  }
  return zip
 }
 return {pack,sha,text,require,validPath,asSource}
})()

async function saveContributionZip(manifest,files,settings){
 return contributionArchive.pack(manifest,files,settings)
}

// Mirror validate_bindings in tools/contributions.py using the registered data.
// Port order is insignificant. Bindings are explicit and never inherited.
function sourceComponentMatches(component,node,template){
 if(component?.kind!=='component'||component.details.stage!==node.id)return false
 const equal=(a,b)=>a.length===b.length&&a.every(p=>b.some(t=>
  p.quantity===t.quantity&&p.unit===t.unit&&p.shape===t.shape))
 const ca=component.contract,cb=template.contract
 return ['inputs','outputs'].every(k=>equal(ca[k],node[k]))&&
  Object.keys(ca.conditions).length===Object.keys(cb.conditions).length&&
  Object.entries(ca.conditions).every(([k,v])=>Object.hasOwn(cb.conditions,k)&&cb.conditions[k]===v)&&
  template.tags.systems.every(system=>component.tags.systems.includes(system))&&
  template.tags.observable===component.tags.observable
}

function sourceBindings(form){
 const picker=form.querySelector('#templateCode')
 const area=document.createElement('section')
 area.id='componentBindings'
 picker.closest('label').after(area)
 const all=DB.contributions.items.filter(t=>t.kind==='component')
 const template=()=>entryById(picker.value)
 const architecture=t=>t.kind==='architecture'?t:t.kind==='implementation'?entryById(t.details.architecture.id):null
 let slots=[]
 const status=()=>{
  const feedback=area.querySelector('#bindingStatus')
  if(!feedback)return
  const n=slots.filter(s=>s.select.value).length
  feedback.textContent=n?'已选择 '+n+' 个节点':'未绑定'
  for(const {select,info,choices} of slots){
   const component=choices.find(t=>t.id===select.value)
   info.innerHTML=component?`<a href="${entryLink(component)}" target="_blank" rel="noopener">查看组件与依赖 ${out}</a>
    <p>${esc([...new Set(component.source.map(s=>s.language))].join('、'))}　·　${esc(component.license)}</p>
    <p>${esc(component.details.test)}</p>`:''
  }
 }
 function render(){
  slots=[]
  const t=template(),arch=t&&architecture(t)
  area.hidden=!arch
  if(!arch){area.replaceChildren();return}
  const compatible=arch.details.graph.map(node=>({node,choices:all.filter(c=>sourceComponentMatches(c,node,t))}))
  const applicable=compatible.filter(s=>s.choices.length)
  const unavailable=compatible.filter(s=>!s.choices.length)
  area.innerHTML=`<div class="row"><b>复用已登记组件</b><span id="bindingStatus" role="status"></span></div>
   ${applicable.map(({node,choices},i)=>`<div class="bindingSet"><label>${esc(node.title)}${options('bindStage'+i,esc(node.title+' · 选择组件'),
     [['','不绑定'],...choices.map(c=>[c.id,c.title+' · v'+c.version])],'')}</label><div id="bindingInfo${i}"></div></div>`).join('')}
   <p>${applicable.length?'只记录显式选择的依赖。请在入口代码中实际调用，并保留构建和验证说明。':'没有与这些节点、端口及适用范围匹配的登记组件。仍可提交独立实现。'}</p>
   <details><summary>核对节点接口${unavailable.length?' · '+unavailable.length+' 个节点暂无组件':''}</summary>
    ${compatible.map(({node,choices})=>`<div class="bindingPort"><b>${esc(node.title)}</b><span>${choices.length?'有 '+choices.length+' 个候选':'暂无组件'}</span>
    ${['inputs','outputs'].map(k=>`<p>${k==='inputs'?'输入':'输出'}　${esc(node[k].map(p=>[p.quantity,p.unit,p.shape].join(' · ')).join('、')||'无')}</p>`).join('')}</div>`).join('')}
    <a href="${entryLink(arch)}" target="_blank" rel="noopener">查看登记架构 ${out}</a></details>`
  slots=applicable.map(({node,choices},i)=>{
   const select=area.querySelector('#bindStage'+i)
   select.dataset.bindstage=node.id
   select.addEventListener('change',status)
   return {node,choices,select,info:area.querySelector('#bindingInfo'+i)}
  })
  status()
 }
 picker.addEventListener('change',render)
 render()
 return ()=>{
  const t=template(),arch=architecture(t),entries=[]
  for(const {node,select,choices} of slots){
   if(!select.value)continue
   const part=choices.find(t=>t.id===select.value)
   const stage=arch?.details.graph.find(n=>n.id===node.id)
   contributionArchive.require(stage&&part&&sourceComponentMatches(part,stage,t),'组件与所选架构不匹配，请重新选择。')
   entries.push([stage.id,{id:part.id,sha256:part.sha256}])
  }
  return Object.fromEntries(entries)
 }
}

function bindSourcePack(){
 const form=document.querySelector('#recipe')
 if(!form || form.querySelector('#sourcePack'))return
 const {require,sha,text,asSource}=contributionArchive
 const pick=id=>form.querySelector('#'+id)
 const field=id=>pick(id+'Code').value.trim()
 const entry=pick('fileCode'), language=pick('langCode'), error=pick('recipeError')
 const submit=form.querySelector('button[type="submit"]')
 const selectedBindings=sourceBindings(form)
 if(!pick('agentCode')){
  const terms=pick('rightsCode').closest('label')
  const credits=document.createElement('div')
  credits.className='inputduo'
  credits.innerHTML='<label>执行者<input id="agentCode" value="human" maxlength="100" required></label>'
  terms.before(credits)
  credits.append(terms)
 }
 let revision=0
 form.addEventListener('input',()=>{revision++;error.textContent=''})
 const types={rs:'Rust',c:'C',h:'C',cc:'C++',cpp:'C++',hpp:'C++',cxx:'C++',
  f:'Fortran',f77:'Fortran 77',f90:'Fortran',f95:'Fortran',py:'Python',jl:'Julia',
  go:'Go',cu:'CUDA',cuh:'CUDA',js:'JavaScript',ts:'TypeScript',m:'MATLAB',
  java:'Java',swift:'Swift',r:'R',zig:'Zig',sh:'Shell',toml:'TOML',txt:'Text'}
 const view=document.createElement('section')
 view.id='sourcePack'
 view.className='packArea'
 view.innerHTML=`<div class="row"><b>源文件</b><div class="tools">
   <input type="file" id="zipSources" multiple hidden aria-label="选择源文件">
   <button class="soft" type="button" id="zipPick">${icon('Plus',15)} 选择文件</button>
   <button class="plain" id="zipClear" type="button" hidden>清空</button></div></div>
   <div id="sourceList"></div>
   <p id="sourceNotice" role="status"></p>`
 form.insertBefore(view,error)
 const actions=document.createElement('div')
 actions.className='tools';actions.id='sourceActions'
 actions.innerHTML=`<button class="primary" type="button" id="sourceZip">${icon('Download')} 下载投稿包</button>`
 form.append(actions)
 submit.className='soft'
 actions.append(submit)
 const picker=pick('zipSources'), list=pick('sourceList'), pack=pick('sourceZip')
 const clear=pick('zipClear'),notice=pick('sourceNotice')
 let files=[], selected=0
 function ordered(){return [files[selected],...files.filter((_,i)=>i!==selected)]}
 function choose(index){
  revision++
  selected=index
  entry.value=files[index].file.name
  language.value=files[index].lang
  error.textContent=''
 }
 function render(){
  const total=files.reduce((n,t)=>n+t.file.size,0)
  const empty=!files.length
  clear.hidden=empty;entry.readOnly=!empty
  pack.disabled=empty
  const size=total<1000?total+' B':(total/1000).toFixed(1)+' kB'
  notice.textContent=empty?'支持多文件。仅在本页打包，不上传、不运行。':
    files.length+' 个文件 · '+size+' · 选择入口并核对语言'
  list.innerHTML=files.map(({file,lang},i)=>`<div class="packRow">
   <input type="radio" name="sourceEntry" data-entry="${i}" aria-label="${esc(file.name)} 作为入口" ${i===selected?'checked':''}>
   <label for="srcLang${i}" title="${esc(file.name)}">${esc(file.name)}</label>
   <input id="srcLang${i}" data-lang="${i}" aria-label="${esc(file.name)} 的语言" value="${esc(lang)}" placeholder="语言" maxlength="50" required>
  </div>`).join('')
  if(!empty)choose(selected)
 }
 pick('zipPick').onclick=()=>picker.click()
 clear.onclick=()=>{
  revision++
  files=[];selected=0;picker.value='';error.textContent='';render()
  pick('zipPick').focus()
 }
 picker.onchange=()=>{
  const next=Array.from(picker.files)
  picker.value=''
  if(!next.length)return
  try{
   const names=new Set(files.map(t=>t.file.name.toLowerCase()))
   const input=next.map(file=>{
    const key=file.name.toLowerCase()
    require(file.name.length<=90 && /^[A-Za-z0-9_][A-Za-z0-9_.-]*$/.test(file.name),
      '文件名请用英文、数字或下划线开头，支持点与横线，最多 90 个字符。')
    require(!names.has(key),'已选择同名文件。可清空后重选，或使用命令行保留子目录。')
    names.add(key)
    require(file.size>0 && file.size<=2000000,'每个文件必须非空且不超过 2 MB。')
    const ext=key.split('.').at(-1)
    const lang=entry.value===file.name?language.value:Object.hasOwn(types,ext)?types[ext]:''
    return {file,lang}
   })
   const combined=files.concat(input)
   require(combined.length<128,'最多选择 127 份源文件。')
   require(combined.reduce((n,t)=>n+t.file.size,0)<12000000,'文件总量已达 12 MB。')
   const desired=combined.findIndex(t=>t.file.name===entry.value)
   selected=Math.max(desired,0)
   files=combined
   render()
  }catch(e){error.textContent=e.message+(files.length?' 本次选择未添加，原有列表保留。':'')}
 }
 list.onchange=e=>{
  if(e.target.dataset.entry!==undefined)choose(+e.target.dataset.entry)
 }
 list.oninput=e=>{
  if(e.target.dataset.lang===undefined)return
  const index=+e.target.dataset.lang
  files[index].lang=e.target.value
  if(index===selected)language.value=e.target.value
 }
 language.addEventListener('input',()=>{
  if(files.length){
   files[selected].lang=language.value
   pick('srcLang'+selected).value=language.value
  }
 })
 function collect(){
  const template=entryById(field('template')), key=field('new'), author=field('owner')
  require(template && ['architecture','implementation','component'].includes(template.kind),'请选择已登记的模板。')
  require(/^[a-z0-9][a-z0-9-]{0,62}$/.test(key)&&!entryById(key),'请使用新的小写版本标识，支持数字和横线。')
  require(/^[A-Za-z0-9][A-Za-z0-9_-]{0,62}$/.test(author),'请填写公开的 GitHub 用户名。')
  const title=field('title'),summary=field('summary').replace(/\s+/g,' '),license=field('rights'),agent=field('agent')
  require(text(title)&&text(summary,2000)&&text(license)&&text(agent,100),'请填写可公开的标题、执行者、说明和使用条款，移除本机路径或尖括号。')
  const isComponent=template.kind==='component',isRoot=template.kind==='architecture'
  const build=field('build')
  require(isComponent||text(build,1000),'请填写可公开的构建说明。')
  const pin={id:template.id,sha256:template.sha256}
  const target='contributions/'+key+'/src/'+files[selected].file.name
  const details=isComponent?{...template.details,entry:target}:
   {architecture:isRoot?pin:template.details.architecture,bindings:selectedBindings(),entry:target,build}
  const manifest={schema:DB.contributions.schema,id:key,version:isRoot?1:template.version+1,
   kind:isComponent?'component':'implementation',title,author,agent,
   roles:{[author]:['implementation']},summary,license,tags:{...template.tags,algorithm:key},
   contract:template.contract,source:[],parents:isRoot?[]:[pin],details}
  return manifest
 }
 pack.onclick=async()=>{
  if(!files.length||!form.reportValidity())return
  error.textContent=''
  pack.disabled=true
  const active=ordered().map(t=>({...t}))
  const snapshot=revision
  try{
   const manifest=collect(), key=manifest.id, user=manifest.author, contents={}
   for(const {file,lang} of active){
    require(text(lang.trim(),60),'请为每个文件填写有效语言。')
    const path='contributions/'+key+'/src/'+file.name
    const bytes=new Uint8Array(await file.arrayBuffer())
    asSource(bytes)
    contents[path]=bytes
    manifest.source.push({path,language:lang.trim(),sha256:await sha(bytes)})
   }
   if(!form.isConnected||snapshot!==revision)return
   await saveContributionZip(manifest,contents)
   if(!form.isConnected)return
   readyToReview(key,user,'源码')
  }catch(e){error.textContent=e.message}
  finally{pack.disabled=!files.length}
 }
 // Keep the original CLI path. Match the ZIP's single-line summary without modifying the draft.
 const prepareCLI=form.onsubmit
 let bindingArgs=[]
 form.onsubmit=e=>{
  const desc=pick('summaryCode'), original=desc.value
  if(!text(field('agent'),100)||files.some(t=>!text(t.lang.trim(),60))){
   e.preventDefault()
   error.textContent='请核对执行者和每个源文件的语言。'
   return
  }
  desc.value=original.trim().replace(/\s+/g,' ')
  error.textContent=''
  try{
   bindingArgs=Object.entries(selectedBindings()).map(([stage,c])=>stage+'='+c.id)
   return prepareCLI.call(form,e)
  }catch(ex){e.preventDefault();error.textContent=ex.message}
  finally{desc.value=original}
 }
 form.addEventListener('submit',()=>{
  const code=$('#recipeCode')
  if(!code || !modal.open || error.textContent)return
  const quote=x=>"'"+x.replaceAll("'","'\\''")+"'"
  const extra=ordered().slice(1).map(({file,lang})=>
   ' --source '+quote(file.name)+' --language '+quote(lang.trim())).join('')
  const marker=' --author '+field('owner')+' --language '+quote(field('lang'))
  const binds=bindingArgs.map(pair=>' --bind '+quote(pair)).join('')
  const command=code.textContent.replace(marker,()=>marker+extra+' --agent '+quote(field('agent'))+binds)
  code.textContent=command
  $('#copyRecipe').onclick=()=>copyToAgent(command)
 })
 render()
}
