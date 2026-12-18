'use strict'
// Browser tests use in-memory synthetic entries for arbitrary topologies.
// No new contribution files, branch jobs or API writes are created.
const {chromium}=require('playwright-core')
const {pathToFileURL}=require('node:url')
const path=require('node:path')
const assert=require('node:assert/strict')
const root=(process.env.SITE_URL||pathToFileURL(path.join(__dirname,'../dist/calculation/index.html')).href).split('#')[0]
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({viewport:{width:1390,height:900}})
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  page.setDefaultTimeout(5000)
  const q=s=>page.locator('#contractView '+s).first()
  const text=s=>q(s).innerText()
  const click=s=>q(s).click()
  const tab=k=>click('.cg-tabs [data-cg-pane="'+k+'"]')
  const count=s=>page.locator('#contractView '+s).count()
  const fit=async()=>assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),true)
  const open=async()=>{
   await page.goto(root+'#reviews/item/feff-fsr/response')
   await q('[data-cg-node=response][aria-pressed=true]').waitFor()
  }
  await open()
  assert.equal(await count('[data-cg-node]'),3)
  assert.equal(await count('.cg-plane>svg>g'),3)
  assert.equal(await q('[data-cg-pick=impl]').inputValue(),'schur-fsr')
  assert.match(await text('.cg-port'),/局域格林函数/)
  assert.match(await text('.cg-port'),/P × P/)
  assert.equal(await q('.cg-actions [href^="#reviews/design/"]').getAttribute('href'),'#reviews/design/feff-fsr')
  await click('[data-cg-port="1"]')
  assert.equal(await count('.cg-flowing'),2)
  assert.match(await text('.cg-port'),/散射矩阵/)
  await click('.cg-port [data-cg-select=phase]')
  assert.match(await text('.cg-head h3'),/原子势/)
  assert.equal(await count('.cg-flowing'),2)
  await page.reload()
  await q('[data-cg-node=phase][aria-pressed=true]').waitFor()
  assert.match(await text('.cg-port'),/散射矩阵/)
  await click('[data-cg-node=response]')
  await tab('code')
  assert.match(await text('.cg-inspect'),/本节点已绑定/)
  assert.match(await text('.cg-inspect'),/embedding\.cpp/)
  assert.equal(await q('a[href="#reviews/prepare/schur-projector"]').count(),1)
  await q('[data-cg-pick=impl]').selectOption('blas-fsr')
  assert.match(await text('.cg-inspect'),/未单独登记/)
  assert.match(await text('.cg-inspect'),/接口相符/)
  // Implementation compatibility rejects shape and domain mismatches.
  await page.evaluate(()=>{
   const valid=entryById('schur-projector')
   for(const kind of ['shape','systems','conditions','unit','owner']){
    const c=structuredClone(valid)
    c.id=c.title='mismatch-'+kind
    if(kind==='shape')c.contract.outputs[0].shape='scalar'
    if(kind==='systems')c.tags.systems=[]
    if(kind==='conditions')c.contract.conditions.extra='cold'
    if(kind==='unit')c.contract.inputs[0].unit='eV'
    if(kind==='owner')c.details.stage='other'
    DB.contributions.items.push(c)
   }
  })
  await tab('code')
  assert.doesNotMatch(await text('.cg-inspect'),/mismatch-/)
  await q('[data-cg-pick=impl]').selectOption('schur-fsr')
  await tab('results')
  assert.match(await text('.cg-inspect'),/同批整链对照/)
  assert.match(await text('.cg-inspect'),/当前节点没有单独计时/)
  assert.match(await text('.cg-inspect'),/Δ 时间/)
  assert.match(await q('a[href*="reference/"]').getAttribute('href'),/xas-k\.json/)
  // A shared environment fingerprint is insufficient when evidence files differ.
  await page.evaluate(()=>entryById('blas-check').details.evidence.sha256='f'.repeat(64))
  await tab('results')
  assert.doesNotMatch(await text('.cg-inspect'),/Δ 时间/)
  assert.match(await text('.cg-inspect'),/不做性能比较/)
  await page.evaluate(()=>{
   DB.contributions.results.find(r=>r.implementation==='schur-fsr').status='evidence-only'
  })
  await tab('results')
  assert.equal(await count('.cg-numbers'),0)

  // An independent carbon model diagram, no method, no component or measurements.
  const topology=await page.evaluate(()=>{
   const p=q=>({quantity:q,unit:'a.u.',shape:'3 × 3'})
   const n=(id,inputs,output)=>({id,title:'过程 '+id,inputs:inputs.map(p),outputs:[p(output)],iteration:null})
   const graph=[n('merge',['a','b','c'],'d'),n('next',['root'],'c'),n('middle',['a'],'b'),n('first',['root'],'a')]
   graph[2].iteration={state:'density',stop:'residual below tolerance',limit:85}
   const e={...structuredClone(entryById('feff-fsr')),id:'carbon-demo',title:'Carbon',sha256:'1'.repeat(64),
    tags:{algorithm:'*',systems:['C'],observable:'d'},order:[],
    contract:{inputs:[p('root')],outputs:[p('d')],conditions:{pressure:'ambient'}},details:{method:null,graph}}
   DB.contributions.items.push(e)
   const {groups,edges}=contractTopology(e)
   mountContractGraph(document.querySelector('#contractView'),e,'middle')
   return {groups:groups.map(x=>x.length),edges:edges.length}
  })
  assert.deepEqual(topology,{groups:[2,1,1],edges:4})
  assert.equal(await count('[data-cg-node]'),4)
  assert.equal(await count('[data-cg-pick=impl]'),0)
  assert.match(await text('.cg-loop'),/85/)
  await click('[data-cg-scope]')
  assert.equal(await count('[data-cg-node]'),3)
  await tab('results')
  assert.match(await text('.cg-inspect'),/暂无整链实现/)
  await tab('code')
  assert.match(await text('.cg-inspect'),/暂无已绑定组件/)
  assert.equal(await q('.cg-actions [href^="#reviews/design/"]').getAttribute('href'),'#reviews/design/carbon-demo')
  await page.setViewportSize({width:375,height:812})
  await tab('ports')
  await click('[data-cg-zoom=fit]')
  await click('[data-cg-zoom=in]')
  await click('[data-cg-zoom=out]')
  await q('[data-cg-pick=node]').selectOption('merge')
  await fit()
  assert.match(await text('.cg-port'),/过程 middle/)
  assert.equal(await count('[data-cg-port]'),4)
  await click('[data-cg-port="3"]')
  assert.match(await text('.cg-port'),/架构输出/)
  await fit()
  const large=await page.evaluate(()=>{
   const e=structuredClone(entryById('carbon-demo'))
   const port=i=>({quantity:'q'+i,shape:'scalar',unit:'eV'})
   e.details.graph=Array.from({length:128},(_,i)=>({id:'op'+i,title:'执行步骤'+i,inputs:[port(i)],outputs:[port(i+1)],iteration:null})).reverse()
   e.contract.inputs=[port(0)]
   e.contract.outputs=[port(128)]
   mountContractGraph(document.querySelector('#contractView'),e,'op127')
   const last=document.querySelector('[data-cg-node=op127]').getBoundingClientRect()
   let cyclic=false
   e.details.graph.at(-1).inputs=[port(128)]
   try{contractTopology(e)}catch{cyclic=true}
   return [last.left>=0&&last.right<=innerWidth,cyclic]
  })
  assert.equal(await count('[data-cg-node]'),128)
  assert.deepEqual(large,[true,true])
  await fit()
  assert.deepEqual(errors,[])
  console.log('Contribution graph · typed ports, branches, implementation matching, scope, missing evidence, batch isolation and mobile checked')
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
