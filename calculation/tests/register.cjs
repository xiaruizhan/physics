// Read only the published registry. ZIP files are local temporary browser downloads.
const {chromium}=require('playwright-core')
const assert=require('node:assert/strict')
const fs=require('node:fs')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
const {execFileSync}=require('node:child_process')
const {createHash}=require('node:crypto')
const root=path.join(__dirname,'..')
const cli=args=>JSON.parse(execFileSync(process.env.PYTHON||'python3',['-B',...args],{cwd:root,encoding:'utf8'}))
const sha=data=>createHash('sha256').update(data).digest('hex')

async function registerTests(){
 const base=(process.env.SITE_URL||pathToFileURL(path.join(root,'dist/calculation/index.html')).href).split('#')[0]
 const browser=await chromium.launch({channel:'chrome',headless:true})
 const errors=[]
 try{
  const page=await browser.newPage({viewport:{width:1370,height:1010},acceptDownloads:true,reducedMotion:'reduce'})
  page.setDefaultTimeout(7000)
  page.on('pageerror',err=>errors.push(err.message))
  page.on('request',r=>{
   if(r.method()!=='GET'||(/^https?:/.test(r.url())&&new URL(r.url()).origin!==new URL(base).origin))
    errors.push('Unexpected network request: '+r.url())
  })
  async function route(id){
   await page.goto(base+'#reviews/register'+(id?'/'+id:''))
   await page.waitForSelector('#regForm')
  }
  async function fields(values){
   for(const [key,value] of Object.entries(values))await page.fill('#reg'+key,value)
  }
  const download=async selector=>{
   const [d]=await Promise.all([page.waitForEvent('download'),page.click(selector)])
   return d
  }
  async function check(id){
   const d=await download('#regExport'),target=await d.path()
   assert.equal(d.suggestedFilename(),id+'.zip')
   const result=cli(['tools/contributions.py','verify',target])
   assert.equal(result.codeExecuted,false)
   assert.equal(result.scientificAdmissions,0)
   const summary=cli(['-c',[
    "import sys,json,zipfile;sys.path.insert(0,'tools');import contributions as c",
    "z=zipfile.ZipFile(sys.argv[1]);assert not z.testzip()",
    "data=c.registry(addition=sys.argv[1]);key=sys.argv[2]",
    "print(json.dumps(dict(files=z.namelist(),item=next(v for v in data['items'] if v['id']==key),",
    "   matches=[v['implementation'] for v in data['matches'] if v['task']==key])))"
   ].join('\n'),target,id])
   await d.delete()
   assert.ok((await page.innerText('#verifyCode')).includes('verify '+id+'.zip'))
   assert.ok((await page.getAttribute('dialog[open] a[href*="compare"]','href')).includes('guest:contribution/'+id))
   await page.keyboard.press('Escape')
   return summary
  }
  const snapshot=async name=>{
   if(!process.env.SHOTS)return
   await page.evaluate(()=>window.scrollTo(0,0))
   await page.screenshot({path:path.join(process.env.SHOTS,'register-'+name+'.png'),fullPage:true})
  }
  const template=async()=>{
   const file=await download('#regTemplate')
   const obj=JSON.parse(fs.readFileSync(await file.path(),'utf8'))
   await file.delete()
   return obj
  }
  const upload=async raw=>page.setInputFiles('#regReference',{name:'values.json',mimeType:'application/json',buffer:Buffer.from(raw)})
  const invalid=async(raw,regex)=>{
   await upload(raw)
   await page.waitForFunction(()=>document.querySelector('#regFileError').textContent.length>0)
   assert.match(await page.innerText('#regFileError'),regex)
   assert.equal(await page.innerText('#regPreview'),'')
  }
  const input={Title:'隔离传输测试',Key:'browser-task',Author:'guest',Agent:'Interface test',License:'Local test only',
   Summary:'仅转送已有公开观测，未进行新的实验或验证。',Protocol:'Test fixture / 3',Rounds:'4'}
  await route('xas-window')
  assert.equal(await page.inputValue('#regOrigin'),'xas-window')
  const nMatches=parseInt(await page.innerText('#regMatches'),10)
  assert.ok(nMatches>=2)
  await page.click('#regMatches')
  assert.equal(await page.locator('dialog[open] a[href^="#reviews/item/"]').count(),nMatches)
  await page.keyboard.press('Escape')
  assert.equal(await page.isVisible('#regMethod'),false)
  assert.match(await page.innerText('.regGuide'),/同一份 PR/)
  assert.match(await page.getAttribute('.regGuide a','href'),/docs\/contributions.md/)
  const baseEntry=await page.evaluate(()=>entryById('xas-window'))
  const sample=await template()
  assert.deepEqual(Object.keys(sample.targets).sort(),['FeO','Pd'])
  assert.deepEqual(sample.inputs,await page.evaluate(()=>DB.workflows.forms.find(x=>x.task.id==='xas-window').inputs))
  // Transport known public vectors as temporary fixtures. Never publish or add scientific scores.
  const measurements=await page.evaluate(()=>Object.fromEntries(['FeO','Pd'].map(s=>[s,reference.systems[s].scans.map(x=>x.mu)])))
  const good=JSON.stringify({...sample,targets:measurements})
  await fields(input)
  await invalid('invalid',/无法解析/)
  await invalid(JSON.stringify(sample),/121/)
  await invalid(good.replace('{"inputs":','{"inputs":{},"inputs":'),/重复/)
  await invalid(good.replace(sample.inputs.FeO,'1'.repeat(64)),/摘要/)
  const drift=structuredClone(measurements)
  drift.Pd[0][4]+=0.7
  await invalid(JSON.stringify({...sample,targets:drift}),/归一/)
  await upload(good)
  await page.waitForSelector('#regPreview svg')
  assert.equal(await page.locator('#regPreview svg').count(),2)
  await snapshot('task')
  await fields({Protocol:baseEntry.details.protocol})
  await page.click('#regExport')
  assert.match(await page.innerText('#regError'),/新.*协议/)
  await fields({Protocol:input.Protocol})
  const first=await check('browser-task')
  assert.equal(first.item.kind,'task')
  assert.deepEqual(first.item.parents,[{id:baseEntry.id,sha256:baseEntry.sha256}])
  assert.equal(first.item.version,baseEntry.version+1)
  assert.equal(first.item.details.evaluator,'values/1')
  assert.equal(first.item.details.reference.sha256,sha(good))
  assert.deepEqual(first.item.contract,baseEntry.contract)
  assert.equal(first.item.details.repeats,4)
  assert.ok(['blas-fsr','schur-fsr'].every(k=>first.matches.includes(k)))
  assert.equal(first.matches.length,nMatches)
  assert.equal(first.files.length,2)
  await page.uncheck('#regSystems input[value="xas-pd"]')
  assert.equal(await page.innerText('#regPreview'),'')
  assert.equal(await page.inputValue('#regReference'),'')
  await invalid(good,/所选体系/)
  await page.uncheck('#regSystems input[value="xas-feo"]')
  assert.equal(await page.isDisabled('#regExport'),true)
  await page.check('#regSystems input[value="xas-feo"]')
  await page.selectOption('#regAlgorithm','schur-fsr')
  assert.match(await page.innerText('#regMatches'),/^1 /)
  const reduced=await template()
  assert.deepEqual(Object.keys(reduced.targets),['FeO'])
  reduced.targets.FeO=measurements.FeO
  await upload(JSON.stringify(reduced))
  await page.waitForSelector('#regPreview svg')
  await fields({Key:'browser-feo'})
  const subset=await check('browser-feo')
  assert.deepEqual(subset.item.tags.systems,['FeO'])
  assert.deepEqual(subset.matches,['schur-fsr'])
  await page.click('[data-regkind=method]')
  assert.equal(await page.inputValue('#regSummary'),'')
  assert.equal(await page.inputValue('#regOrigin'),'feff-rs')
  assert.equal(await page.isVisible('#regTask'),false)
  const method=await page.evaluate(()=>entryById('feff-rs'))
  await fields({Summary:method.summary,Equation:method.details.equation,Prediction:method.details.prediction,
   Failure:method.details.failure,Key:'browser-method',Title:'测试方程版本'})
  await page.click('#regExport')
  assert.match(await page.innerText('#regError'),/改变/)
  await fields({Key:'feff-rs',Summary:'隔离测试中考察投影假设。',Failure:'偏差超过声明阈值即不支持假设。'})
  await page.click('#regExport')
  assert.match(await page.innerText('#regError'),/标识/)
  await fields({Key:'browser-method'})
  await snapshot('method')
  const revised=await check('browser-method')
  assert.equal(revised.item.kind,'method')
  assert.equal(revised.item.version,method.version+1)
  assert.deepEqual(revised.item.parents,[{id:method.id,sha256:method.sha256}])
  assert.deepEqual(revised.item.roles.guest,['theory'])
  assert.equal(revised.item.agent,'Interface test')
  assert.deepEqual(revised.item.tags.systems,['FeO'])
  assert.match(revised.item.details.failure,/阈值/)
  assert.equal(revised.files.length,1)
  await page.selectOption('#regOrigin','xas-mu')
  assert.match(page.url(),/xas-mu\?kind=method$/)
  await fields({Key:'browser-original'})
  const independent=await check('browser-original')
  assert.deepEqual(independent.item.parents,[])
  assert.equal(independent.item.version,1)
  await page.reload()
  await page.waitForSelector('#regMethod')
  await page.setViewportSize({width:375,height:780})
  await route('xas-pd')
  await page.waitForSelector('#regTask')
  assert.deepEqual(Object.keys((await template()).targets),['Pd'])
  assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await snapshot('mobile')
  await route('feff-rs')
  await page.waitForSelector('#regMethod')
  assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await page.goto(base+'#reviews/register/typo')
  await page.waitForSelector('#reviewDesk a[href="#reviews/registry"]')
  assert.equal(await page.locator('#regForm').count(),0)
  assert.deepEqual(errors,[])
  console.log('Web registration agrees with CLI on methods, derived and new versions, reference bytes, scope, matches and rejected data.')
 }finally{await browser.close()}
}

registerTests().catch(e=>{console.error(e);process.exitCode=1})
