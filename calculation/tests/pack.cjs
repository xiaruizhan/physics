// Verify actual browser ZIP bytes with the repository's Python CLI, independent of the web UI.
const {chromium}=require('playwright-core')
const assert=require('node:assert/strict')
const fs=require('node:fs')
const path=require('node:path')
const os=require('node:os')
const {pathToFileURL}=require('node:url')
const {execFileSync}=require('node:child_process')
const {createHash}=require('node:crypto')
const root=path.join(__dirname,'..')
const cli=(args)=>execFileSync(process.env.PYTHON||'python3',['-B',...args],{cwd:root,encoding:'utf8'})
const file=(name,text)=>({name,mimeType:'text/plain',buffer:Buffer.from(text)})
const sha=data=>createHash('sha256').update(data).digest('hex')

;(async()=>{
 const base=process.env.SITE_URL||pathToFileURL(path.join(root,'dist/calculation/index.html')).href
 const browser=await chromium.launch({channel:'chrome',headless:true})
 const errors=[]
 try{
  const page=await browser.newPage({viewport:{width:1350,height:1020},acceptDownloads:true,reducedMotion:'reduce'})
  page.setDefaultTimeout(9000)
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{
   if(r.method()!=='GET'||(/^https?:/.test(r.url())&&new URL(r.url()).origin!==new URL(base).origin)){
    errors.push('Unexpected network request '+r.url())
   }
  })
  await page.goto(base.split('#')[0]+'#reviews/prepare/schur-projector')
  await page.waitForSelector('#sourcePack')
  await page.evaluate(()=>bindSourcePack())
  assert.equal(await page.locator('#sourcePack').count(),1)
  assert.equal(await page.isDisabled('#sourceZip'),true)
  assert.equal(await page.inputValue('#templateCode'),'schur-projector')
  assert.equal(await page.isVisible('#componentBindings'),false)
  const enter=async(id,v)=>page.fill('#'+id+'Code',v)
  for(const [key,value] of Object.entries({owner:'guest',new:'browser-test-rs',rights:'Test fixture',
   title:'CPU 求解器',summary:'数值核验\n测试本地打包，禁止执行。'}))await enter(key,value)
  const summary='#recipe button[type=submit]'
  await page.click(summary)
  assert.match(await page.locator('#recipeCode').innerText(),/contributions.py init browser-test-rs/)
  await page.keyboard.press('Escape')
  const source=file('solver.rs','// 中文输入保留原字节\r\nfn main() {}\n')
  await page.setInputFiles('#zipSources',source)
  assert.equal(await page.isDisabled('#sourceZip'),false)
  const verify=async(selector,key)=>{
   const [download]=await Promise.all([page.waitForEvent('download'),page.click(selector)])
   const target=await download.path()
   key??=download.suggestedFilename().slice(0,-4)
   assert.equal(download.suggestedFilename(),key+'.zip')
   const bytes=fs.readFileSync(target)
   assert.equal(bytes.readUInt32LE(0),0x04034b50)
   const output=JSON.parse(cli(['tools/contributions.py','verify',target]))
   assert.equal(output.codeExecuted,false)
   assert.equal(output.scientificAdmissions,0)
   const manifest=JSON.parse(cli(['-c',[
    'import json,sys,zipfile',
    'z=zipfile.ZipFile(sys.argv[1])',
    'assert not z.testzip()',
    "print(z.read('contributions/'+sys.argv[2]+'/manifest.json').decode())"
   ].join('\n'),target,key]))
   assert.equal(manifest.id,key)
   await download.delete()
   return {manifest,bytes,output}
  }
  const first=await verify('#sourceZip','browser-test-rs')
  assert.equal(first.manifest.kind,'component')
  assert.equal(first.manifest.source[0].sha256,sha(source.buffer))
  assert.equal(first.manifest.source[0].language,'Rust')
  assert.equal(first.manifest.parents[0].id,'schur-projector')
  assert.match(await page.locator('#verifyCode').innerText(),/verify browser-test-rs.zip/)
  assert.match(await page.locator('dialog[open] a[href*="compare"]').getAttribute('href'),/guest:contribution\/browser-test-rs/)
  await page.keyboard.press('Escape')
  const repeated=await verify('#sourceZip','browser-test-rs')
  assert.deepEqual(repeated.bytes,first.bytes)
  await page.keyboard.press('Escape')
  await page.click('#zipClear')
  await page.selectOption('#templateCode','feff-fsr')
  const responsePort='[data-bindstage="response"]'
  assert.equal(await page.inputValue(responsePort),'')
  await page.selectOption(responsePort,'schur-projector')
  assert.match(await page.innerText('#bindingStatus'),/1 个节点/)
  const rejectedChoices=await page.evaluate(()=>{
   const driver=entryById('feff-fsr'),node=driver.details.graph.find(t=>t.id==='response')
   const fixture=structuredClone(entryById('schur-projector'))
   const check=change=>{const c=structuredClone(fixture);change(c);return sourceComponentMatches(c,node,driver)}
   return [check(c=>c.contract.inputs.reverse()),check(c=>c.details.stage='other'),
    check(c=>c.contract.inputs[0].unit='bad'),check(c=>c.contract.outputs[0].shape='bad'),
    check(c=>c.tags.systems=['FeO']),check(c=>c.contract.conditions.edge='L'),
    check(c=>c.tags.observable='other'),check(c=>c.kind='implementation')]
  })
  assert.deepEqual(rejectedChoices,[true,false,false,false,false,false,false,false])
  await enter('build','Build and link this test fixture only.')
  await enter('new','browser-mixed')
  await enter('agent',"Codex's transport test")
  const driver=file('driver.c','// C driver\n'), solver=file('response.f90','! Fortran test fixture\n')
  await page.setInputFiles('#zipSources',[driver,solver])
  assert.equal(await page.locator('.packRow').count(),2)
  await page.click('[data-entry="1"]')
  assert.equal(await page.inputValue('#fileCode'),'response.f90')
  await enter('lang','Fortran 2008')
  await page.fill('#srcLang0','C99')
  await enter('summary','保持节点输入、输出不变。')
  await page.click(summary)
  const recipe=await page.locator('#recipeCode').innerText()
  assert.match(recipe,/--source 'response.f90'.*--language 'Fortran 2008'.*--source 'driver.c' --language 'C99'/)
  assert.match(recipe,/--agent 'Codex/)
  assert.match(recipe,/--bind 'response=schur-projector'/)
  await page.keyboard.press('Escape')
  const mixed=await verify('#sourceZip','browser-mixed')
  assert.equal(mixed.manifest.kind,'implementation')
  assert.deepEqual(mixed.manifest.parents,[])
  assert.equal(mixed.manifest.details.architecture.id,'feff-fsr')
  const pin=await page.evaluate(()=>({id:'schur-projector',sha256:entryById('schur-projector').sha256}))
  assert.deepEqual(mixed.manifest.details.bindings,{response:pin})
  assert.equal(mixed.manifest.details.entry,'contributions/browser-mixed/src/response.f90')
  assert.deepEqual(mixed.manifest.source.map(s=>s.language),['Fortran 2008','C99'])
  assert.deepEqual(mixed.manifest.source.map(s=>s.sha256),[sha(solver.buffer),sha(driver.buffer)])
  assert.equal(mixed.manifest.agent,"Codex's transport test")
  // Parse the suggested command as data. Only call our own CLI, never execute shell snippets.
  const init=recipe.split('\n').find(line=>line.startsWith('python3 -B tools/contributions.py init '))
  const args=JSON.parse(cli(['-c','import json,shlex,sys;print(json.dumps(shlex.split(sys.argv[1])))',init]))
  assert.deepEqual(args.slice(0,5),['python3','-B','tools/contributions.py','init','browser-mixed'])
  const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'ofp-pack-'))
  try{
   for(const input of [solver,driver])fs.writeFileSync(path.join(tmp,input.name),input.buffer)
   const workspace=args.slice(2).map((arg,i,list)=>list[i-1]==='--source'?path.join(tmp,arg):arg)
   cli([...workspace,'--out',path.join(tmp,'contributions')])
   const local=JSON.parse(fs.readFileSync(path.join(tmp,'contributions/browser-mixed/manifest.json'),'utf8'))
   assert.deepEqual(mixed.manifest,local)
  }finally{fs.rmSync(tmp,{recursive:true,force:true})}
  await page.keyboard.press('Escape')
  await page.selectOption('#templateCode','schur-fsr')
  assert.equal(await page.inputValue(responsePort),'')
  await enter('new','browser-derived')
  const derived=await verify('#sourceZip','browser-derived')
  assert.equal(derived.manifest.parents[0].id,'schur-fsr')
  assert.equal(derived.manifest.details.architecture.id,'feff-fsr')
  assert.deepEqual(derived.manifest.details.bindings,{})
  await page.keyboard.press('Escape')
  await page.selectOption(responsePort,'schur-projector')
  await enter('new','browser-bound-derived')
  const bound=await verify('#sourceZip','browser-bound-derived')
  assert.deepEqual(bound.manifest.details.bindings,{response:pin})
  assert.equal(bound.manifest.parents[0].id,'schur-fsr')
  await page.keyboard.press('Escape')
  await page.selectOption('#templateCode','schur-projector')
  assert.equal(await page.isVisible('#componentBindings'),false)
  await page.selectOption('#templateCode','schur-fsr')
  assert.equal(await page.inputValue(responsePort),'')
  await page.setViewportSize({width:372,height:850})
  assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  if(process.env.SHOTS)await page.screenshot({path:path.join(process.env.SHOTS,'pack-mobile.png'),fullPage:true})
  await page.setInputFiles('#zipSources',file('DRIVER.c','// conflict'))
  assert.match(await page.locator('#recipeError').innerText(),/同名/)
  assert.equal(await page.locator('.packRow').count(),2)
  assert.match(await page.innerText('#sourceNotice'),/\d+ B/)
  await page.click('#zipClear')
  for(const bad of [file('.private','private'),file('oversize.dat',Buffer.alloc(2000001)),file('blank','')]){
   await page.setInputFiles('#zipSources',bad)
   assert.ok((await page.locator('#recipeError').textContent()).length)
   assert.equal(await page.isDisabled('#sourceZip'),true)
  }
  for(const bad of [file('empty.c','  '),file('bad.c',Buffer.from([0,5,8])),file('bad.c',Buffer.from([254,255]))]){
   await page.setInputFiles('#zipSources',bad)
   await page.click('#sourceZip')
   await page.waitForFunction(()=>/UTF-8|二进制|空白/.test(document.querySelector('#recipeError').textContent))
   await page.click('#zipClear')
  }
  const harmless=file('safe.js','window.shouldNeverExecute=true;')
  await page.setInputFiles('#zipSources',harmless)
  await enter('new','schur-fsr')
  await page.click('#sourceZip')
  assert.match(await page.locator('#recipeError').textContent(),/新/)
  await enter('new','browser-js')
  await verify('#sourceZip','browser-js')
  assert.equal(await page.evaluate(()=>window.shouldNeverExecute),undefined)
  assert.equal(await page.evaluate(()=>JSON.stringify(localStorage).includes('shouldNeverExecute')),false)
  await page.keyboard.press('Escape')
  const rejected=await page.evaluate(async manifest=>{
   const source=manifest.source[0], wrong=new TextEncoder().encode('wrong')
   const absent=async fn=>{try{await fn();return false}catch{return true}}
   const test=(m,f)=>absent(()=>saveContributionZip(m,f,{download:false}))
   return await Promise.all([
    test(manifest,{}),
    test(manifest,{[source.path]:wrong}),
    test(manifest,{'unexpected.js':wrong}),
    test({...manifest,id:'../invalid'},{[source.path]:wrong}),
    test({...manifest,source:[{...source,path:'contributions/browser-test-rs/src/../entry.rs'}]},{}),
    test({...manifest,source:[source,source]},{[source.path]:wrong})
   ])
  },first.manifest)
  assert.ok(rejected.every(Boolean))

  // Replay the archived measurements only to check transport. No submission is written or sent.
  await page.setViewportSize({width:1350,height:1020})
  await page.click('a[href="#reviews/measure"]')
  await page.waitForSelector('#takeImpl')
  await page.selectOption('#takeTask','xas-window')
  await page.selectOption('#takeImpl','schur-fsr')
  assert.match(page.url(),/#reviews\/measure\/xas-window\/schur-fsr$/)
  const [blank]=await Promise.all([page.waitForEvent('download'),page.click('#blankTemplate')])
  assert.equal(blank.suggestedFilename(),'predictions.json')
  const template=JSON.parse(fs.readFileSync(await blank.path(),'utf8'))
  await blank.delete()
  assert.deepEqual(template,JSON.parse(cli(['tools/contributions.py','template','--task','xas-window','--implementation','schur-fsr'])))
  const fixture=await page.evaluate(data=>{
   const run=DB.branches.records.find(t=>t.id==='branch-513c06266070bd148d6f').runs.find(t=>t.role==='ab')
   data.environment={platform:'test',hardware:'archived',threads:1,batch:'transport only'}
   for(const [i,round] of data.trials.entries())for(const [s,c] of Object.entries(round)){
    const {mu,trials}=run.stats[s]
    Object.assign(c,{values:mu,seconds:trials[i].seconds,memoryMiB:trials[i].memoryMiB})
   }
   return {data,expected:DB.contributions.results.find(r=>r.id==='schur-check').metrics}
  },template)
  const upload=async data=>page.setInputFiles('#scoresFile',file('predictions.json',JSON.stringify(data)))
  const invalid=async(data,pattern)=>{
   await upload(data)
   await page.waitForFunction(()=>document.querySelector('#returnError').textContent.length>0)
   assert.match(await page.innerText('#returnError'),pattern)
   assert.equal(await page.isDisabled('#resultZip'),true)
   assert.equal(await page.innerText('#measured'),'')
  }
  await invalid(template,/硬件/)
  const changed=structuredClone(fixture.data)
  changed.trials[0].FeO.values[1]+=0.5
  await invalid(changed,/归一/)
  await upload(fixture.data)
  await page.waitForSelector('#resultZip:enabled')
  await page.selectOption('#takeImpl','blas-fsr')
  assert.equal(await page.isDisabled('#resultZip'),true)
  await invalid(fixture.data,/版本/)
  await page.selectOption('#takeImpl','schur-fsr')
  await upload(fixture.data)
  await page.waitForSelector('#resultZip:enabled')
  const preview=(await page.locator('#measured b').allInnerTexts()).map(t=>parseFloat(t))
  assert.ok(Math.abs(preview[0]-fixture.expected.mae)<1e-6)
  assert.ok(Math.abs(preview[1]-fixture.expected.seconds)<1e-3)
  for(const [id,value] of Object.entries({returnedId:'browser-measured',returnName:'guest',returnAgent:'Transport-test',
   returnTitle:'浏览器传输核对',returnNotes:'仅复用历史测量，禁止公开投稿。',returnRights:'Test fixture'}))await page.fill('#'+id,value)
  await page.selectOption('#pickResultBase','blas-check')
  const result=await verify('#resultZip','browser-measured')
  assert.equal(result.manifest.kind,'result')
  assert.deepEqual(result.manifest.details.task,template.task)
  assert.deepEqual(result.manifest.details.implementation,template.implementation)
  assert.equal(result.manifest.details.evidence.sha256,sha(Buffer.from(JSON.stringify(fixture.data))))
  assert.equal(result.manifest.details.baseline.id,'blas-check')
  assert.equal(result.manifest.agent,'Transport-test')
  assert.ok(result.output.replayed.includes('browser-measured'))
  assert.match(await page.innerText('#verifyCode'),/verify browser-measured.zip/)
  await page.keyboard.press('Escape')

  // A review from a listed contributor must fail before any file is downloaded.
  await page.goto(base.split('#')[0]+'#reviews/item/schur-check')
  await page.click('#reviewAction')
  await page.fill('#witness','XiARuiZhan')
  await page.fill('#rationale','仅检验浏览器证据传输，没有独立复算。')
  await page.fill('#wRights','Test fixture')
  const evidence=file('replication.json',JSON.stringify({scope:'test only',note:'transport check'}))
  await page.setInputFiles('#wFile',evidence)
  const attest='#attest button[type=submit]'
  await page.click(attest)
  assert.match(await page.innerText('#wError'),/利益冲突/)
  await page.fill('#witness','guest')
  await page.setInputFiles('#wFile',file('empty.json','{}'))
  await page.click(attest)
  await page.waitForFunction(()=>/空证据/.test(document.querySelector('#wError').textContent))
  await page.setInputFiles('#wFile',evidence)
  const review=await verify(attest)
  assert.match(review.manifest.id,/^review-schur-check-[a-z0-9]+$/)
  assert.equal(review.manifest.kind,'review')
  assert.equal(review.manifest.author,'guest')
  assert.equal(review.manifest.details.role,'reproduction')
  assert.equal(review.manifest.details.verdict,'inconclusive')
  assert.equal(review.manifest.details.attestation,null)
  assert.equal(review.manifest.details.evidence.sha256,sha(evidence.buffer))
  assert.equal(review.manifest.details.result.id,'schur-check')
  assert.ok((await page.innerText('#verifyCode')).includes('verify '+review.manifest.id+'.zip'))
  assert.deepEqual(errors,[])
  console.log('Browser and CLI agree on source bundles, version pins, measurement replay, conflict checks and independent review packages.')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
