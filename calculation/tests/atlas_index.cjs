'use strict'
// Compare the browser and the Python API on the same packaged shards without
// opening the user's private server, data files or any remote origin.
const assert = require('node:assert/strict')
const fs = require('node:fs')
const http = require('node:http')
const path = require('node:path')
const os = require('node:os')
const {execFileSync} = require('node:child_process')
const {pathToFileURL} = require('node:url')
const {chromium} = require('playwright-core')
const root = path.resolve(__dirname, '..')
const cases = [
  {limit:5}, {formula:'FeO'}, {formula:'Fe₂O₃'}, {q:'CO',limit:3}, {q:'not-a-material'},
  {kind:'both', element:'Fe,O', sort:'simulation', limit:10},
  {kind:'unknown'}, {sort:'pairs',kind:'pairs',offset:6,limit:2}, {kind:'variants',q:'Ni'},
  {kind:'confirmed',absorber:'Fe'}, {edge:'L2,3',absorber:'co'}, {q:'Cu',sort:'formula'},
  {kind:'experiment',element:'Fe',offset:2,limit:7}, {kind:'review'},
  {kind:'metadata',q:'Fe'}, {kind:'mp',q:'FeO'},{q:'·4H2O'}
]
;(async () => {
  const folder = fs.mkdtempSync(path.join(os.tmpdir(),'ofp-index-'))
  const files = new Map()
  const server = http.createServer((req,res) => {
    if (!files.has(req.url)) {res.writeHead(404);res.end();return}
    res.setHeader('Content-Type',req.url.endsWith('.js') ? 'application/javascript' : 'text/html')
    res.end(files.get(req.url))
  })
  let browser
  try {
    const data = JSON.parse(execFileSync(process.env.PYTHON || 'python3',
      ['-c','import atlas_index as a, json, sys; print(json.dumps([a.query(q) for q in json.load(sys.stdin)]))'],
      {cwd:path.join(root,'tools'), input:JSON.stringify(cases),maxBuffer:4*1024*1024}))
    const meta = fs.readFileSync(path.join(root,'catalog/index/manifest.json'),'utf8')
    files.set('/index.html',Buffer.from('<!doctype html><meta charset="utf-8"><script>const DB={index:'+meta+'}</script><script src="index-data.js"></script>'))
    files.set('/index-data.js',fs.readFileSync(path.join(root,'tools/index-data.js')))
    for (const {name} of JSON.parse(meta).files)
      files.set('/index/'+name,fs.readFileSync(path.join(root,'catalog/index',name)))
    fs.mkdirSync(path.join(folder,'index'))
    for (const [name,raw] of files) fs.writeFileSync(path.join(folder,name),raw)
    await new Promise(resolve => server.listen(0,'127.0.0.1',resolve))
    browser = await chromium.launch({channel:'chrome',headless:true})
    for (const url of [pathToFileURL(path.join(folder,'index.html')).href,
      'http://127.0.0.1:'+server.address().port+'/index.html']) {
      const page = await browser.newPage()
      const errors = [], requests = []
      page.on('pageerror',e=>errors.push(e.message))
      page.on('request',r=>{if (/index-\d+\.js$/.test(r.url())) requests.push(r.url())})
      await page.goto(url)
      const first = await page.evaluate(q=>atlasQuery(q),cases[0])
      assert.deepStrictEqual(first,data[0])
      assert.equal(requests.length,1)
      const answer = await page.evaluate(inputs=>Promise.all(inputs.map(q=>atlasQuery(q))),cases)
      answer.forEach((row,i)=>assert.deepStrictEqual(row,data[i],JSON.stringify(cases[i])))
      assert.equal(requests.length,JSON.parse(meta).files.length)
      assert.deepStrictEqual(errors,[])
      await page.close()
      console.log(url.split(':')[0], cases.length,'query cases matched')
    }
  } finally {
    if (browser) await browser.close()
    if (server.listening) server.close()
    fs.rmSync(folder,{recursive:true,force:true})
  }
})().catch(error => {console.error(error); process.exitCode=1})
