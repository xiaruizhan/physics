// Check retired bookmarks without contacting the network or loading old assets.
const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const {pathToFileURL} = require('node:url')
const {chromium} = require('playwright-core')
const root = path.resolve(__dirname, '..')
const notice = path.join(root, 'notice', 'index.html')
const local = path.join(root, 'dist', 'calculation', 'index.html')
assert.deepEqual(fs.readFileSync(notice), fs.readFileSync(local))
const url = pathToFileURL(local).href
;(async () => {
  const browser = await chromium.launch({channel:'chrome', headless:true})
  try {
    const page = await browser.newPage()
    const unexpected = []
    page.on('request', request => {
      if (request.url().split('#')[0] !== url) unexpected.push(request.url())
    })
    for (const route of ['', '#overview', '#lab', '#front', '#reviews/measure']) {
      await page.goto(url + route)
      assert.equal(await page.locator('script,iframe,form,style,link,svg,img').count(),0)
      assert.equal(await page.locator('body').innerText(),'网站重新设计中。GitHub')
      assert.equal(await page.locator('a').getAttribute('href'),
        'https://github.com/xiaruizhan/physics/tree/main/calculation')
    }
    assert.deepEqual(unexpected, [])
    console.log('Retired bookmarks resolve to the notice alone.')
  } finally {
    await browser.close()
  }
})().catch(error => {console.error(error);process.exitCode=1})
