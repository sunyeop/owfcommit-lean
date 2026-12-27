// Run from lean/ after render_map.py and check_routes.py. No network is needed.
// Playwright Core can be installed under .lake/map-html or with the script.
// Use a local installation of Chrome, or pass CHROME_PATH for Chromium.
'use strict'
const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const {pathToFileURL} = require('node:url')
const {createHash} = require('node:crypto')
const resolve = id => require.resolve(id, {paths: [path.resolve('.lake/map-html'), __dirname]})
const {chromium} = require(resolve('playwright-core'))
const input = path.resolve(__dirname, '../ProofMap.ko.html')

function exercise() {
  const element = selector => document.querySelector(selector)
  const all = selector => [...document.querySelectorAll(selector)]
  const links = all('article a[data-ref]')
  const {refs, files, trail, downloads} = JSON.parse(element('#data').textContent)
  const seen = new Set()
  const summary = {cited_sections: 0, source_lines: 0, paths: 0, choices: 0, steps: 0, excerpts: 0}
  let index = -1
  function check(value, label) {
    if (!value) throw Error('Citation ' + index + ' failed at ' + label)
  }
  check(refs.length === links.length && refs.length > 0, 'anchor count')
  function checkDownload(link, filename, expected) {
    const prefix = 'data:text/plain;charset=utf-8,'
    check(link.download === filename && link.href.startsWith(prefix), 'download URL')
    check(decodeURIComponent(link.href.slice(prefix.length)) === expected, 'download contents')
  }
  const sources = all('a[download="ProofMap.ko.md"]')
  check(sources.length === 2, 'map downloads')
  for (const source of sources) checkDownload(source, source.download, downloads[source.download])
  for (const [key, text] of Object.entries(downloads)) {
    const filename = key.split('/').at(-1)
    checkDownload(element('a[download="'+filename+'"]'), filename, text)
  }
  for (const [i, ref] of refs.entries()) {
    index = i
    const file = files[ref.file]
    const source = file.text.split('\n')
    if (source.at(-1) === '') source.pop()
    links[i].click()
    const pane = element('dialog[open] .pane[data-type="' + file.type + '"]')
    check(pane?.querySelector('.file-head select').value === String(i), 'file selection')
    const root = 'https://github.com/sunyeop/owfcommit-lean/blob/lean-v3/'
    const sourceURL = new URL(ref.file, root + 'docs/ProofMap.ko.md')
    const anchor = ref.all ? '' : '#L' + ref.from + '-L' + ref.to
    check(root + file.path === sourceURL.href, 'embedded source path')
    const direct = pane.querySelector('.file-actions a')
    if (file.type === 'paper') checkDownload(direct, file.path.split('/').at(-1), file.text)
    else check(direct.href === sourceURL.href + anchor, 'GitHub source link')
    const rows = pane.querySelectorAll(ref.all ? '.source-line' : '.selected-line')
    const start = ref.all ? 1 : ref.from
    check(rows.length === (ref.all ? source.length : ref.to - start + 1), 'line range')
    rows.forEach((row, j) => {
      check(row.querySelector('i').textContent === String(start + j), 'line number')
      check(row.querySelector('span').textContent === (source[start + j - 1] || ' '), 'source')
    })
    summary.source_lines += rows.length
    summary.cited_sections++
    const toggle = pane.querySelector('.routes')
    check(toggle.hidden === !ref.routes?.length, 'path availability')
    if (ref.routes?.length) {
      summary.paths++
      toggle.click()
      const select = pane.querySelector('.route-view select')
      check(select?.options.length === ref.routes.length, 'choice count')
      for (const [j, [, , target]] of ref.routes.entries()) {
        select.selectedIndex = j
        select.dispatchEvent(new Event('change'))
        check(select.value === String(target), 'target')
        const steps = [...pane.querySelectorAll('.route-item')].reverse()
        let k = target
        for (const item of steps) {
          const [parent, name, mod, first, last] = trail.nodes[k]
          check(item.querySelector('.step-name').textContent === name, 'step name')
          const details = item.querySelector('details')
          check(Boolean(details) === Boolean(mod), 'step location')
          if (details && !seen.has(k)) {
            details.open = true
            details.dispatchEvent(new Event('toggle'))
            const text = details.querySelector('pre').textContent
            check(text.trim() && text.split('\n').length === last - first + 1, 'excerpt')
            summary.excerpts++
          }
          seen.add(k)
          k = parent
        }
        check(k === -1, 'root')
        summary.steps += steps.length
        summary.choices++
      }
      toggle.click()
      check(!pane.querySelector('.route-view') && !pane.querySelector('.codebox').hidden, 'return')
    }
    element('#close').click()
    check(!element('dialog[open]'), 'dismiss')
  }
  check(summary.paths > 0 && seen.size === trail.nodes.length, 'coverage')
  return {...summary, nodes: seen.size}
}

async function run() {
  const launcher = process.env.CHROME_PATH ? {executablePath: process.env.CHROME_PATH} : {channel: 'chrome'}
  const browser = await chromium.launch({...launcher, headless: true, args: ['--disable-background-networking']})
  try {
    const results = {
      html_sha256: createHash('sha256').update(fs.readFileSync(input)).digest('hex'),
      browser: browser.version(), playwright_core: require(resolve('playwright-core/package.json')).version,
      viewports: []
    }
    const errors = []
    for (const [width, height] of [[1440, 960], [390, 840]]) {
      const page = await browser.newPage({viewport: {width, height}, offline: true})
      page.on('pageerror', e => errors.push(String(e)))
      page.on('console', msg => { if (msg.type() === 'error') errors.push(msg.text()) })
      page.on('request', r => { if (!r.url().startsWith('file:')) errors.push(r.url()) })
      page.setDefaultTimeout(60000)
      await page.goto(pathToFileURL(input).href)
      assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
      assert.equal(await page.locator('a[href^="#"]').evaluateAll(elements =>
        elements.filter(a => !document.getElementById(a.hash.slice(1))).length), 0)
      const summary = await page.evaluate(exercise)
      await page.keyboard.press('/')
      await page.keyboard.type('commitments_and_zk')
      await page.keyboard.press('Enter')
      await page.locator('article .flash').first().waitFor()
      await page.locator('article a[href*="FixedExecution.lean#L36"]').first().click()
      const pane = page.locator('.pane[data-type="lean"]')
      await pane.locator('.routes').click()
      const first = pane.locator('.route-item').first()
      assert.equal(await first.locator('summary').textContent(), 'Theorems.commitments_and_zk')
      await first.locator('summary').click()
      await page.waitForFunction(() => document.querySelector('details[open] pre')?.textContent.trim())
      await page.keyboard.press('ArrowRight')
      await page.keyboard.press('ArrowLeft')
      await page.keyboard.press('Escape')
      await page.locator('dialog[open]').waitFor({state: 'detached'})
      assert.deepEqual(errors, [])
      results.viewports.push({width, height, ...summary})
      await page.close()
    }
    console.log(JSON.stringify(results, null, 2))
  } finally {
    await browser.close()
  }
}

run().catch(error => { console.error(error); process.exitCode = 1 })
