(() => {
  'use strict'
  const one = (s, p=document) => p.querySelector(s)
  const many = (s, p=document) => Array.from(p.querySelectorAll(s))
  const make = (name, cls='', text='') => {
    const element = document.createElement(name)
    if (cls) element.className = cls
    if (text) element.textContent = text
    return element
  }
  const textOf = element => {
    const copy = element.cloneNode(true)
    for (const math of many('math', copy)) {
      math.replaceWith(document.createTextNode(' ' + one('annotation', math).textContent + ' '))
    }
    return copy.textContent.replace(/\s+/g,' ').trim()
  }
  const toggler = one('#contents'), side = one('#side')
  function showNav(on) {
    toggler.setAttribute('aria-expanded', String(on))
    side.classList.toggle('open', on)
  }
  toggler.onclick = () => showNav(!side.classList.contains('open'))
  const nav = many('nav a').map(link => [link,one(link.hash)])
  let selected = null
  function reading() {
    let next = nav[0][0]
    for (const [link, title] of nav) {
      if (title.getBoundingClientRect().top < 128) next = link
    }
    if (next === selected) return
    if (selected) selected.removeAttribute('aria-current')
    next.setAttribute('aria-current','location')
    selected = next
  }
  window.addEventListener('scroll', reading, {passive:true})
  window.addEventListener('resize', reading)
  reading()
  side.addEventListener('click', e => { if (e.target.closest('a')) showNav(false) })

  const query = one('#search'), list = one('#hits'), entries = one('#entries')
  const normalize = t => t.normalize('NFC').toLocaleLowerCase()
  let title = '', highlighted = null, timer = null
  const items = []
  for (const el of many('article h1,article h2,article h3,article p,article li,article tbody tr,article pre')) {
    if (el.matches('h1,h2,h3')) title = textOf(el)
    if (el.matches('li:has(p)')) continue
    const body = textOf(el)
    const files = many('a[data-ref]',el).map(link => link.title.split('/').pop()).join(' ')
    const full = body + ' ' + files
    items.push({el, full, title, find:normalize(full)})
  }
  function hideSearch() {
    list.hidden = true
    query.setAttribute('aria-expanded','false')
  }
  function visit(el) {
    hideSearch()
    query.blur()
    if (highlighted) highlighted.classList.remove('flash')
    highlighted = el
    clearTimeout(timer)
    el.scrollIntoView({block:'center',inline:'nearest'})
    el.classList.add('flash')
    timer = setTimeout(() => el.classList.remove('flash'), 3200)
  }
  function search() {
    const q = normalize(query.value.trim())
    if (!q) return hideSearch()
    showNav(false)
    list.hidden = false
    entries.replaceChildren()
    query.setAttribute('aria-expanded','true')
    const found = items.filter(v => v.find.includes(q))
    one('#count').textContent = found.length ? found.length + '곳에서 찾았습니다' : '일치하는 본문이나 정리 이름이 없습니다.'
    for (const item of found) {
      const start = item.find.indexOf(q)
      const end = start + q.length
      const result = make('button')
      result.append(make('small','',item.title),
        (start > 36 ? '…' : '') + item.full.slice(Math.max(0,start-36),start),
        make('mark','',item.full.slice(start,end)),item.full.slice(end,end+68),
        end + 68 < item.full.length ? '…' : '')
      result.onclick = () => visit(item.el)
      entries.append(result)
    }
    entries.scrollTop = 0
  }
  query.addEventListener('input',search)
  query.addEventListener('focus',search)
  query.addEventListener('keydown', e => {
    if (e.key === 'ArrowDown' || e.key === 'Enter') {
      e.preventDefault()
      const first = one('button',entries)
      if (first && !list.hidden) e.key === 'Enter' ? first.click() : first.focus()
      else search()
    }
  })
  entries.addEventListener('keydown',e => {
    if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
      e.preventDefault()
      const node = e.key === 'ArrowDown' ? e.target.nextElementSibling : (e.target.previousElementSibling || query)
      if (node) node.focus()
    }
  })
  document.addEventListener('click',e => {
    if (!e.target.closest('#lookup')) hideSearch()
    if (!e.target.closest('#side,#contents')) showNav(false)
  })

  const {files,refs,trail,downloads} = JSON.parse(one('#data').textContent)
  const download = (anchor, path, text) => {
    anchor.download = path.split('/').at(-1)
    anchor.title = anchor.download+' 내려받기'
    anchor.href = 'data:text/plain;charset=utf-8,'+encodeURIComponent(text)
  }
  for (const a of many('a[download],article a[href$=".md"]')) {
    const path = a.download || a.getAttribute('href')
    if (Object.hasOwn(downloads,path)) download(a,path,downloads[path])
  }
  const links = many('article a[data-ref]')
  const reader = one('#reader'), panes = one('#panes')
  const groups = []
  refs.forEach((ref,i) => {
    ref.id = i
    ref.kind = files[ref.file].type
    if (!groups[ref.group]) groups[ref.group] = []
    groups[ref.group].push(ref)
  })
  let current = 0
  const names = {paper:'원고',lean:'Lean',python:'Python'}
  const byModule = new Map(Object.values(files)
    .filter(f => /^lean\/OwfCommit(?:\/[^/]+)*\.lean$/.test(f.path))
    .map(f => [f.path.slice(5,-5).replaceAll("/", "."),f]))
  function routeView(ref) {
    const view = make('div','route-view')
    view.tabIndex = 0
    const hint = make('p','route-hint',
      '본문 참조를 따라갑니다. 화살표가 있는 이름을 누르면 원문이 펼쳐집니다.')
    const choice = make('select')
    choice.setAttribute('aria-label','경로를 확인할 선언')
    const target = links[ref.id].textContent
    let best = -1
    for(const [line,proof,id] of ref.routes) {
      const name = trail.nodes[id][1]
      const title = line+'행 · '+(proof?'정리':'선언')+' · '+name.split('.').slice(-2).join('.')
      const opt = make('option','',title)
      opt.value = id
      opt.title = name
      choice.append(opt)
      const short = name.split('.').pop()
      const score = (target.includes(name)?2000:target.includes(short)?200+short.length:0)+(proof?1:0)
      if(score>best) { best=score; choice.value=id }
    }
    const items = make('ol','route-steps')
    const meta = make('p','route-meta')
    function path() {
      const steps = []
      for(let i=Number(choice.value);i>=0;i=trail.nodes[i][0]) steps.unshift(trail.nodes[i])
      const buffer = document.createDocumentFragment()
      steps.forEach(([,name,mod,start,end]) => {
        const item=make('li','route-item')
        if(!mod) {
          item.append(make('div','step-name',name))
          item.title='이 선언에는 고유한 원문 구간을 연결할 수 없습니다.'
        } else {
          const disclosure=make('details')
          const title=make('summary','step-name')
          const parts=name.split('.')
          parts.forEach((part,index)=>{
            if(index) title.append('.',document.createElement('wbr'))
            title.append(part)
          })
          const excerpt=make('pre')
          excerpt.tabIndex=0
          disclosure.append(title,make('small','',mod.replaceAll('.', '/')+'.lean · '+start+'–'+end),excerpt)
          disclosure.ontoggle=()=>{
            if(!disclosure.open||excerpt.textContent) return
            const data=byModule.get(mod)
            excerpt.textContent=data ? data.text.split('\n').slice(start-1,end).join('\n') :
              trail.excerpts[mod+':'+start+'-'+end]
          }
          item.append(disclosure)
        }
        buffer.append(item)
      })
      items.replaceChildren(buffer)
      meta.textContent='경로에 포함된 선언 '+steps.length+'개 · 이 구간에서 선택 가능한 선언 '+ref.routes.length+'개'
      view.scrollTop=0
    }
    choice.onchange=path
    view.append(choice,hint,items,meta)
    path()
    return view
  }

  function pane(type, rows, target) {
    const section = make('section','pane')
    section.dataset.type = type
    const header = make('div','file-head')
    const select = make('select')
    select.setAttribute('aria-label', names[type] + ' 파일과 줄 선택')
    header.append(make('span','swatch '+type,names[type]),select)
    const actions = make('div','file-actions')
    const full = make('button'), direct = make('a','','GitHub에서 열기 ↗')
    direct.target = '_blank'
    direct.rel = 'noopener'
    const pathButton = make('button','routes','증명 경로')
    pathButton.title = '이 구간의 Lean 선언까지 이어지는 본문 참조 보기'
    actions.append(full,pathButton,direct)
    const code = make('div','codebox')
    code.tabIndex = 0
    section.append(header,actions,code)
    for (const ref of rows) {
      const range = ref.all ? '' : ' · '+ref.from+'–'+ref.to
      const label = ref.file.split('/').slice(type==='lean'?-2:-1).join('/')
      const opt = make('option','',label+range)
      opt.title = files[ref.file].path
      opt.value = ref.id
      select.append(opt)
    }
    select.value = (rows.find(ref=>ref.id===target) || rows[0]).id
    let expanded = false, exploring = false
    function draw() {
      const ref = refs[Number(select.value)]
      const data = files[ref.file]
      pathButton.hidden = !ref.routes?.length
      pathButton.setAttribute('aria-pressed',String(exploring))
      pathButton.textContent = exploring?'원문 보기':'증명 경로'
      pathButton.title = exploring?'인용한 소스로 돌아가기':'이 구간의 Lean 선언까지 이어지는 본문 참조 보기'
      const lastView=section.querySelector('.route-view')
      if(lastView) lastView.remove()
      code.hidden = exploring
      if(exploring) {
        section.append(routeView(ref))
        full.disabled = true
        return
      }
      const lines = data.text.split('\n')
      if (lines[lines.length-1] === '') lines.pop()
      const first = expanded || ref.all ? 1 : Math.max(1,ref.from-4)
      const last = expanded || ref.all ? lines.length : Math.min(ref.to+4,lines.length)
      code.setAttribute('aria-label',data.path)
      select.title = data.path
      if (type === 'paper') {
        direct.textContent = 'TeX 내려받기 ↓'
        direct.removeAttribute('target')
        download(direct,data.path,data.text)
      } else {
        direct.href = 'https://github.com/sunyeop/owfcommit-lean/blob/lean-v3/'+
          data.path+(ref.all ? '' : '#L'+ref.from+'-L'+ref.to)
        direct.title = data.path
      }
      full.textContent = expanded ? '인용 구간만 보기' : '파일 전체 보기'
      full.disabled = ref.all
      if (ref.all) full.textContent = '전체 '+lines.length+'줄'
      const buffer = document.createDocumentFragment()
      for (let n=first; n<=last; n++) {
        const picked = !ref.all && n >= ref.from && n <= ref.to
        const line = make('div',picked?'source-line selected-line':'source-line')
        const num = make('i','',String(n))
        num.setAttribute('aria-hidden','true')
        line.append(num,make('span','',lines[n-1] || ' '))
        buffer.append(line)
      }
      code.replaceChildren(buffer)
      code.scrollTop = 0
      requestAnimationFrame(() => {
        const node = one('.selected-line',code)
        if (node && reader.open && node.isConnected) {
          code.scrollTop = Math.max(0,node.getBoundingClientRect().top-code.getBoundingClientRect().top-38)
        }
      })
    }
    select.onchange = () => { exploring = false; expanded = false; draw() }
    pathButton.onclick = () => { exploring = !exploring; draw() }
    full.onclick = () => { expanded = !expanded; draw() }
    draw()
    return section
  }

  function present(id) {
    hideSearch()
    const ref = refs[id]
    current = ref.group
    const set = groups[current]
    const element = links[id].closest('tr,li,p') || links[id]
    one('#excerpt').textContent = textOf(element)
    one('#position').textContent = (current+1)+' / '+groups.length
    one('#prev').disabled = current===0
    one('#next').disabled = current===groups.length-1
    panes.replaceChildren()
    for (const t of ['paper','lean','python']) {
      const subset = set.filter(c=>c.kind===t)
      if (subset.length) panes.append(pane(t,subset,id))
    }
    if (!reader.open) reader.showModal()
    one('#excerpt').scrollTop = 0
  }
  function shift(delta) {
    const group = groups[current+delta]
    if (group) present(group[0].id)
  }
  one('#prev').onclick = () => shift(-1)
  one('#next').onclick = () => shift(1)
  one('#close').onclick = () => reader.close()
  reader.onclick = event => {
    if (event.target !== reader) return
    const rect = reader.getBoundingClientRect()
    if (event.clientX < rect.left || event.clientX > rect.right ||
        event.clientY < rect.top || event.clientY > rect.bottom) reader.close()
  }
  links.forEach((link,i) => {
    link.addEventListener('click',e => {
      if (e.ctrlKey || e.metaKey || e.shiftKey || e.altKey) return
      e.preventDefault()
      present(i)
    })
  })
  document.addEventListener('keydown',e => {
    if (reader.open) {
      if (!e.target.closest('select') && e.key === 'ArrowRight') shift(1)
      if (!e.target.closest('select') && e.key === 'ArrowLeft') shift(-1)
      return
    }
    if (e.key === '/' && e.target !== query && !e.ctrlKey && !e.metaKey && !e.altKey) {
      e.preventDefault()
      query.focus()
      query.select()
    } else if (e.key === 'Escape') {
      hideSearch()
      showNav(false)
      query.blur()
    }
  })
})()
