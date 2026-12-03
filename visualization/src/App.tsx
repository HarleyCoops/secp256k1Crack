import { useMemo, useRef, useState } from 'react'
import type { ChangeEvent, KeyboardEvent, PointerEvent, WheelEvent } from 'react'
import {
  Braces,
  Check,
  ChevronDown,
  ChevronRight,
  Clipboard,
  Download,
  FileJson,
  FileUp,
  Focus,
  GitBranch,
  Minus,
  Plus,
  Search,
  ShieldCheck,
} from 'lucide-react'
import initialCertificateText from './data/full-key-certificate.json?raw'
import './App.css'

type JsonValue = string | number | bigint | boolean | null | JsonValue[] | { [key: string]: JsonValue }
type View = 'graph' | 'stages' | 'json'

type GraphNode = {
  id: string
  key: string
  path: string
  parent: string | null
  value: JsonValue
  kind: 'object' | 'array' | 'string' | 'number' | 'boolean' | 'null'
  preview: string
  childCount: number
  depth: number
  row: number
}

type Graph = { nodes: GraphNode[]; edges: Array<[string, string]>; width: number; height: number }
type Stage = {
  prime: number
  exponent: number
  residue_u: number
  residue_v: number
  modulus_u: number
  modulus_v: number
  sqdh_calls: number
  elapsed_seconds: number
  method: string
  baby_steps: number
  giant_steps: number
}

const NODE_WIDTH = 236
const ROW_HEIGHT = 88
const DEPTH_WIDTH = 286
const numberFormat = new Intl.NumberFormat('en-US')

// JSON.parse rounds cryptographic coordinates to IEEE-754 doubles. Wrap only
// unsafe integer tokens during parsing, then restore them as exact bigints.
function parseJsonExact(text: string): JsonValue {
  let marker = '__exact_integer__'
  while (text.includes(`"${marker}"`)) marker = `_${marker}`

  let output = ''
  let inString = false
  let escaped = false
  for (let index = 0; index < text.length;) {
    const character = text[index]
    if (inString) {
      output += character
      if (escaped) escaped = false
      else if (character === '\\') escaped = true
      else if (character === '"') inString = false
      index += 1
      continue
    }
    if (character === '"') {
      inString = true
      output += character
      index += 1
      continue
    }
    if (character === '-' || (character >= '0' && character <= '9')) {
      const match = /^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/.exec(text.slice(index))
      if (match) {
        const token = match[0]
        const isInteger = !/[.eE]/.test(token)
        output += isInteger && !Number.isSafeInteger(Number(token)) ? `{"${marker}":"${token}"}` : token
        index += token.length
        continue
      }
    }
    output += character
    index += 1
  }
  return JSON.parse(output, (_key, value: unknown) => {
    if (value !== null && typeof value === 'object' && !Array.isArray(value)) {
      const entries = Object.entries(value)
      if (entries.length === 1 && entries[0][0] === marker && typeof entries[0][1] === 'string') {
        return BigInt(entries[0][1])
      }
    }
    return value
  }) as JsonValue
}

// JSON.stringify cannot serialize bigint and a string replacer would quote the
// digits. Emit those tokens directly so copy/download preserves JSON types.
function stringifyJsonExact(value: JsonValue, depth = 0): string {
  if (typeof value === 'bigint') return value.toString()
  if (value === null || typeof value !== 'object') return JSON.stringify(value)

  const indent = '  '.repeat(depth)
  const childIndent = '  '.repeat(depth + 1)
  const entries = Array.isArray(value)
    ? value.map((item) => [null, item] as const)
    : Object.entries(value)
  if (!entries.length) return Array.isArray(value) ? '[]' : '{}'

  const body = entries.map(([key, item]) => {
    const prefix = key === null ? childIndent : `${childIndent}${JSON.stringify(key)}: `
    return `${prefix}${stringifyJsonExact(item, depth + 1)}`
  }).join(',\n')
  return `${Array.isArray(value) ? '[' : '{'}\n${body}\n${indent}${Array.isArray(value) ? ']' : '}'}`
}

const initialCertificate = parseJsonExact(initialCertificateText)

function kindOf(value: JsonValue): GraphNode['kind'] {
  if (value === null) return 'null'
  if (Array.isArray(value)) return 'array'
  if (typeof value === 'bigint') return 'number'
  return typeof value as GraphNode['kind']
}

function childrenOf(value: JsonValue): Array<[string, JsonValue]> {
  if (Array.isArray(value)) return value.map((item, index) => [`[${index}]`, item])
  if (value !== null && typeof value === 'object') return Object.entries(value)
  return []
}

function previewOf(value: JsonValue, kind: GraphNode['kind']) {
  if (kind === 'array') return `${(value as JsonValue[]).length} entries`
  if (kind === 'object') return `${Object.keys(value as object).length} fields`
  if (kind === 'string') {
    const text = value as string
    return text.length > 42 ? `${text.slice(0, 39)}…` : text
  }
  return String(value)
}

function buildGraph(data: JsonValue, collapsed: Set<string>): Graph {
  const nodes: GraphNode[] = []
  const edges: Array<[string, string]> = []
  let row = 0
  let maxDepth = 0

  function walk(value: JsonValue, key: string, path: string, parent: string | null, depth: number) {
    const kind = kindOf(value)
    const children = childrenOf(value)
    const node: GraphNode = {
      id: path,
      key,
      path,
      parent,
      value,
      kind,
      preview: previewOf(value, kind),
      childCount: children.length,
      depth,
      row: row++,
    }
    nodes.push(node)
    maxDepth = Math.max(maxDepth, depth)
    if (parent) edges.push([parent, path])
    if (!collapsed.has(path)) {
      for (const [childKey, childValue] of children) {
        const childPath = Array.isArray(value) ? `${path}${childKey}` : `${path}.${childKey}`
        walk(childValue, childKey, childPath, path, depth + 1)
      }
    }
  }

  walk(data, 'certificate', '$', null, 0)
  return {
    nodes,
    edges,
    width: (maxDepth + 1) * DEPTH_WIDTH + NODE_WIDTH,
    height: Math.max(1, nodes.length) * ROW_HEIGHT + 32,
  }
}

function defaultCollapsed(data: JsonValue) {
  const paths = new Set<string>()
  if (data !== null && typeof data === 'object' && !Array.isArray(data) && Array.isArray(data.stages)) {
    data.stages.forEach((_, index) => paths.add(`$.stages[${index}]`))
  }
  if (data !== null && typeof data === 'object' && !Array.isArray(data) && Array.isArray(data.shift_attempts)) {
    data.shift_attempts.forEach((_, index) => paths.add(`$.shift_attempts[${index}]`))
  }
  return paths
}

function stagesOf(data: JsonValue): Stage[] {
  if (data === null || typeof data !== 'object' || Array.isArray(data) || !Array.isArray(data.stages)) return []
  return data.stages as Stage[]
}

function metric(data: JsonValue, key: string) {
  if (data === null || typeof data !== 'object' || Array.isArray(data)) return undefined
  return data[key]
}

export default function App() {
  const [data, setData] = useState<JsonValue>(initialCertificate as JsonValue)
  const [fileName, setFileName] = useState('full-key-certificate.json')
  const [view, setView] = useState<View>('graph')
  const [collapsed, setCollapsed] = useState<Set<string>>(() => defaultCollapsed(initialCertificate as JsonValue))
  const [selectedPath, setSelectedPath] = useState('$.verification')
  const [query, setQuery] = useState('')
  const [matchCursor, setMatchCursor] = useState(0)
  const [notice, setNotice] = useState('Certificate verified against the secp256k1 target')
  const [copied, setCopied] = useState(false)
  const [transform, setTransform] = useState({ x: 32, y: 88, scale: 0.68 })
  const viewportRef = useRef<HTMLDivElement>(null)
  const dragRef = useRef<{ x: number; y: number; tx: number; ty: number } | null>(null)

  const graph = useMemo(() => buildGraph(data, collapsed), [data, collapsed])
  const fullGraph = useMemo(() => buildGraph(data, new Set()), [data])
  const nodeMap = useMemo(() => new Map(graph.nodes.map((node) => [node.id, node])), [graph])
  const selected = fullGraph.nodes.find((node) => node.path === selectedPath) ?? fullGraph.nodes[0]
  const stages = stagesOf(data)
  const rawJson = useMemo(() => stringifyJsonExact(data), [data])
  const matches = useMemo(() => {
    const needle = query.trim().toLowerCase()
    if (!needle) return []
    return fullGraph.nodes.filter((node) => `${node.key} ${node.preview} ${node.path}`.toLowerCase().includes(needle))
  }, [fullGraph, query])

  const totalQueries = Number(metric(data, 'sqdh_calls') ?? 0)
  const elapsed = Number(metric(data, 'elapsed_seconds') ?? 0)
  const recoveredKey = String(metric(data, 'recovered_key_hex') ?? 'Not available')
  const verified = metric(data, 'status') === 'recovered'

  function flash(message: string) {
    setNotice(message)
  }

  async function copyText(text: string, message: string) {
    try {
      await navigator.clipboard.writeText(text)
      setCopied(true)
      flash(message)
      window.setTimeout(() => setCopied(false), 1200)
    } catch {
      flash('Clipboard access was unavailable')
    }
  }

  function downloadJson() {
    const url = URL.createObjectURL(new Blob([rawJson], { type: 'application/json' }))
    const anchor = document.createElement('a')
    anchor.href = url
    anchor.download = fileName.replace(/\.json$/i, '') + '.json'
    anchor.click()
    URL.revokeObjectURL(url)
    flash('JSON download started')
  }

  async function importJson(event: ChangeEvent<HTMLInputElement>) {
    const file = event.target.files?.[0]
    if (!file) return
    try {
      const parsed = parseJsonExact(await file.text())
      if (parsed === null || typeof parsed !== 'object') throw new Error('The root must be an object or array')
      setData(parsed)
      setFileName(file.name)
      setCollapsed(defaultCollapsed(parsed))
      setSelectedPath('$')
      setView('graph')
      setTransform({ x: 32, y: 88, scale: 0.68 })
      flash(`Loaded ${file.name}`)
    } catch (error) {
      flash(error instanceof Error ? `Import failed: ${error.message}` : 'Import failed')
    }
    event.target.value = ''
  }

  function toggleNode(path: string) {
    setCollapsed((current) => {
      const next = new Set(current)
      if (next.has(path)) next.delete(path)
      else next.add(path)
      return next
    })
  }

  function goToMatch() {
    if (!matches.length) {
      flash(query ? 'No matching keys or values' : 'Enter a search term')
      return
    }
    const node = matches[matchCursor % matches.length]
    const next = new Set(collapsed)
    let parent = node.parent
    while (parent) {
      next.delete(parent)
      parent = fullGraph.nodes.find((candidate) => candidate.path === parent)?.parent ?? null
    }
    setCollapsed(next)
    setSelectedPath(node.path)
    setMatchCursor((cursor) => cursor + 1)
    flash(`Match ${(matchCursor % matches.length) + 1} of ${matches.length}: ${node.path}`)
  }

  function fitGraph() {
    const viewport = viewportRef.current
    if (!viewport) return
    const scale = Math.max(0.2, Math.min(1, (viewport.clientWidth - 56) / graph.width, (viewport.clientHeight - 56) / graph.height))
    setTransform({
      x: (viewport.clientWidth - graph.width * scale) / 2,
      y: (viewport.clientHeight - graph.height * scale) / 2,
      scale,
    })
  }

  function zoom(delta: number) {
    setTransform((current) => ({ ...current, scale: Math.max(0.2, Math.min(1.8, current.scale + delta)) }))
  }

  function pointerDown(event: PointerEvent<HTMLDivElement>) {
    if ((event.target as HTMLElement).closest('.json-node')) return
    event.currentTarget.setPointerCapture(event.pointerId)
    dragRef.current = { x: event.clientX, y: event.clientY, tx: transform.x, ty: transform.y }
  }

  function pointerMove(event: PointerEvent<HTMLDivElement>) {
    const drag = dragRef.current
    if (!drag) return
    setTransform((current) => ({ ...current, x: drag.tx + event.clientX - drag.x, y: drag.ty + event.clientY - drag.y }))
  }

  function wheel(event: WheelEvent<HTMLDivElement>) {
    event.preventDefault()
    zoom(event.deltaY > 0 ? -0.08 : 0.08)
  }

  function nodeKeyDown(event: KeyboardEvent<HTMLButtonElement>, path: string) {
    if (event.key === 'Enter' || event.key === ' ') {
      event.preventDefault()
      setSelectedPath(path)
    }
  }

  return (
    <div className="app-shell">
      <header className="topbar">
        <div className="brand">
          <div className="brand-mark" aria-hidden="true"><Braces size={22} /></div>
          <div>
            <div className="brand-title">SqDH <span>/</span> Recovery Explorer</div>
            <div className="brand-subtitle">Jacobi–quartic Maurer–Wolf certificate</div>
          </div>
        </div>
        <div className="header-actions">
          <span className={`verification-pill ${verified ? '' : 'unverified'}`}>
            <ShieldCheck size={15} /> {verified ? 'Target verified' : 'Imported data'}
          </span>
          <label className="button button-primary">
            <FileUp size={16} /> Import JSON
            <input type="file" accept=".json,application/json" onChange={importJson} />
          </label>
        </div>
      </header>

      <section className="metrics" aria-label="Recovery summary">
        <div className="metric metric-key">
          <span className="metric-label">Recovered benchmark key</span>
          <button onClick={() => copyText(recoveredKey, 'Recovered key copied')} title="Copy recovered key">
            <code>{recoveredKey}</code>{copied ? <Check size={15} /> : <Clipboard size={15} />}
          </button>
        </div>
        <div className="metric"><span className="metric-label">SqDH queries</span><strong>{numberFormat.format(totalQueries)}</strong><small>measured</small></div>
        <div className="metric"><span className="metric-label">CPU time</span><strong>{elapsed.toFixed(3)} s</strong><small>local Python</small></div>
        <div className="metric"><span className="metric-label">CRT stages</span><strong>{stages.length}</strong><small>all 256 bits</small></div>
      </section>

      <div className="workspace-toolbar">
        <nav className="view-tabs" aria-label="Certificate views">
          <button className={view === 'graph' ? 'active' : ''} onClick={() => setView('graph')}><GitBranch size={16} /> Graph</button>
          <button className={view === 'stages' ? 'active' : ''} onClick={() => setView('stages')}><Focus size={16} /> Stage analysis</button>
          <button className={view === 'json' ? 'active' : ''} onClick={() => setView('json')}><FileJson size={16} /> Raw JSON</button>
        </nav>
        {view === 'graph' && (
          <div className="graph-search">
            <Search size={16} />
            <input
              aria-label="Search certificate"
              placeholder="Search keys, values, paths…"
              value={query}
              onChange={(event) => { setQuery(event.target.value); setMatchCursor(0) }}
              onKeyDown={(event) => { if (event.key === 'Enter') goToMatch() }}
            />
            <span>{query ? `${matches.length} matches` : ''}</span>
            <button onClick={goToMatch} aria-label="Find next match"><ChevronRight size={16} /></button>
          </div>
        )}
        <span className="file-label">{fileName}</span>
      </div>

      {view === 'graph' && (
        <main className="graph-layout">
          <div
            className="graph-viewport"
            ref={viewportRef}
            onPointerDown={pointerDown}
            onPointerMove={pointerMove}
            onPointerUp={() => { dragRef.current = null }}
            onPointerCancel={() => { dragRef.current = null }}
            onWheel={wheel}
          >
            <div className="graph-tools">
              <button onClick={() => zoom(0.1)} aria-label="Zoom in"><Plus size={17} /></button>
              <button onClick={() => zoom(-0.1)} aria-label="Zoom out"><Minus size={17} /></button>
              <button onClick={fitGraph} aria-label="Fit graph"><Focus size={17} /></button>
              <span>{Math.round(transform.scale * 100)}%</span>
            </div>
            <div className="graph-hint">Drag to pan · Scroll to zoom · Click a node to inspect</div>
            <div className="graph-canvas" style={{ width: graph.width, height: graph.height, transform: `translate(${transform.x}px, ${transform.y}px) scale(${transform.scale})` }}>
              <svg className="graph-edges" width={graph.width} height={graph.height} aria-hidden="true">
                {graph.edges.map(([from, to]) => {
                  const parent = nodeMap.get(from)
                  const child = nodeMap.get(to)
                  if (!parent || !child) return null
                  const x1 = parent.depth * DEPTH_WIDTH + NODE_WIDTH
                  const y1 = parent.row * ROW_HEIGHT + 33
                  const x2 = child.depth * DEPTH_WIDTH
                  const y2 = child.row * ROW_HEIGHT + 33
                  const bend = Math.max(36, (x2 - x1) / 2)
                  return <path key={`${from}-${to}`} d={`M ${x1} ${y1} C ${x1 + bend} ${y1}, ${x2 - bend} ${y2}, ${x2} ${y2}`} />
                })}
              </svg>
              {graph.nodes.map((node) => {
                const expanded = node.childCount > 0 && !collapsed.has(node.path)
                const highlighted = query && `${node.key} ${node.preview} ${node.path}`.toLowerCase().includes(query.trim().toLowerCase())
                return (
                  <div
                    className={`json-node node-${node.kind} ${selected?.path === node.path ? 'selected' : ''} ${highlighted ? 'highlighted' : ''}`}
                    key={node.path}
                    style={{ left: node.depth * DEPTH_WIDTH, top: node.row * ROW_HEIGHT }}
                  >
                    <button className="node-select" onClick={() => setSelectedPath(node.path)} onKeyDown={(event) => nodeKeyDown(event, node.path)}>
                      <span className="node-key">{node.key}</span>
                      <span className="node-preview">{node.preview}</span>
                      <span className="node-type">{node.kind}{node.childCount ? ` · ${node.childCount}` : ''}</span>
                    </button>
                    {node.childCount > 0 && (
                      <button className="node-toggle" onClick={() => toggleNode(node.path)} aria-label={`${expanded ? 'Collapse' : 'Expand'} ${node.path}`}>
                        {expanded ? <ChevronDown size={15} /> : <ChevronRight size={15} />}
                      </button>
                    )}
                  </div>
                )
              })}
            </div>
          </div>
          <aside className="inspector">
            <div className="inspector-heading"><span>Node inspector</span><code>{selected?.kind}</code></div>
            <div className="inspector-path">{selected?.path}</div>
            <pre>{stringifyJsonExact(selected?.value ?? null)}</pre>
            <div className="inspector-actions">
              <button className="button" onClick={() => copyText(stringifyJsonExact(selected?.value ?? null), 'Node value copied')}><Clipboard size={15} /> Copy value</button>
              {selected && selected.childCount > 0 && <button className="button" onClick={() => toggleNode(selected.path)}>{collapsed.has(selected.path) ? 'Expand' : 'Collapse'} node</button>}
            </div>
          </aside>
        </main>
      )}

      {view === 'stages' && (
        <main className="analysis-view">
          <div className="analysis-intro">
            <div><h1>Prime-power recovery stages</h1><p>Measured sealed-oracle work. Query counts include implicit projection and BSGS; small components use exhaustive enumeration.</p></div>
            <button className="button" onClick={downloadJson}><Download size={16} /> Download data</button>
          </div>
          <div className="stage-table" role="table" aria-label="Recovery stage measurements">
            <div className="stage-header" role="row"><span>Factor</span><span>SqDH queries</span><span>Residues u / v</span><span>Time</span></div>
            {stages.map((stage) => (
              <div className="stage-row" role="row" key={`${stage.prime}-${stage.exponent}`}>
                <div className="stage-factor"><strong>{stage.prime}<sup>{stage.exponent}</sup></strong><small>{stage.method === 'exhaustive' ? 'exhaustive' : 'batched BSGS'}</small></div>
                <div className="query-cell"><div className="query-bar"><span style={{ width: `${Math.max(1, stage.sqdh_calls / Math.max(...stages.map((item) => item.sqdh_calls)) * 100)}%` }} /></div><strong>{numberFormat.format(stage.sqdh_calls)}</strong></div>
                <div className="residue-cell"><code>{numberFormat.format(stage.residue_u)}</code><span>/</span><code>{numberFormat.format(stage.residue_v)}</code><small>mod {numberFormat.format(stage.modulus_u)} / {numberFormat.format(stage.modulus_v)}</small></div>
                <div className="time-cell"><strong>{stage.elapsed_seconds.toFixed(3)} s</strong><small>{numberFormat.format(stage.baby_steps)} baby · {numberFormat.format(stage.giant_steps)} giant</small></div>
              </div>
            ))}
          </div>
        </main>
      )}

      {view === 'json' && (
        <main className="raw-view">
          <div className="raw-toolbar"><div><h1>Certificate JSON</h1><span>{numberFormat.format(rawJson.length)} characters</span></div><div><button className="button" onClick={() => copyText(rawJson, 'Certificate JSON copied')}><Clipboard size={16} /> Copy</button><button className="button button-primary" onClick={downloadJson}><Download size={16} /> Download</button></div></div>
          <textarea aria-label="Raw certificate JSON" readOnly value={rawJson} spellCheck={false} />
        </main>
      )}

      <footer className="statusbar"><span className="status-dot" />{notice}<span>Correctness-first implementation · not the 5,951-query optimized chain</span></footer>
    </div>
  )
}
