/* ==========================================================================
   Pathfinder X — Dynamic Escape Route Engine
   --------------------------------------------------------------------------
   • Weighted A*, Dijkstra, BFS and Greedy best-first on a 32 × 20 grid
   • Exact loot planner: Held-Karp dynamic programming over Dijkstra
     distance fields, one field per bridge weight class
   • Live hazards: rising water, cave-ins and weakening bridges (seeded,
     so every run on the same map replays identically)
   • Pack weight slows every step and decides which bridges will hold;
     when the gate can't be beaten, the party drops the least valuable loot
   No dependencies. Open index.html in any modern browser.
   ========================================================================== */
(() => {
  'use strict';

  /* ======================================================================
     1. Configuration
     ====================================================================== */
  const VERSION = '2.0.0';
  const COLS = 32;
  const ROWS = 20;
  const N = COLS * ROWS;
  const TAU = Math.PI * 2;
  const SQRT2 = Math.SQRT2;

  const T = Object.freeze({ FLOOR: 0, WALL: 1, RUBBLE: 2, CHASM: 3, BRIDGE: 4, COLLAPSED: 5 });
  const TILE_NAMES = ['Floor', 'Wall', 'Rubble', 'Chasm', 'Rope bridge', 'Cave-in'];
  const BASE_COST = [1, Infinity, 3, Infinity, 2, Infinity];
  const WATER_PENALTY = [0, 2, 5, Infinity];
  const WATER_NAMES = ['Dry', 'Shallow water', 'Deep water', 'Submerged'];

  const CAPACITY = 20;   // kg the party can carry
  const SPEED_K = 0.07;  // extra travel time per kg carried
  const MAX_LOOT = 10;   // keeps the exact planner instant (2^n · n²)
  const BUFFER = { max: 1, balanced: 0.8, escape: 1 };
  const COMMITMENT = 0.2; // bonus for treasure the current plan already targets

  const ITEMS = {
    idol:    { name: 'Golden Idol',     value: 500, weight: 8, color: '#f2c14e', shape: 'idol' },
    mask:    { name: 'Obsidian Mask',   value: 400, weight: 7, color: '#a78bfa', shape: 'gem' },
    crown:   { name: 'Jeweled Crown',   value: 350, weight: 4, color: '#f59e0b', shape: 'crown' },
    amulet:  { name: 'Ruby Amulet',     value: 280, weight: 2, color: '#f43f5e', shape: 'gem' },
    chalice: { name: 'Emerald Chalice', value: 220, weight: 3, color: '#34d399', shape: 'gem' },
    ring:    { name: 'Sapphire Ring',   value: 180, weight: 1, color: '#60a5fa', shape: 'gem' },
    coins:   { name: 'Silver Coins',    value: 150, weight: 5, color: '#cbd5e1', shape: 'coins' },
    scroll:  { name: 'Ancient Scroll',  value: 120, weight: 1, color: '#e7d3a1', shape: 'scroll' },
  };
  const ITEM_KEYS = Object.keys(ITEMS);

  const ALGOS = {
    astar:    { name: 'A*',       long: 'A* search' },
    dijkstra: { name: 'Dijkstra', long: 'Dijkstra' },
    bfs:      { name: 'BFS',      long: 'Breadth-first search' },
    greedy:   { name: 'Greedy',   long: 'Greedy best-first' },
  };
  const ALGO_ORDER = ['astar', 'dijkstra', 'bfs', 'greedy'];
  const STRATEGIES = { max: 'Max loot', balanced: 'Balanced', escape: 'Escape only' };
  const STRATEGY_ORDER = ['max', 'balanced', 'escape'];
  const SPEEDS = [1, 2, 4, 8];

  const TOOLS = [
    { id: 'wall',     key: '1', label: 'Wall',      hint: 'Solid rock. Blocks movement and water.' },
    { id: 'rubble',   key: '2', label: 'Rubble',    hint: 'Loose debris. Walkable but costs 3× a clear floor tile.' },
    { id: 'flood',    key: '3', label: 'Flood',     hint: 'Water source. During a run it spreads and deepens until passages go under.' },
    { id: 'chasm',    key: '4', label: 'Chasm',     hint: 'A sheer drop. Only a bridge gets the party across.' },
    { id: 'bridge',   key: '5', label: 'Bridge',    hint: 'Rope bridge with a weight limit. A heavy pack has to detour or drop loot.' },
    { id: 'collapse', key: '6', label: 'Cave-in',   hint: 'Collapse a corridor or snap a bridge, even mid-run, and watch the route change.' },
    { id: 'loot',     key: '7', label: 'Treasure',  hint: 'Place treasure (max 10). Click existing treasure to remove it.' },
    { id: 'start',    key: '8', label: 'Explorers', hint: 'Move the explorers’ camp. You can also drag the camp with any tool.' },
    { id: 'exit',     key: '9', label: 'Exit gate', hint: 'Move the exit gate. Works mid-run: the party re-plans at once.' },
    { id: 'erase',    key: '0', label: 'Erase',     hint: 'Restore bare floor. Right-click erases with any tool.' },
  ];

  const C = {
    floor: '#13161e', floorAlt: '#151922',
    wall: '#252a35', wallTop: '#3d4555', wallShadow: '#090b0f',
    rubble: '#5d503e', rubbleDark: '#41382d',
    chasm: '#030405',
    plank: '#8d693b', plankAlt: '#76572f', rope: '#d9b878',
    rubbleBase: '#1b1815', rock: '#3e372f', rockLight: '#584d42',
    gold: '#d4af5f', goldBright: '#f3d27f', ember: '#e8743b',
    emerald: '#3fd0a0', danger: '#ef5b5b', sky: '#4ba3e3', violet: '#c084fc',
  };
  const WATER_FILL = [null, 'rgba(56,150,214,0.40)', 'rgba(40,112,190,0.66)', 'rgba(20,58,128,0.9)'];

  /* ======================================================================
     2. Scenarios
     Legend: # wall  . floor  : rubble  _ chasm  x cave-in  ~ shallow water
             w deep water  S explorers  E exit  $ treasure  bridge chars per map
     ====================================================================== */
  const SCENARIOS = {
    chamber: {
      name: 'The Treasure Chamber',
      blurb: 'Three bridges, one weak. Floodwater pools beneath the chamber.',
      gate: 90, seed: 11, floodEvery: 4, chaosEvery: 13,
      bridges: { '=': 25, '-': 6, '+': 12 },
      loot: ['scroll', 'amulet', 'ring', 'idol', 'crown', 'mask', 'chalice', 'coins'],
      rows: [
        '################################',
        '#$....#.......:__:......#......#',
        '#.....#..:::..:__:.###..#.####.#',
        '#.....#..:::...==..#$#..#.#..$.#',
        '#..#..#........__..#.#....#....#',
        '#..#.....#####.__..#.#.####.####',
        '#####.#####....__............:.#',
        '#.........#....__.####.####.::.#',
        '#..$......#.::.__.#..........:.#',
        '#.........#.::.__.#.###.###....#',
        '#...S...$......--...#$...#....E#',
        '#.........#....__.#.#.#.###....#',
        '#.........#.#..__.#...#.....#..#',
        '#.........#.#..__.####.###.##..#',
        '###.#######.#..__......#.......#',
        '#..........:#..__.####.#.#####.#',
        '#.~~.......::..++.....:..#..$#.#',
        '#~~~~...#..:...__.###.::.#~~.#.#',
        '#~$~~...#......__.....:....~~..#',
        '################################',
      ],
    },
    tide: {
      name: 'Rising Tide',
      blurb: 'A braided catacomb with springs at your back. Water moves fast.',
      gate: null, seed: 2026, floodEvery: 2.5, chaosEvery: 15,
      gen: { tide: true, loot: 7, braid: 0.2, rubble: 4 },
    },
    bridges: {
      name: 'Bridge Gauntlet',
      blurb: 'Two rifts, seven bridges, very different load limits.',
      gate: 85, seed: 7, floodEvery: 5, chaosEvery: 12,
      bridges: { '=': 20, '+': 10, '-': 5 },
      loot: ['idol', 'mask', 'crown', 'coins', 'amulet', 'ring', 'chalice', 'scroll'],
      rows: [
        '################################',
        '#.....$......S.........$.......#',
        '#.####.###.#####.###.####.####.#',
        '#.#$.....#.......:::....#..$#..#',
        '#...:::.......#.........::.....#',
        '#__=_______-________+_______=__#',
        '#__=_______-________+_______=__#',
        '#..........:...#.......:.......#',
        '#.###.####.:.#.#.####.:.####.#.#',
        '#.#$..~~.:.#...#...$.:..~~#....#',
        '#.#...~~...#.:.....#....~~#..$.#',
        '#...:......#.:.....#...........#',
        '#.......:........:.............#',
        '#____+___________=________-____#',
        '#____+___________=________-____#',
        '#.....:........#.......:.......#',
        '#.####.####.:..#..####.:.####..#',
        '#......#....:.....$#..........~#',
        '#~~....#........E.............~#',
        '################################',
      ],
    },
    random: {
      name: 'Random Catacomb',
      blurb: 'A fresh procedurally generated catacomb.',
      gate: null, seed: null, floodEvery: 4, chaosEvery: 14,
      gen: { water: 3, loot: 7, braid: 0.16, rubble: 5 },
    },
    blank: {
      name: 'Blank Canvas',
      blurb: 'An empty hall. Build your own escape.',
      gate: 60, seed: 3, floodEvery: 4, chaosEvery: 14,
      bridges: {},
      loot: [],
      rows: (() => {
        const r = ['#'.repeat(COLS)];
        for (let y = 1; y < ROWS - 1; y++) {
          let row = '#' + '.'.repeat(COLS - 2) + '#';
          if (y === 10) row = '#..S' + '.'.repeat(COLS - 8) + 'E..#';
          r.push(row);
        }
        r.push('#'.repeat(COLS));
        return r;
      })(),
    },
  };
  const SCENARIO_ORDER = ['chamber', 'tide', 'bridges', 'random', 'blank'];

  /* ======================================================================
     3. Small utilities
     ====================================================================== */
  const $ = (sel, root = document) => root.querySelector(sel);
  const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
  const idx = (x, y) => y * COLS + x;
  const cx = (i) => i % COLS;
  const cy = (i) => (i / COLS) | 0;
  const label = (i) => `R${String(cy(i)).padStart(2, '0')}·C${String(cx(i)).padStart(2, '0')}`;
  const sensorId = (i) => String((i * 37 + 11) % 97).padStart(2, '0');
  const speedFactor = (w) => 1 + SPEED_K * w;
  const sumWeight = (keys) => keys.reduce((a, k) => a + ITEMS[k].weight, 0);
  const sumValue = (keys) => keys.reduce((a, k) => a + ITEMS[k].value, 0);
  const isLive = () => run.state === 'running' || run.state === 'paused';
  const isFinished = () => run.state === 'escaped' || run.state === 'failed';
  const easeInOut = (k) => (k < 0.5 ? 2 * k * k : 1 - Math.pow(-2 * k + 2, 2) / 2);
  const reducedMotion = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  function fmtTime(s) {
    if (!Number.isFinite(s)) return '--:--';
    const v = Math.max(0, Math.ceil(s - 1e-6));
    return `${String(Math.floor(v / 60)).padStart(2, '0')}:${String(v % 60).padStart(2, '0')}`;
  }
  const fmtSec = (s) => (Number.isFinite(s) ? `${s.toFixed(1)} s` : '—');
  const fmtMs = (ms) => (ms < 1 ? `${Math.max(1, Math.round(ms * 1000))} µs` : `${ms.toFixed(2)} ms`);
  const fmtGold = (v) => Math.round(v).toLocaleString('en-US');

  function escapeHtml(s) {
    return String(s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  }

  function mulberry32(seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6d2b79f5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function hash(i, s = 0) {
    let h = Math.imul(i + 1, 374761393) ^ Math.imul(s + 7, 668265263);
    h = Math.imul(h ^ (h >>> 13), 1274126177);
    return ((h ^ (h >>> 16)) >>> 0) / 4294967296;
  }

  function shuffle(arr, rng) {
    for (let i = arr.length - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      [arr[i], arr[j]] = [arr[j], arr[i]];
    }
    return arr;
  }

  const rgbCache = new Map();
  function rgba(hex, a) {
    let rgb = rgbCache.get(hex);
    if (!rgb) {
      const n = parseInt(hex.slice(1), 16);
      rgb = [(n >> 16) & 255, (n >> 8) & 255, n & 255];
      rgbCache.set(hex, rgb);
    }
    return `rgba(${rgb[0]},${rgb[1]},${rgb[2]},${a})`;
  }

  /** Binary min-heap keyed by a number. */
  class MinHeap {
    constructor() { this.items = []; this.keys = []; }
    get size() { return this.items.length; }
    push(item, key) {
      const a = this.items, k = this.keys;
      let i = a.length;
      a.push(item); k.push(key);
      while (i > 0) {
        const p = (i - 1) >> 1;
        if (k[p] <= key) break;
        a[i] = a[p]; k[i] = k[p]; i = p;
      }
      a[i] = item; k[i] = key;
    }
    pop() {
      const a = this.items, k = this.keys;
      const top = a[0];
      const lastItem = a.pop(), lastKey = k.pop();
      const n = a.length;
      if (n > 0) {
        let i = 0;
        for (;;) {
          const l = 2 * i + 1, r = l + 1;
          let m = i, mk = lastKey;
          if (l < n && k[l] < mk) { m = l; mk = k[l]; }
          if (r < n && k[r] < mk) { m = r; mk = k[r]; }
          if (m === i) break;
          a[i] = a[m]; k[i] = k[m]; i = m;
        }
        a[i] = lastItem; k[i] = lastKey;
      }
      return top;
    }
  }

  /* ======================================================================
     4. World state
     ====================================================================== */
  const map = {
    tiles: new Uint8Array(N),
    water: new Uint8Array(N),
    limit: new Float32Array(N),
    loot: new Map(),            // cell -> item key
    start: idx(3, 10),
    exit: idx(28, 10),
  };

  const world = { id: 'chamber', name: '', seed: 11, floodEvery: 4, chaosEvery: 14 };

  const settings = {
    algo: 'astar', strategy: 'balanced', speed: 2, gate: 90,
    flood: true, chaos: true, diag: false, heat: false,
    tool: 'wall', bridgeLimit: 10, floodDepth: 1, lootItem: 'auto',
  };

  const run = {
    state: 'edit',              // edit | running | paused | escaped | failed
    time: 0,
    explorer: { cell: 0, next: -1, t: 0, edgeTime: 1, rx: 0, ry: 0 },
    carried: [],
    route: [],
    pickups: new Set(),
    plan: null,
    snapshot: null,
    rng: mulberry32(1),
    floodClock: 0,
    lastWaterReport: 0,
    chaosClock: 0,
    nextChaos: 10,
    replans: 0,
    distance: 0,
    lost: [],
    trail: [],
    trailClock: 0,
    rerouteFlash: 0,
    endReason: '',
    launchLootValue: 0,
    dirty: true,
    dirtyReasons: new Set(['edit']),
  };

  let staticDirty = true;
  let lootCycle = 0;

  function passable(i, w) {
    const t = map.tiles[i];
    if (t === T.WALL || t === T.CHASM || t === T.COLLAPSED) return false;
    if (map.water[i] >= 3) return false;
    if (t === T.BRIDGE && w > map.limit[i] + 1e-9) return false;
    return true;
  }

  function stepCost(i) {
    return BASE_COST[map.tiles[i]] + WATER_PENALTY[map.water[i]];
  }

  function snapshot() {
    return {
      tiles: map.tiles.slice(), water: map.water.slice(), limit: map.limit.slice(),
      loot: [...map.loot], start: map.start, exit: map.exit,
    };
  }

  function restore(s) {
    map.tiles.set(s.tiles); map.water.set(s.water); map.limit.set(s.limit);
    map.loot = new Map(s.loot); map.start = s.start; map.exit = s.exit;
  }

  function markDirty(reason = 'edit', staticChanged = true) {
    run.dirty = true;
    run.dirtyReasons.add(reason);
    if (staticChanged) staticDirty = true;
  }

  function bridgeGroup(c) {
    const out = [c];
    const seen = new Set(out);
    for (let k = 0; k < out.length; k++) {
      const i = out[k], x = cx(i), y = cy(i);
      for (let d = 0; d < 4; d++) {
        const nx = x + DX[d], ny = y + DY[d];
        if (nx < 0 || ny < 0 || nx >= COLS || ny >= ROWS) continue;
        const j = idx(nx, ny);
        if (!seen.has(j) && map.tiles[j] === T.BRIDGE) { seen.add(j); out.push(j); }
      }
    }
    return out;
  }

  function totalLootValue() {
    let v = 0;
    for (const k of map.loot.values()) v += ITEMS[k].value;
    return v;
  }

  /* ======================================================================
     5. Pathfinding
     ====================================================================== */
  const DX = [1, -1, 0, 0, 1, 1, -1, -1];
  const DY = [0, 0, 1, -1, 1, -1, 1, -1];
  const NB = new Int32Array(8);
  const ND = new Uint8Array(8);

  /** Fills NB/ND with passable neighbours of i for pack weight w. No corner cutting. */
  function neighbors(i, w, diag) {
    const x = i % COLS, y = (i / COLS) | 0;
    const lim = diag ? 8 : 4;
    let n = 0;
    for (let d = 0; d < lim; d++) {
      const nx = x + DX[d], ny = y + DY[d];
      if (nx < 0 || ny < 0 || nx >= COLS || ny >= ROWS) continue;
      const j = ny * COLS + nx;
      if (!passable(j, w)) continue;
      if (d >= 4 && (!passable(y * COLS + nx, w) || !passable(ny * COLS + x, w))) continue;
      NB[n] = j; ND[n] = d >= 4 ? 1 : 0; n++;
    }
    return n;
  }

  function isDiagStep(a, b) {
    return cx(a) !== cx(b) && cy(a) !== cy(b);
  }

  function pathCost(path) {
    let c = 0;
    for (let k = 1; k < path.length; k++) c += stepCost(path[k]) * (isDiagStep(path[k - 1], path[k]) ? SQRT2 : 1);
    return c;
  }

  /**
   * Single-pair search.
   *   astar    f = g + h  (h = Manhattan or octile × cheapest tile — admissible)
   *   dijkstra f = g
   *   greedy   f = h      (fast, not optimal)
   *   bfs      fewest steps, ignores terrain cost
   */
  function search(algo, src, dst, w, diag, record) {
    const t0 = performance.now();
    const g = new Float64Array(N).fill(Infinity);
    const prev = new Int32Array(N).fill(-1);
    const closed = new Uint8Array(N);
    const order = record ? [] : null;
    const tx = cx(dst), ty = cy(dst);
    const h = diag
      ? (i) => { const dx = Math.abs(i % COLS - tx), dy = Math.abs(((i / COLS) | 0) - ty); return dx + dy + (SQRT2 - 2) * Math.min(dx, dy); }
      : (i) => Math.abs(i % COLS - tx) + Math.abs(((i / COLS) | 0) - ty);
    let expanded = 0, found = false;
    g[src] = 0;

    if (algo === 'bfs') {
      const q = new Int32Array(N);
      let head = 0, tail = 0;
      q[tail++] = src; closed[src] = 1;
      while (head < tail) {
        const u = q[head++];
        expanded++;
        if (order) order.push(u);
        if (u === dst) { found = true; break; }
        const n = neighbors(u, w, diag);
        for (let k = 0; k < n; k++) {
          const v = NB[k];
          if (closed[v]) continue;
          closed[v] = 1; prev[v] = u; g[v] = g[u] + 1; q[tail++] = v;
        }
      }
    } else {
      const heap = new MinHeap();
      heap.push(src, algo === 'dijkstra' ? 0 : h(src));
      while (heap.size) {
        const u = heap.pop();
        if (closed[u]) continue;
        closed[u] = 1;
        expanded++;
        if (order) order.push(u);
        if (u === dst) { found = true; break; }
        const n = neighbors(u, w, diag);
        for (let k = 0; k < n; k++) {
          const v = NB[k];
          if (closed[v]) continue;
          const ng = g[u] + stepCost(v) * (ND[k] ? SQRT2 : 1);
          if (algo === 'greedy') {
            if (prev[v] === -1 && v !== src) { prev[v] = u; g[v] = ng; heap.push(v, h(v)); }
          } else if (ng < g[v] - 1e-12) {
            g[v] = ng; prev[v] = u;
            heap.push(v, algo === 'astar' ? ng + h(v) - ng * 1e-9 : ng);
          }
        }
      }
    }

    const path = [];
    if (found) {
      for (let c = dst; c !== -1; c = prev[c]) { path.push(c); if (c === src) break; }
      path.reverse();
    }
    return {
      algo, found, path,
      cost: found ? pathCost(path) : Infinity,
      steps: Math.max(0, path.length - 1),
      expanded, order,
      ms: performance.now() - t0,
    };
  }

  /** Single-source shortest travel cost to every cell. */
  function dijkstraField(src, w, diag) {
    const dist = new Float64Array(N).fill(Infinity);
    const closed = new Uint8Array(N);
    const heap = new MinHeap();
    dist[src] = 0;
    heap.push(src, 0);
    while (heap.size) {
      const u = heap.pop();
      if (closed[u]) continue;
      closed[u] = 1;
      const n = neighbors(u, w, diag);
      for (let k = 0; k < n; k++) {
        const v = NB[k];
        if (closed[v]) continue;
        const nd = dist[u] + stepCost(v) * (ND[k] ? SQRT2 : 1);
        if (nd < dist[v]) { dist[v] = nd; heap.push(v, nd); }
      }
    }
    return dist;
  }

  /* ======================================================================
     6. Planner — which treasure, in what order, and what to drop
     ====================================================================== */
  function planRoute(origin, carried, timeLeft, prefer = null) {
    const diag = settings.diag;
    const strategy = settings.strategy;
    const exit = map.exit;

    // Bridge limits split pack weights into classes with identical passability.
    const limits = [];
    for (let i = 0; i < N; i++) if (map.tiles[i] === T.BRIDGE) limits.push(map.limit[i]);
    const uniq = [...new Set(limits)].sort((a, b) => a - b);
    const weightClass = (w) => { let c = 0; for (const L of uniq) if (w > L + 1e-9) c++; return c; };
    const cache = new Map();
    const field = (src, w) => {
      const key = src * 128 + weightClass(w);
      let f = cache.get(key);
      if (!f) { f = dijkstraField(src, w, diag); cache.set(key, f); }
      return f;
    };

    const W0 = sumWeight(carried);
    const lootCells = strategy === 'escape' ? [] : [...map.loot.keys()].filter((c) => c !== origin && c !== exit).slice(0, MAX_LOOT);
    const k = lootCells.length;
    const wts = lootCells.map((c) => ITEMS[map.loot.get(c)].weight);
    const vals = lootCells.map((c) => ITEMS[map.loot.get(c)].value);
    const budget = timeLeft * BUFFER[strategy];
    // Commitment: treasure already in the plan scores a little higher, so the
    // party doesn't flip between near-equal plans every time the water moves.
    const commit = (c) => (prefer && prefer.has(c) ? ITEMS[map.loot.get(c)].value * COMMITMENT : 0);
    const bonus = lootCells.map(commit);

    /**
     * Held-Karp over treasure subsets: dp[mask][j] = fastest time to collect
     * `mask`, ending at treasure j. Each leg's speed and open bridges depend on
     * the weight already carried, which `mask` fixes, so every state is exact.
     * Returns the most valuable plan that reaches the exit within budget.
     */
    const solve = (Wbase) => {
      if (Wbase > CAPACITY) return { best: null, order: [] };
      const sfb = speedFactor(Wbase);
      const f0 = field(origin, Wbase);
      let best = null;
      const direct = f0[exit] * sfb;
      if (direct <= budget) best = { mask: 0, last: -1, time: direct, value: 0, score: 0 };
      const order = [];
      if (!k) return { best, order };
      const M = 1 << k;
      const dp = new Float64Array(M * k).fill(Infinity);
      const par = new Int8Array(M * k).fill(-1);
      const wsum = new Float64Array(M);
      const vsum = new Float64Array(M);
      const bsum = new Float64Array(M);
      for (let m = 1; m < M; m++) {
        const low = m & -m, j = 31 - Math.clz32(low);
        wsum[m] = wsum[m ^ low] + wts[j];
        vsum[m] = vsum[m ^ low] + vals[j];
        bsum[m] = bsum[m ^ low] + bonus[j];
      }
      for (let j = 0; j < k; j++) {
        if (Wbase + wts[j] > CAPACITY) continue;
        const d = f0[lootCells[j]];
        if (Number.isFinite(d)) dp[(1 << j) * k + j] = d * sfb;
      }
      for (let m = 1; m < M; m++) {
        const Wm = Wbase + wsum[m];
        if (Wm > CAPACITY) continue;
        const sfm = speedFactor(Wm);
        for (let j = 0; j < k; j++) {
          if (!(m & (1 << j))) continue;
          const cur = dp[m * k + j];
          if (!(cur <= budget)) continue;
          const F = field(lootCells[j], Wm);
          const tFinish = cur + F[exit] * sfm;
          if (tFinish <= budget) {
            const sc = vsum[m] + bsum[m];
            if (!best || sc > best.score + 1e-9 || (Math.abs(sc - best.score) < 1e-9 && tFinish < best.time)) {
              best = { mask: m, last: j, time: tFinish, value: vsum[m], score: sc };
            }
          }
          for (let n = 0; n < k; n++) {
            if (m & (1 << n)) continue;
            if (Wm + wts[n] > CAPACITY) continue;
            const d = F[lootCells[n]];
            if (!Number.isFinite(d)) continue;
            const nt = cur + d * sfm;
            const id = (m | (1 << n)) * k + n;
            if (nt < dp[id]) { dp[id] = nt; par[id] = j; }
          }
        }
      }
      if (best && best.mask) {
        let m = best.mask, j = best.last;
        while (j !== -1 && m) {
          order.push(lootCells[j]);
          const pj = par[m * k + j];
          m ^= 1 << j;
          j = pj;
        }
        order.reverse();
      }
      return { best, order };
    };

    let { best, order } = solve(W0);

    // Standing on (or stepping onto) treasure: weigh taking it right now.
    const here = strategy !== 'escape' && origin !== exit ? map.loot.get(origin) : undefined;
    if (here) {
      const alt = solve(W0 + ITEMS[here].weight);
      if (alt.best) {
        const altScore = alt.best.score + ITEMS[here].value + commit(origin);
        if (!best || altScore > best.score + 1e-9 || (Math.abs(altScore - best.score) < 1e-9 && alt.best.time < best.time)) {
          best = { ...alt.best, value: alt.best.value + ITEMS[here].value, score: altScore };
          order = [origin, ...alt.order];
        }
      }
    }

    // Can't make the gate even going straight there? Decide what to drop.
    let keep = carried.slice();
    let drop = [];
    let reachable = true;
    let atRisk = false;
    if (!best) {
      order = [];
      const n = carried.length;
      let pick = null;
      const consider = (keepIdx) => {
        let W = 0, V = 0;
        for (const i of keepIdx) { W += ITEMS[carried[i]].weight; V += ITEMS[carried[i]].value; }
        const t = field(origin, W)[exit] * speedFactor(W);
        if (!Number.isFinite(t)) return;
        const c = { keepIdx, V, t, ok: t <= timeLeft };
        if (!pick) { pick = c; return; }
        if (c.ok && !pick.ok) { pick = c; return; }
        if (c.ok === pick.ok) {
          const better = c.ok
            ? (c.V > pick.V || (c.V === pick.V && c.t < pick.t))
            : (c.t < pick.t - 1e-9 || (Math.abs(c.t - pick.t) < 1e-9 && c.V > pick.V));
          if (better) pick = c;
        }
      };
      if (n <= 12) {
        for (let s = 0; s < (1 << n); s++) {
          const keepIdx = [];
          for (let i = 0; i < n; i++) if (s & (1 << i)) keepIdx.push(i);
          consider(keepIdx);
        }
      } else {
        // Rare fallback: shed the worst value-per-kg items one at a time.
        const byRatio = carried.map((key, i) => i).sort((a, b) => ITEMS[carried[a]].value / ITEMS[carried[a]].weight - ITEMS[carried[b]].value / ITEMS[carried[b]].weight);
        for (let d = 0; d <= n; d++) consider(byRatio.slice(d));
      }
      if (!pick) {
        reachable = false;
      } else {
        const keepSet = new Set(pick.keepIdx);
        keep = carried.filter((_, i) => keepSet.has(i));
        drop = carried.filter((_, i) => !keepSet.has(i));
        atRisk = !pick.ok;
      }
    }

    // Lay the real path with the chosen algorithm, leg by leg.
    const legs = [];
    const route = [origin];
    let eta = 0;
    let W = sumWeight(keep);
    let first = null;
    if (reachable) {
      const stops = [origin, ...order, exit];
      for (let s = 1; s < stops.length; s++) {
        const a = stops[s - 1], b = stops[s];
        const r = search(settings.algo, a, b, W, diag, !first && a !== b);
        if (!first && a !== b) first = r;
        if (!r.found) { reachable = false; break; }
        const time = r.cost * speedFactor(W);
        const lootKey = s < stops.length - 1 ? map.loot.get(b) : null;
        legs.push({ from: a, to: b, path: r.path, cost: r.cost, W, time, loot: lootKey });
        eta += time;
        for (let q = 1; q < r.path.length; q++) route.push(r.path[q]);
        if (lootKey) W += ITEMS[lootKey].weight;
      }
    }

    return {
      origin, reachable, order, legs, route, eta, keep, drop, first,
      pickValue: order.reduce((a, c) => a + ITEMS[map.loot.get(c)].value, 0),
      atRisk: atRisk || (reachable && eta > timeLeft + 1e-6),
      tight: reachable && eta > budget,
      timeLeft, etaAbs: 0,
    };
  }

  /* ======================================================================
     7. Map generation, parsing and serialisation
     ====================================================================== */
  function parseRows(sc) {
    const tiles = new Uint8Array(N), water = new Uint8Array(N), limit = new Float32Array(N);
    const loot = new Map();
    let start = -1, exit = -1, li = 0;
    for (let y = 0; y < ROWS; y++) {
      const row = (sc.rows[y] || '').padEnd(COLS, '#');
      for (let x = 0; x < COLS; x++) {
        const ch = row[x], i = idx(x, y);
        let t = T.FLOOR;
        if (ch === '#') t = T.WALL;
        else if (ch === ':') t = T.RUBBLE;
        else if (ch === '_') t = T.CHASM;
        else if (ch === 'x') t = T.COLLAPSED;
        else if (ch === '~') water[i] = 1;
        else if (ch === 'w') water[i] = 2;
        else if (ch === 'S') start = i;
        else if (ch === 'E') exit = i;
        else if (ch === '$' && sc.loot.length) loot.set(i, sc.loot[li++ % sc.loot.length]);
        else if (sc.bridges && Object.prototype.hasOwnProperty.call(sc.bridges, ch)) { t = T.BRIDGE; limit[i] = sc.bridges[ch]; }
        tiles[i] = t;
      }
    }
    return { tiles, water, limit, loot: [...loot], start, exit };
  }

  function generateCatacomb(seed, opts = {}) {
    const rng = mulberry32(seed);
    const tiles = new Uint8Array(N).fill(T.WALL);
    const water = new Uint8Array(N);
    const limit = new Float32Array(N);
    const CW = 15, CH = 9;
    const seen = new Uint8Array(CW * CH);
    const pick = (arr) => arr[Math.floor(rng() * arr.length)];

    // 1. Perfect maze by randomised depth-first search.
    const s0 = [Math.floor(rng() * CW), Math.floor(rng() * CH)];
    const stack = [s0];
    seen[s0[1] * CW + s0[0]] = 1;
    tiles[idx(1 + 2 * s0[0], 1 + 2 * s0[1])] = T.FLOOR;
    while (stack.length) {
      const [i, j] = stack[stack.length - 1];
      const opts4 = [];
      for (let d = 0; d < 4; d++) {
        const ni = i + DX[d], nj = j + DY[d];
        if (ni >= 0 && nj >= 0 && ni < CW && nj < CH && !seen[nj * CW + ni]) opts4.push([ni, nj, DX[d], DY[d]]);
      }
      if (!opts4.length) { stack.pop(); continue; }
      const [ni, nj, di, dj] = pick(opts4);
      seen[nj * CW + ni] = 1;
      tiles[idx(1 + 2 * i + di, 1 + 2 * j + dj)] = T.FLOOR;
      tiles[idx(1 + 2 * ni, 1 + 2 * nj)] = T.FLOOR;
      stack.push([ni, nj]);
    }

    // 2. Braid: knock out walls so there is always more than one way round.
    const braid = opts.braid ?? 0.16;
    for (let y = 1; y < ROWS - 2; y++) {
      for (let x = 1; x < COLS - 2; x++) {
        const i = idx(x, y);
        if (tiles[i] !== T.WALL) continue;
        const between = (x % 2 === 0 && y % 2 === 1 && x <= 28) || (x % 2 === 1 && y % 2 === 0 && y <= 16);
        if (between && rng() < braid) tiles[i] = T.FLOOR;
      }
    }

    // 3. Start on the west wall, exit on the east wall.
    const oddRows = [];
    for (let y = 1; y <= 17; y += 2) oddRows.push(y);
    const start = idx(1, pick(oddRows));
    const ey = pick(oddRows);
    const exit = idx(30, ey);
    tiles[exit] = T.FLOOR;
    for (let y = 1; y <= 17; y += 2) if (rng() < 0.35) tiles[idx(30, y)] = T.FLOOR;

    // 4. A rift down the middle, crossed by three bridges of different strength.
    const rift = 15;
    for (let y = 1; y < ROWS - 1; y++) tiles[idx(rift, y)] = T.CHASM;
    const bridgeRows = shuffle(oddRows.slice(), rng).slice(0, 3);
    const strengths = shuffle([6, 12, 25], rng);
    bridgeRows.forEach((y, k) => {
      tiles[idx(rift - 1, y)] = T.FLOOR;
      tiles[idx(rift + 1, y)] = T.FLOOR;
      tiles[idx(rift, y)] = T.BRIDGE;
      limit[idx(rift, y)] = strengths[k];
    });

    // 5. Reconnect anything the rift cut off.
    const walkable = (i) => tiles[i] === T.FLOOR || tiles[i] === T.BRIDGE;
    for (let guard = 0; guard < 400; guard++) {
      const reach = new Uint8Array(N);
      const q = [start];
      reach[start] = 1;
      for (let h = 0; h < q.length; h++) {
        const u = q[h], x = cx(u), y = cy(u);
        for (let d = 0; d < 4; d++) {
          const nx = x + DX[d], ny = y + DY[d];
          if (nx < 0 || ny < 0 || nx >= COLS || ny >= ROWS) continue;
          const v = idx(nx, ny);
          if (!reach[v] && walkable(v)) { reach[v] = 1; q.push(v); }
        }
      }
      const cands = [];
      for (let y = 1; y < ROWS - 1; y++) {
        for (let x = 1; x < COLS - 1; x++) {
          const i = idx(x, y);
          if (tiles[i] !== T.WALL || x === rift) continue;
          let touchesIn = false, touchesOut = false;
          for (let d = 0; d < 4; d++) {
            const j = idx(x + DX[d], y + DY[d]);
            if (!walkable(j)) continue;
            if (reach[j]) touchesIn = true; else touchesOut = true;
          }
          if (touchesIn && touchesOut) cands.push(i);
        }
      }
      if (!cands.length) {
        for (let i = 0; i < N; i++) if (walkable(i) && !reach[i] && tiles[i] === T.FLOOR) tiles[i] = T.WALL;
        break;
      }
      tiles[pick(cands)] = T.FLOOR;
    }

    const floorCells = () => {
      const out = [];
      for (let i = 0; i < N; i++) if (tiles[i] === T.FLOOR && i !== start && i !== exit) out.push(i);
      return out;
    };
    const dist = (a, b) => Math.abs(cx(a) - cx(b)) + Math.abs(cy(a) - cy(b));

    // 6. Rubble fields.
    for (let p = 0; p < (opts.rubble ?? 5); p++) {
      let c = pick(floorCells());
      for (let s = 0; s < 7 && c !== undefined; s++) {
        if (tiles[c] === T.FLOOR && cx(c) !== rift - 1 && cx(c) !== rift + 1) tiles[c] = T.RUBBLE;
        const nb = [];
        for (let d = 0; d < 4; d++) {
          const j = idx(cx(c) + DX[d], cy(c) + DY[d]);
          if (tiles[j] === T.FLOOR && j !== start && j !== exit) nb.push(j);
        }
        if (!nb.length) break;
        c = pick(nb);
      }
    }

    // 7. Water.
    if (opts.tide) {
      floorCells().forEach((i) => {
        const x = cx(i), y = cy(i);
        if (x <= 4 && (y <= 3 || y >= 15) && dist(i, start) > 3) water[i] = rng() < 0.4 ? 2 : 1;
      });
    }
    for (let k = 0; k < (opts.water ?? 0); k++) {
      const c = pick(floorCells().filter((i) => dist(i, start) > 7 && dist(i, exit) > 4));
      if (c !== undefined) water[c] = 1;
    }

    // 8. Treasure.
    const items = shuffle(ITEM_KEYS.slice(), rng);
    const spots = shuffle(floorCells().concat().filter((i) => dist(i, start) >= 5 && dist(i, exit) >= 3 && !water[i]), rng);
    const loot = [];
    const used = [];
    for (const c of spots) {
      if (loot.length >= (opts.loot ?? 7)) break;
      if (used.some((u) => dist(u, c) < 4)) continue;
      used.push(c);
      loot.push([c, items[loot.length % items.length]]);
    }

    return { tiles, water, limit, loot, start, exit, seed };
  }

  function rle(arr) {
    let out = '', prev = arr[0], n = 1;
    for (let i = 1; i <= arr.length; i++) {
      if (i < arr.length && arr[i] === prev) { n++; continue; }
      out += n + String.fromCharCode(97 + prev);
      prev = arr[i]; n = 1;
    }
    return out;
  }

  function unrle(str, max) {
    const out = new Uint8Array(N);
    let p = 0;
    const re = /(\d+)([a-z])/g;
    let m;
    while ((m = re.exec(str))) {
      const n = +m[1], v = m[2].charCodeAt(0) - 97;
      if (v > max) throw new Error('Bad tile value');
      for (let k = 0; k < n && p < N; k++) out[p++] = v;
    }
    if (p !== N) throw new Error('Map size mismatch');
    return out;
  }

  function serialiseMap() {
    const bridges = [];
    for (let i = 0; i < N; i++) if (map.tiles[i] === T.BRIDGE) bridges.push([i, map.limit[i]]);
    return {
      app: 'pathfinder-x', v: 1, cols: COLS, rows: ROWS,
      id: world.id, name: world.name, gate: settings.gate, seed: world.seed,
      floodEvery: world.floodEvery, chaosEvery: world.chaosEvery,
      tiles: rle(map.tiles), water: rle(map.water),
      bridges, loot: [...map.loot], start: map.start, exit: map.exit,
    };
  }

  function deserialiseMap(o) {
    if (!o || o.cols !== COLS || o.rows !== ROWS) throw new Error('Unsupported map size');
    const tiles = unrle(String(o.tiles), 5);
    const water = unrle(String(o.water), 3);
    const limit = new Float32Array(N);
    (o.bridges || []).forEach(([i, l]) => { if (i >= 0 && i < N && tiles[i] === T.BRIDGE) limit[i] = clamp(+l || 10, 1, 99); });
    const loot = (o.loot || []).filter(([i, k]) => i >= 0 && i < N && ITEMS[k]).slice(0, MAX_LOOT);
    const start = clamp(o.start | 0, 0, N - 1);
    const exit = clamp(o.exit | 0, 0, N - 1);
    if (start === exit) throw new Error('Start and exit overlap');
    return {
      tiles, water, limit, loot, start, exit,
      id: SCENARIOS[o.id] ? o.id : 'custom',
      name: String(o.name || 'Custom map').slice(0, 60),
      gate: clamp(+o.gate || 90, 30, 240),
      seed: (o.seed | 0) || 1,
      floodEvery: clamp(+o.floodEvery || 4, 1, 20),
      chaosEvery: clamp(+o.chaosEvery || 14, 4, 60),
    };
  }

  const b64 = {
    encode: (s) => btoa(unescape(encodeURIComponent(s))).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, ''),
    decode: (s) => {
      let t = s.replace(/-/g, '+').replace(/_/g, '/');
      while (t.length % 4) t += '=';
      return decodeURIComponent(escape(atob(t)));
    },
  };

  function applyMapData(d) {
    map.tiles.set(d.tiles);
    map.water.set(d.water);
    map.limit.set(d.limit);
    map.loot = new Map(d.loot);
    map.start = d.start >= 0 ? d.start : idx(2, 10);
    map.exit = d.exit >= 0 ? d.exit : idx(29, 10);
    for (const c of [map.start, map.exit]) {
      if (!passable(c, 0)) { map.tiles[c] = T.FLOOR; map.water[c] = 0; }
      map.loot.delete(c);
    }
  }

  function autoGate() {
    const t0 = dijkstraField(map.start, 0, settings.diag)[map.exit];
    if (!Number.isFinite(t0)) return 90;
    return clamp(Math.ceil((t0 * 1.8 + 12) / 5) * 5, 40, 240);
  }

  /* ======================================================================
     8. Simulation
     ====================================================================== */
  function resetExplorer() {
    const e = run.explorer;
    e.cell = map.start; e.next = -1; e.t = 0; e.edgeTime = 1;
    e.rx = cx(map.start); e.ry = cy(map.start);
    run.trail.length = 0;
  }

  const REASON_PRIORITY = ['collapse', 'bridge', 'water', 'exit', 'edit', 'engine', 'drop', 'pickup', 'start'];
  const REASON_TEXT = {
    collapse: 'a cave-in', bridge: 'bridge stress', water: 'rising water', exit: 'the gate moving',
    edit: 'a map change', engine: 'an engine change', drop: 'dropping loot', pickup: 'a pickup', start: 'launch',
  };

  function replan() {
    const reasons = run.dirtyReasons;
    const reason = REASON_PRIORITY.find((r) => reasons.has(r)) || 'edit';
    reasons.clear();
    run.dirty = false;

    const e = run.explorer;
    const live = isLive();
    if (!live) { e.cell = map.start; e.next = -1; e.t = 0; }

    const W = sumWeight(run.carried);
    let origin = e.cell, edgeRemain = 0, viaNext = false;
    if (live && e.next >= 0) {
      if (passable(e.next, W)) { origin = e.next; edgeRemain = (1 - e.t) * e.edgeTime; viaNext = true; }
      else { e.next = -1; e.t = 0; } // the way ahead just closed: step back
    }

    const now = live ? run.time : 0;
    const timeLeft = Math.max(0, settings.gate - now - edgeRemain);
    const prevRoute = run.route;
    const prevEta = run.plan ? run.plan.etaAbs : NaN;
    const prefer = live && run.plan ? new Set(run.plan.order) : null;
    const plan = planRoute(origin, live ? run.carried : [], timeLeft, prefer);

    if (live && plan.drop.length) dropLoot(plan.drop, plan);

    plan.etaAbs = now + edgeRemain + plan.eta;
    plan.edgeRemain = edgeRemain;
    run.plan = plan;
    run.route = viaNext ? [e.cell, ...plan.route] : plan.route.slice();
    run.pickups = new Set(plan.order);
    // Already standing on treasure the plan wants: take it now.
    if (live && !viaNext && plan.order[0] === e.cell && map.loot.has(e.cell)) pickup(e.cell);

    if (live && reason !== 'pickup' && reason !== 'start' && prevRoute.length > 1 && !sameRoute(prevRoute, run.route)) {
      run.replans++;
      run.rerouteFlash = 1.6;
      if (!plan.reachable) {
        log('ALERT', `No way out after ${REASON_TEXT[reason]}. Waiting for a path to open.`);
      } else {
        const d = plan.etaAbs - prevEta;
        let delta = '';
        if (Number.isFinite(d)) delta = Math.abs(d) < 0.05 ? ' · ETA unchanged' : ` · ETA ${d > 0 ? '+' : '−'}${Math.abs(d).toFixed(1)} s`;
        log('ROUTE', `Re-routed after ${REASON_TEXT[reason]}${delta}`);
      }
    }

    ui.planDirty = true;
    ui.benchDirty = true;
    ui.benchAt = performance.now() + 160;
    ui.packDirty = true;
  }

  /** First leg that actually moves (skips an instant pickup at the origin). */
  function firstLeg(plan) {
    return plan.legs.find((l) => l.from !== l.to) || null;
  }

  function sameRoute(a, b) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
    return true;
  }

  function dropLoot(keys, plan) {
    for (const k of keys) {
      const at = run.carried.indexOf(k);
      if (at >= 0) run.carried.splice(at, 1);
      run.lost.push(k);
    }
    const kg = sumWeight(keys);
    const names = keys.map((k) => ITEMS[k].name).join(', ');
    const tail = plan.atRisk ? 'Still tight.' : `ETA ${fmtSec(plan.eta)} vs ${fmtSec(plan.timeLeft)} left.`;
    log('LOOT', `Dropped ${names} (−${kg} kg) to beat the gate. ${tail}`);
    toast(`Dropped ${names} to beat the gate`, 'warn');
    addFloater(run.explorer.cell, `−${kg} kg`, C.ember);
    addRing(run.explorer.cell, C.ember, 1);
    ui.packDirty = true;
  }

  function pickup(c) {
    const k = map.loot.get(c);
    map.loot.delete(c);
    run.carried.push(k);
    const it = ITEMS[k];
    log('LOOT', `Secured ${it.name} · +${it.value} gold, ${it.weight} kg`);
    addFloater(c, `+${it.value}`, it.color);
    addRing(c, it.color, 0.9);
    markDirty('pickup', false);
    ui.packDirty = true;
  }

  function startRun() {
    if (run.dirty) replan();
    if (!run.plan || !run.plan.reachable) {
      toast('No route to the exit. Open a path first.', 'danger');
      shake(0.4);
      return;
    }
    run.snapshot = snapshot();
    run.state = 'running';
    run.time = 0;
    run.carried = [];
    run.lost = [];
    run.replans = 0;
    run.distance = 0;
    run.rng = mulberry32((world.seed || 1) * 7919 + 17);
    run.floodClock = 0;
    run.lastWaterReport = 0;
    run.chaosClock = 0;
    run.nextChaos = world.chaosEvery * 0.7;
    run.launchLootValue = totalLootValue();
    run.endReason = '';
    run.route = [];
    resetExplorer();
    run.dirtyReasons.clear();
    markDirty('start', false);
    replan();
    const p = run.plan;
    log('SYS', `Run launched · gate ${settings.gate} s · ${STRATEGIES[settings.strategy]} · ${ALGOS[settings.algo].name}`);
    if (p.order.length) log('PLAN', `Target: ${p.order.length} treasure${p.order.length > 1 ? 's' : ''} worth ${fmtGold(p.pickValue)} gold, ETA ${fmtSec(p.eta)}`);
    else log('PLAN', `Straight for the gate, ETA ${fmtSec(p.eta)}`);
    announce('Run launched');
    syncPlayButton();
  }

  function restartRun(silent) {
    if (run.snapshot) restore(run.snapshot);
    run.snapshot = null;
    run.state = 'edit';
    run.time = 0;
    run.carried = [];
    run.lost = [];
    run.rerouteFlash = 0;
    resetExplorer();
    markDirty('edit', true);
    ui.packDirty = true;
    if (!silent) log('SYS', 'Run reset. Map restored to its pre-launch state.');
    syncPlayButton();
  }

  function togglePlay() {
    if (run.state === 'edit') startRun();
    else if (run.state === 'running') { run.state = 'paused'; log('SYS', 'Paused. You can keep editing the map.'); syncPlayButton(); }
    else if (run.state === 'paused') { run.state = 'running'; log('SYS', 'Resumed'); syncPlayButton(); }
    else { closeDialog(els.resultDialog); restartRun(true); startRun(); }
  }

  function finish(success, reason) {
    if (!isLive()) return;
    run.state = success ? 'escaped' : 'failed';
    run.endReason = reason;
    const value = sumValue(run.carried);
    if (success) {
      log('SYS', `Escaped with ${fmtGold(value)} gold and ${fmtSec(settings.gate - run.time)} to spare`);
      addRing(map.exit, C.emerald, 2);
      toast('Escaped! The explorers are out.', 'ok');
    } else {
      log('ALERT', reason === 'trapped' ? 'Gate sealed. The party was cut off.' : 'Gate sealed before the party reached it.');
      shake(0.8);
    }
    announce(success ? 'The explorers escaped' : 'The gate sealed');
    syncPlayButton();
    clearTimeout(ui.resultTimer);
    ui.resultTimer = setTimeout(showResults, 950);
  }

  function stepExplorer(dt) {
    const e = run.explorer;
    for (let guard = 0; dt > 1e-9 && run.state === 'running' && guard < 64; guard++) {
      if (e.next < 0) {
        if (e.cell === map.exit) { finish(true, 'escaped'); return; }
        if (run.route[0] !== e.cell) { markDirty('edit', false); return; }
        if (run.route.length < 2) return; // trapped: wait for a path to open
        const nx = run.route[1];
        const W = sumWeight(run.carried);
        if (!passable(nx, W)) { markDirty('edit', false); return; }
        e.next = nx;
        e.t = 0;
        e.edgeTime = stepCost(nx) * (isDiagStep(e.cell, nx) ? SQRT2 : 1) * speedFactor(W);
      }
      const need = (1 - e.t) * e.edgeTime;
      if (dt >= need) { dt -= need; arrive(e.next); }
      else { e.t += dt / e.edgeTime; dt = 0; }
    }
  }

  function arrive(c) {
    const e = run.explorer;
    run.distance += isDiagStep(e.cell, c) ? SQRT2 : 1;
    e.cell = c; e.next = -1; e.t = 0;
    if (run.route[1] === c) run.route.shift();
    else markDirty('edit', false);
    if (map.loot.has(c) && run.pickups.has(c)) pickup(c);
    if (c === map.exit) finish(true, 'escaped');
  }

  function floodTick() {
    const rng = run.rng;
    const w = map.water;
    const next = w.slice();
    let changed = false;
    let submerged = -1;
    const nearRoute = (i) => run.route.some((r) => Math.abs(cx(r) - cx(i)) <= 1 && Math.abs(cy(r) - cy(i)) <= 1);
    for (let i = 0; i < N; i++) {
      const d = w[i];
      if (!d) continue;
      if (d < 3 && rng() < (d === 1 ? 0.14 : 0.07)) {
        next[i] = d + 1; changed = true;
        if (d + 1 === 3 && submerged < 0 && nearRoute(i)) submerged = i;
      }
      const x = cx(i), y = cy(i);
      for (let k = 0; k < 4; k++) {
        const nx = x + DX[k], ny = y + DY[k];
        if (nx < 0 || ny < 0 || nx >= COLS || ny >= ROWS) continue;
        const j = ny * COLS + nx;
        if (w[j] || next[j]) continue;
        const t = map.tiles[j];
        if (t === T.WALL || t === T.CHASM || t === T.BRIDGE || t === T.COLLAPSED) continue;
        if (rng() < 0.1 + 0.09 * d) { next[j] = 1; changed = true; }
      }
    }
    if (!changed) return;
    map.water.set(next);
    markDirty('water', false);
    if (submerged >= 0) log('WATER', `WL-${sensorId(submerged)} · passage beside the route submerged at ${label(submerged)}`);
    if (run.time - run.lastWaterReport >= 20) {
      run.lastWaterReport = run.time;
      let wet = 0, deep = 0;
      for (let i = 0; i < N; i++) { if (next[i]) wet++; if (next[i] >= 3) deep++; }
      log('WATER', `WL network · ${wet} tiles flooded, ${deep} impassable`);
    }
  }

  function chaosEvent() {
    const rng = run.rng;
    const e = run.explorer;
    const ahead = run.route.slice(3, 18);
    const roll = rng();
    const safe = (c) => c !== map.exit && c !== map.start && c !== e.cell && c !== e.next && !map.loot.has(c);

    if (roll < 0.5) {
      const cands = ahead.filter((c) => (map.tiles[c] === T.FLOOR || map.tiles[c] === T.RUBBLE) && safe(c));
      if (cands.length) {
        const c = cands[Math.floor(rng() * cands.length)];
        map.tiles[c] = T.COLLAPSED;
        map.water[c] = 0;
        addRing(c, C.ember, 1.6);
        shake(0.5);
        log('STRUCT', `ST-${sensorId(c)} · ceiling collapse at ${label(c)}`);
        toast(`Cave-in at ${label(c)}. Re-routing.`, 'danger');
        markDirty('collapse', true);
        return;
      }
    }

    if (roll < 0.78) {
      const all = [];
      for (let i = 0; i < N; i++) if (map.tiles[i] === T.BRIDGE) all.push(i);
      const onRoute = run.route.filter((c) => map.tiles[c] === T.BRIDGE);
      const pool = onRoute.length ? onRoute : all;
      if (pool.length) {
        const c = pool[Math.floor(rng() * pool.length)];
        const group = bridgeGroup(c);
        const old = Math.min(...group.map((g) => map.limit[g]));
        const nl = Math.floor(old * 0.5);
        const occupied = group.includes(e.cell) || group.includes(e.next);
        if (nl < 3 && !occupied) {
          group.forEach((g) => { map.tiles[g] = T.CHASM; map.limit[g] = 0; });
          addRing(c, C.danger, 1.6);
          shake(0.6);
          log('LOAD', `LC-${sensorId(c)} · bridge at ${label(c)} gave way`);
          toast('A bridge collapsed into the chasm', 'danger');
        } else {
          const v = Math.max(2, nl);
          group.forEach((g) => { map.limit[g] = v; });
          addRing(c, C.violet, 1.2);
          log('LOAD', `LC-${sensorId(c)} · bridge at ${label(c)} straining · limit ${old} → ${v} kg`);
          toast(`Bridge stress: load limit now ${v} kg`, 'warn');
        }
        markDirty('bridge', true);
        return;
      }
    }

    let cands = ahead.slice(1).filter((c) => (map.tiles[c] === T.FLOOR || map.tiles[c] === T.RUBBLE) && map.water[c] < 2 && c !== map.exit);
    if (!cands.length) {
      cands = [];
      for (let i = 0; i < N; i++) if (map.tiles[i] === T.FLOOR && !map.water[i] && i !== map.exit && i !== e.cell) cands.push(i);
    }
    if (cands.length) {
      const c = cands[Math.floor(rng() * cands.length)];
      map.water[c] = 2;
      for (let d = 0; d < 4; d++) {
        const nx = cx(c) + DX[d], ny = cy(c) + DY[d];
        if (nx < 0 || ny < 0 || nx >= COLS || ny >= ROWS) continue;
        const j = idx(nx, ny);
        if ((map.tiles[j] === T.FLOOR || map.tiles[j] === T.RUBBLE) && !map.water[j]) map.water[j] = 1;
      }
      addRing(c, C.sky, 1.4);
      log('WATER', `WL-${sensorId(c)} · spring breach at ${label(c)}`);
      toast('Water breach. The tunnel is flooding.', 'water');
      markDirty('water', false);
    }
  }

  function simUpdate(realDt) {
    let dt = Math.min(realDt, 0.1) * settings.speed;
    while (dt > 1e-9 && run.state === 'running') {
      const h = Math.min(dt, 0.05);
      dt -= h;
      run.time += h;
      run.floodClock += h;
      if (settings.flood && run.floodClock >= world.floodEvery) { run.floodClock -= world.floodEvery; floodTick(); }
      if (!settings.flood) run.floodClock = Math.min(run.floodClock, world.floodEvery);
      run.chaosClock += h;
      if (settings.chaos && run.chaosClock >= run.nextChaos) {
        run.chaosClock = 0;
        run.nextChaos = world.chaosEvery * (0.75 + run.rng() * 0.5);
        chaosEvent();
      }
      if (run.dirty) replan();
      stepExplorer(h);
      if (run.state === 'running' && run.time >= settings.gate) {
        finish(false, run.plan && run.plan.reachable ? 'gate' : 'trapped');
      }
    }
  }

  /* ======================================================================
     9. Rendering
     ====================================================================== */
  const canvas = $('#map');
  const ctx = canvas.getContext('2d');
  const staticCanvas = document.createElement('canvas');
  const sctx = staticCanvas.getContext('2d');
  let cell = 24;
  let dpr = 1;
  let animTime = 0;
  const hover = { cell: -1, show: false };

  const fx = { rings: [], floaters: [], shakeT: 0, shakeDur: 0.45, shakeMag: 0 };
  const viz = { active: false, order: [], path: [], revealed: 0, phase: 'idle', t: 0, searchDur: 1.2, pathDur: 0.6 };

  function addRing(c, color, scale = 1) { fx.rings.push({ c, color, t: 0, dur: 0.9 * scale, max: 1.3 * scale }); }
  function addFloater(c, text, color) { fx.floaters.push({ c, text, color, t: 0, dur: 1.4 }); }
  function shake(mag) { if (reducedMotion) return; fx.shakeT = fx.shakeDur; fx.shakeMag = mag; }

  function resize() {
    const frame = els.canvasFrame;
    const cs = getComputedStyle(frame);
    const w = frame.clientWidth - parseFloat(cs.paddingLeft) - parseFloat(cs.paddingRight);
    let maxH = Infinity;
    if (window.innerWidth > 920) maxH = Math.max(320, window.innerHeight - 280);
    const s = Math.max(9, Math.floor(Math.min(w / COLS, maxH / ROWS)));
    const nd = Math.min(2, window.devicePixelRatio || 1);
    if (s === cell && nd === dpr && canvas.width === s * COLS * nd) return;
    cell = s;
    dpr = nd;
    canvas.width = staticCanvas.width = s * COLS * dpr;
    canvas.height = staticCanvas.height = s * ROWS * dpr;
    canvas.style.width = `${s * COLS}px`;
    canvas.style.height = `${s * ROWS}px`;
    staticDirty = true;
  }

  /* ---- tile painters (shared by the map, tool icons and legend) ---- */
  function paintFloor(g, px, py, s, seed) {
    g.fillStyle = seed < 0.5 ? C.floor : C.floorAlt;
    g.fillRect(px, py, s, s);
    if (seed > 0.82) {
      g.fillStyle = 'rgba(255,255,255,0.022)';
      g.fillRect(px + s * (0.15 + seed * 0.3), py + s * 0.55, s * 0.14, s * 0.1);
    }
  }

  function paintWall(g, px, py, s, nb, seed) {
    g.fillStyle = C.wall;
    g.fillRect(px, py, s, s);
    g.fillStyle = seed < 0.5 ? 'rgba(255,255,255,0.02)' : 'rgba(0,0,0,0.09)';
    g.fillRect(px, py, s, s);
    const e = Math.max(1, Math.round(s * 0.14));
    const side = Math.max(1, Math.round(s * 0.08));
    if (nb(0, -1) !== T.WALL) { g.fillStyle = C.wallTop; g.fillRect(px, py, s, e); }
    if (nb(0, 1) !== T.WALL) { g.fillStyle = C.wallShadow; g.fillRect(px, py + s - e, s, e); }
    if (nb(-1, 0) !== T.WALL) { g.fillStyle = 'rgba(255,255,255,0.05)'; g.fillRect(px, py, side, s); }
    if (nb(1, 0) !== T.WALL) { g.fillStyle = 'rgba(0,0,0,0.35)'; g.fillRect(px + s - side, py, side, s); }
    if (s >= 14) {
      g.strokeStyle = 'rgba(0,0,0,0.25)';
      g.lineWidth = 1;
      g.beginPath();
      const y = Math.round(py + s * (0.42 + seed * 0.16)) + 0.5;
      g.moveTo(px, y); g.lineTo(px + s, y);
      const x = Math.round(px + s * (0.25 + seed * 0.5)) + 0.5;
      if (seed > 0.5) { g.moveTo(x, py); g.lineTo(x, y); } else { g.moveTo(x, y); g.lineTo(x, py + s); }
      g.stroke();
    }
  }

  function paintRubble(g, px, py, s, seed, i) {
    paintFloor(g, px, py, s, seed);
    for (let k = 0; k < 5; k++) {
      const hx = hash(i, k * 3 + 1), hy = hash(i, k * 3 + 2), hr = hash(i, k * 3 + 3);
      const r = s * (0.07 + hr * 0.08);
      const x = px + s * (0.18 + hx * 0.64), y = py + s * (0.18 + hy * 0.64);
      g.fillStyle = hr > 0.5 ? C.rubble : C.rubbleDark;
      g.beginPath(); g.arc(x, y, r, 0, TAU); g.fill();
      g.fillStyle = 'rgba(255,236,200,0.13)';
      g.beginPath(); g.arc(x - r * 0.3, y - r * 0.3, r * 0.42, 0, TAU); g.fill();
    }
  }

  function paintChasm(g, px, py, s, nb) {
    g.fillStyle = C.chasm;
    g.fillRect(px, py, s, s);
    const open = (t) => t !== T.CHASM && t !== T.BRIDGE;
    if (open(nb(0, -1))) {
      const gr = g.createLinearGradient(0, py, 0, py + s * 0.7);
      gr.addColorStop(0, 'rgba(92,78,58,0.55)');
      gr.addColorStop(1, 'rgba(0,0,0,0)');
      g.fillStyle = gr;
      g.fillRect(px, py, s, s * 0.7);
      g.fillStyle = 'rgba(212,175,95,0.22)';
      g.fillRect(px, py, s, 1);
    }
    if (open(nb(-1, 0))) { g.fillStyle = 'rgba(255,255,255,0.045)'; g.fillRect(px, py, 1, s); }
    if (open(nb(1, 0))) { g.fillStyle = 'rgba(255,255,255,0.045)'; g.fillRect(px + s - 1, py, 1, s); }
  }

  function paintBridge(g, px, py, s, nb) {
    paintChasm(g, px, py, s, nb);
    const walk = (t) => t !== T.CHASM && t !== T.WALL;
    const vertical = !(walk(nb(-1, 0)) || walk(nb(1, 0))) && (walk(nb(0, -1)) || walk(nb(0, 1)));
    g.save();
    if (vertical) {
      g.translate(px + s / 2, py + s / 2);
      g.rotate(Math.PI / 2);
      g.translate(-(px + s / 2), -(py + s / 2));
    }
    const slats = 3;
    const gap = Math.max(1, s * 0.07);
    const sw = (s - gap * slats) / slats;
    for (let k = 0; k < slats; k++) {
      const x = px + gap / 2 + k * (sw + gap);
      g.fillStyle = k % 2 ? C.plankAlt : C.plank;
      g.fillRect(x, py + s * 0.2, sw, s * 0.6);
      g.fillStyle = 'rgba(0,0,0,0.28)';
      g.fillRect(x, py + s * 0.74, sw, Math.max(1, s * 0.06));
      g.fillStyle = 'rgba(255,230,180,0.12)';
      g.fillRect(x, py + s * 0.2, sw, Math.max(1, s * 0.05));
    }
    g.strokeStyle = C.rope;
    g.lineWidth = Math.max(1, s * 0.06);
    g.beginPath();
    g.moveTo(px, py + s * 0.19); g.lineTo(px + s, py + s * 0.19);
    g.moveTo(px, py + s * 0.81); g.lineTo(px + s, py + s * 0.81);
    g.stroke();
    g.restore();
  }

  function paintCollapsed(g, px, py, s, i) {
    g.fillStyle = C.rubbleBase;
    g.fillRect(px, py, s, s);
    for (let k = 0; k < 4; k++) {
      const ox = px + s * (0.22 + hash(i, k * 5 + 1) * 0.56);
      const oy = py + s * (0.22 + hash(i, k * 5 + 2) * 0.56);
      const r = s * (0.16 + hash(i, k * 5 + 3) * 0.12);
      g.beginPath();
      for (let v = 0; v < 6; v++) {
        const a = (v / 6) * TAU + hash(i, k * 5 + 4);
        const rr = r * (0.75 + hash(i, k * 11 + v) * 0.4);
        const x = ox + Math.cos(a) * rr, y = oy + Math.sin(a) * rr * 0.8;
        if (v) g.lineTo(x, y); else g.moveTo(x, y);
      }
      g.closePath();
      g.fillStyle = k % 2 ? C.rock : C.rockLight;
      g.fill();
      g.strokeStyle = 'rgba(0,0,0,0.4)';
      g.lineWidth = 1;
      g.stroke();
    }
    g.strokeStyle = 'rgba(232,116,59,0.6)';
    g.lineWidth = Math.max(1, s * 0.05);
    g.beginPath();
    g.moveTo(px + s * 0.1, py + s * 0.2);
    g.lineTo(px + s * 0.4, py + s * 0.45);
    g.lineTo(px + s * 0.35, py + s * 0.65);
    g.lineTo(px + s * 0.75, py + s * 0.9);
    g.moveTo(px + s * 0.4, py + s * 0.45);
    g.lineTo(px + s * 0.8, py + s * 0.3);
    g.stroke();
  }

  function paintWaterCell(g, i, px, py, s, d, time) {
    g.fillStyle = WATER_FILL[d];
    g.fillRect(px, py, s, s);
    const ph = time * 1.7 + hash(i, 7) * TAU;
    const a = 0.1 + 0.08 * Math.sin(ph);
    g.strokeStyle = `rgba(190,230,255,${a.toFixed(3)})`;
    g.lineWidth = Math.max(1, s * 0.05);
    const y = py + s * (0.42 + 0.12 * Math.sin(ph * 0.7));
    g.beginPath();
    g.moveTo(px + s * 0.16, y);
    g.quadraticCurveTo(px + s * 0.4, y - s * 0.09, px + s * 0.64, y);
    g.stroke();
    if (d === 3) {
      g.strokeStyle = 'rgba(160,200,255,0.12)';
      g.beginPath();
      g.moveTo(px, py + s); g.lineTo(px + s, py);
      g.moveTo(px, py + s * 0.5); g.lineTo(px + s * 0.5, py);
      g.moveTo(px + s * 0.5, py + s); g.lineTo(px + s, py + s * 0.5);
      g.stroke();
    }
  }

  function paintLoot(g, key, x, y, s, alpha = 1) {
    const it = ITEMS[key];
    const r = s * 0.3;
    g.save();
    g.globalAlpha = alpha;
    const gr = g.createRadialGradient(x, y, 0, x, y, s * 0.62);
    gr.addColorStop(0, rgba(it.color, 0.4));
    gr.addColorStop(1, rgba(it.color, 0));
    g.fillStyle = gr;
    g.fillRect(x - s * 0.62, y - s * 0.62, s * 1.24, s * 1.24);
    g.lineJoin = 'round';
    g.lineWidth = Math.max(0.8, s * 0.035);

    if (it.shape === 'gem') {
      const outline = () => {
        g.beginPath();
        g.moveTo(x - r, y - r * 0.25);
        g.lineTo(x - r * 0.5, y - r * 0.8);
        g.lineTo(x + r * 0.5, y - r * 0.8);
        g.lineTo(x + r, y - r * 0.25);
        g.lineTo(x, y + r * 0.95);
        g.closePath();
      };
      outline(); g.fillStyle = it.color; g.fill();
      g.fillStyle = 'rgba(255,255,255,0.32)';
      g.beginPath();
      g.moveTo(x - r * 0.5, y - r * 0.8); g.lineTo(x + r * 0.1, y - r * 0.8);
      g.lineTo(x - r * 0.15, y - r * 0.25); g.lineTo(x - r, y - r * 0.25);
      g.closePath(); g.fill();
      g.fillStyle = 'rgba(0,0,0,0.18)';
      g.beginPath();
      g.moveTo(x + r * 0.2, y - r * 0.25); g.lineTo(x + r, y - r * 0.25); g.lineTo(x, y + r * 0.95);
      g.closePath(); g.fill();
      g.strokeStyle = 'rgba(255,255,255,0.45)';
      g.beginPath();
      g.moveTo(x - r, y - r * 0.25); g.lineTo(x + r, y - r * 0.25);
      g.moveTo(x - r * 0.2, y - r * 0.25); g.lineTo(x, y + r * 0.95);
      g.stroke();
      outline(); g.strokeStyle = 'rgba(0,0,0,0.5)'; g.stroke();
    } else if (it.shape === 'crown') {
      g.beginPath();
      g.moveTo(x - r, y + r * 0.6);
      g.lineTo(x - r, y - r * 0.4);
      g.lineTo(x - r * 0.5, y + r * 0.05);
      g.lineTo(x, y - r * 0.8);
      g.lineTo(x + r * 0.5, y + r * 0.05);
      g.lineTo(x + r, y - r * 0.4);
      g.lineTo(x + r, y + r * 0.6);
      g.closePath();
      g.fillStyle = it.color; g.fill();
      g.strokeStyle = 'rgba(0,0,0,0.5)'; g.stroke();
      g.fillStyle = 'rgba(0,0,0,0.25)';
      g.fillRect(x - r, y + r * 0.3, r * 2, r * 0.3);
      g.fillStyle = '#f43f5e'; g.beginPath(); g.arc(x, y + r * 0.45, r * 0.13, 0, TAU); g.fill();
      g.fillStyle = '#60a5fa'; g.beginPath(); g.arc(x - r * 0.55, y + r * 0.45, r * 0.1, 0, TAU); g.arc(x + r * 0.55, y + r * 0.45, r * 0.1, 0, TAU); g.fill();
    } else if (it.shape === 'coins') {
      for (let k = 0; k < 3; k++) {
        const yy = y + r * 0.55 - k * r * 0.4;
        g.fillStyle = '#7f8898';
        g.beginPath(); g.ellipse(x, yy + r * 0.12, r * 0.85, r * 0.36, 0, 0, TAU); g.fill();
        g.fillStyle = it.color;
        g.beginPath(); g.ellipse(x, yy, r * 0.85, r * 0.36, 0, 0, TAU); g.fill();
        g.strokeStyle = 'rgba(0,0,0,0.35)'; g.stroke();
      }
      g.strokeStyle = 'rgba(255,255,255,0.5)';
      g.beginPath(); g.ellipse(x, y - r * 0.25, r * 0.45, r * 0.16, 0, Math.PI * 1.1, Math.PI * 1.9); g.stroke();
    } else if (it.shape === 'scroll') {
      g.fillStyle = it.color;
      g.fillRect(x - r * 0.7, y - r * 0.55, r * 1.4, r * 1.1);
      g.strokeStyle = 'rgba(0,0,0,0.4)'; g.strokeRect(x - r * 0.7, y - r * 0.55, r * 1.4, r * 1.1);
      g.fillStyle = '#b8955a';
      g.beginPath(); g.ellipse(x - r * 0.75, y, r * 0.18, r * 0.62, 0, 0, TAU); g.fill(); g.stroke();
      g.beginPath(); g.ellipse(x + r * 0.75, y, r * 0.18, r * 0.62, 0, 0, TAU); g.fill(); g.stroke();
      g.strokeStyle = 'rgba(90,64,30,0.6)';
      g.beginPath();
      for (let k = -1; k <= 1; k++) { g.moveTo(x - r * 0.4, y + k * r * 0.28); g.lineTo(x + r * 0.4, y + k * r * 0.28); }
      g.stroke();
    } else if (it.shape === 'idol') {
      g.fillStyle = it.color;
      g.beginPath();
      g.moveTo(x - r * 0.38, y - r * 0.1);
      g.lineTo(x + r * 0.38, y - r * 0.1);
      g.lineTo(x + r * 0.62, y + r * 0.72);
      g.lineTo(x - r * 0.62, y + r * 0.72);
      g.closePath(); g.fill();
      g.strokeStyle = 'rgba(0,0,0,0.5)'; g.stroke();
      g.beginPath(); g.arc(x, y - r * 0.48, r * 0.38, 0, TAU); g.fill(); g.stroke();
      g.fillStyle = '#7a4b12';
      g.fillRect(x - r * 0.72, y + r * 0.72, r * 1.44, r * 0.22);
      g.fillStyle = '#3a2208';
      g.beginPath(); g.arc(x - r * 0.14, y - r * 0.5, r * 0.06, 0, TAU); g.arc(x + r * 0.14, y - r * 0.5, r * 0.06, 0, TAU); g.fill();
      g.fillStyle = 'rgba(255,255,255,0.4)';
      g.beginPath(); g.arc(x - r * 0.15, y - r * 0.62, r * 0.1, 0, TAU); g.fill();
    }
    g.restore();
  }

  function paintExplorer(g, x, y, s, time, load) {
    const pulse = 0.5 + 0.5 * Math.sin(time * 4);
    const glow = g.createRadialGradient(x, y, 0, x, y, s * 0.9);
    glow.addColorStop(0, 'rgba(232,116,59,0.38)');
    glow.addColorStop(1, 'rgba(232,116,59,0)');
    g.fillStyle = glow;
    g.fillRect(x - s * 0.9, y - s * 0.9, s * 1.8, s * 1.8);
    g.strokeStyle = `rgba(243,210,127,${(0.25 + 0.3 * pulse).toFixed(3)})`;
    g.lineWidth = Math.max(1, s * 0.05);
    g.beginPath(); g.arc(x, y, s * (0.42 + 0.06 * pulse), 0, TAU); g.stroke();
    if (load > 0) {
      g.strokeStyle = 'rgba(255,255,255,0.12)';
      g.lineWidth = Math.max(1.5, s * 0.08);
      g.beginPath(); g.arc(x, y, s * 0.34, 0, TAU); g.stroke();
      g.strokeStyle = load > 0.75 ? C.ember : C.goldBright;
      g.beginPath(); g.arc(x, y, s * 0.34, -Math.PI / 2, -Math.PI / 2 + TAU * Math.min(1, load)); g.stroke();
    }
    const core = g.createRadialGradient(x - s * 0.07, y - s * 0.08, 0, x, y, s * 0.26);
    core.addColorStop(0, '#fffaf0');
    core.addColorStop(0.45, '#f6c86a');
    core.addColorStop(1, '#e8743b');
    g.fillStyle = core;
    g.beginPath(); g.arc(x, y, s * 0.24, 0, TAU); g.fill();
  }

  function paintCamp(g, px, py, s, dim) {
    const x = px + s / 2, y = py + s / 2;
    g.save();
    g.globalAlpha = dim ? 0.55 : 1;
    g.fillStyle = 'rgba(63,208,160,0.13)';
    g.strokeStyle = 'rgba(63,208,160,0.9)';
    g.lineWidth = Math.max(1.2, s * 0.06);
    g.beginPath();
    g.moveTo(x, y - s * 0.38); g.lineTo(x + s * 0.38, y); g.lineTo(x, y + s * 0.38); g.lineTo(x - s * 0.38, y);
    g.closePath(); g.fill(); g.stroke();
    if (dim) {
      g.fillStyle = 'rgba(63,208,160,0.9)';
      g.beginPath(); g.arc(x, y, s * 0.08, 0, TAU); g.fill();
    }
    g.restore();
  }

  function paintGate(g, px, py, s, time, closeFrac, mode) {
    const x = px + s / 2;
    const left = px + s * 0.17, right = px + s * 0.83;
    const top = py + s * 0.1, bottom = py + s * 0.9;
    const rad = (right - left) / 2;
    const springY = top + rad;
    const tone = mode === 'escaped' ? C.emerald : mode === 'failed' ? C.danger : C.goldBright;
    const pulse = 0.5 + 0.5 * Math.sin(time * 2.4);
    const glow = g.createRadialGradient(x, py + s / 2, 0, x, py + s / 2, s * 1.1);
    glow.addColorStop(0, rgba(tone, 0.22 + 0.12 * pulse));
    glow.addColorStop(1, rgba(tone, 0));
    g.fillStyle = glow;
    g.fillRect(px - s * 0.6, py - s * 0.6, s * 2.2, s * 2.2);

    const arch = () => {
      g.beginPath();
      g.moveTo(left, bottom);
      g.lineTo(left, springY);
      g.arc(x, springY, rad, Math.PI, 0);
      g.lineTo(right, bottom);
      g.closePath();
    };
    arch();
    const light = g.createLinearGradient(0, top, 0, bottom);
    light.addColorStop(0, rgba(tone, 0.55 * (1 - closeFrac) + 0.08));
    light.addColorStop(1, 'rgba(10,10,12,0.95)');
    g.fillStyle = light;
    g.fill();

    if (closeFrac > 0.001) {
      g.save();
      arch(); g.clip();
      const barBottom = top + (bottom - top) * closeFrac;
      g.strokeStyle = mode === 'failed' ? C.danger : '#9aa3b2';
      g.lineWidth = Math.max(1, s * 0.06);
      g.beginPath();
      for (let k = 1; k <= 3; k++) {
        const bx = left + ((right - left) * k) / 4;
        g.moveTo(bx, top - 2); g.lineTo(bx, barBottom);
      }
      g.moveTo(left, barBottom - 1); g.lineTo(right, barBottom - 1);
      g.stroke();
      g.restore();
    }
    arch();
    g.strokeStyle = tone;
    g.lineWidth = Math.max(1.4, s * 0.08);
    g.stroke();
    g.fillStyle = tone;
    g.fillRect(left - s * 0.06, bottom - Math.max(1, s * 0.06), right - left + s * 0.12, Math.max(1.5, s * 0.08));
  }

  /* ---- static layer ---- */
  function nbOf(i) {
    const x = cx(i), y = cy(i);
    return (dx, dy) => {
      const nx = x + dx, ny = y + dy;
      if (nx < 0 || ny < 0 || nx >= COLS || ny >= ROWS) return T.WALL;
      return map.tiles[ny * COLS + nx];
    };
  }

  function drawStatic() {
    staticDirty = false;
    const g = sctx, s = cell;
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.clearRect(0, 0, COLS * s, ROWS * s);
    for (let i = 0; i < N; i++) {
      const px = cx(i) * s, py = cy(i) * s, t = map.tiles[i], seed = hash(i, 1);
      const nb = nbOf(i);
      if (t === T.FLOOR) paintFloor(g, px, py, s, seed);
      else if (t === T.WALL) paintWall(g, px, py, s, nb, seed);
      else if (t === T.RUBBLE) paintRubble(g, px, py, s, seed, i);
      else if (t === T.CHASM) paintChasm(g, px, py, s, nb);
      else if (t === T.BRIDGE) paintBridge(g, px, py, s, nb);
      else if (t === T.COLLAPSED) paintCollapsed(g, px, py, s, i);
    }
    // grid hairlines over walkable ground
    g.fillStyle = 'rgba(255,255,255,0.028)';
    for (let i = 0; i < N; i++) {
      const t = map.tiles[i];
      if (t === T.WALL || t === T.CHASM || t === T.BRIDGE) continue;
      const px = cx(i) * s, py = cy(i) * s;
      g.fillRect(px + s - 1, py, 1, s);
      g.fillRect(px, py + s - 1, s, 1);
    }
    drawBridgeLabels(g, s);
  }

  function drawBridgeLabels(g, s) {
    if (s < 13) return;
    const seen = new Uint8Array(N);
    g.textAlign = 'center';
    g.textBaseline = 'middle';
    const fs = Math.max(8, Math.round(s * 0.34));
    g.font = `600 ${fs}px "JetBrains Mono", ui-monospace, monospace`;
    for (let i = 0; i < N; i++) {
      if (map.tiles[i] !== T.BRIDGE || seen[i]) continue;
      const group = bridgeGroup(i);
      let sx = 0, sy = 0, lim = Infinity;
      for (const c of group) { seen[c] = 1; sx += cx(c); sy += cy(c); lim = Math.min(lim, map.limit[c]); }
      const x = (sx / group.length + 0.5) * s, y = (sy / group.length + 0.5) * s;
      const text = `${Math.round(lim)}kg`;
      const w = g.measureText(text).width + fs * 0.9, h = fs * 1.5;
      g.fillStyle = 'rgba(8,9,13,0.88)';
      g.strokeStyle = 'rgba(212,175,95,0.7)';
      g.lineWidth = 1;
      roundRect(g, x - w / 2, y - h / 2, w, h, h / 2);
      g.fill(); g.stroke();
      g.fillStyle = C.goldBright;
      g.fillText(text, x, y + 0.5);
    }
  }

  function roundRect(g, x, y, w, h, r) {
    g.beginPath();
    g.moveTo(x + r, y);
    g.arcTo(x + w, y, x + w, y + h, r);
    g.arcTo(x + w, y + h, x, y + h, r);
    g.arcTo(x, y + h, x, y, r);
    g.arcTo(x, y, x + w, y, r);
    g.closePath();
  }

  /* ---- dynamic layers ---- */
  function center(i) { return [(cx(i) + 0.5) * cell, (cy(i) + 0.5) * cell]; }

  function drawWater(g, s) {
    for (let i = 0; i < N; i++) {
      const d = map.water[i];
      if (!d) continue;
      const px = cx(i) * s, py = cy(i) * s;
      paintWaterCell(g, i, px, py, s, d, animTime);
      const x = cx(i), y = cy(i);
      g.fillStyle = 'rgba(200,236,255,0.22)';
      if (y > 0 && !map.water[i - COLS] && map.tiles[i - COLS] !== T.WALL) g.fillRect(px, py, s, 1);
      if (y < ROWS - 1 && !map.water[i + COLS] && map.tiles[i + COLS] !== T.WALL) g.fillRect(px, py + s - 1, s, 1);
      if (x > 0 && !map.water[i - 1] && map.tiles[i - 1] !== T.WALL) g.fillRect(px, py, 1, s);
      if (x < COLS - 1 && !map.water[i + 1] && map.tiles[i + 1] !== T.WALL) g.fillRect(px + s - 1, py, 1, s);
    }
  }

  function drawSearch(g, s) {
    let order = null, count = 0, alphaK = 1;
    if (viz.active) {
      order = viz.order;
      count = viz.phase === 'search' ? viz.revealed : order.length;
      if (viz.phase === 'fade') alphaK = Math.max(0, 1 - viz.t / 0.5);
    } else if (settings.heat && run.plan && run.plan.first) {
      order = run.plan.first.order;
      count = order.length;
      alphaK = 0.75;
    }
    if (!order || !count) return;
    const n = order.length;
    for (let k = 0; k < count; k++) {
      const c = order[k], f = n > 1 ? k / (n - 1) : 0;
      const r = Math.round(45 + (232 - 45) * f), gg = Math.round(212 + (116 - 212) * f), b = Math.round(191 + (59 - 191) * f);
      const fresh = viz.active && viz.phase === 'search' && count - k < 14;
      g.fillStyle = `rgba(${r},${gg},${b},${((fresh ? 0.55 : 0.26) * alphaK).toFixed(3)})`;
      g.fillRect(cx(c) * s + 1, cy(c) * s + 1, s - 2, s - 2);
    }
    if (viz.active && viz.phase !== 'search' && viz.path.length > 1) {
      const frac = viz.phase === 'path' ? easeInOut(Math.min(1, viz.t / viz.pathDur)) : 1;
      const upto = Math.max(1, Math.floor(frac * (viz.path.length - 1)));
      g.save();
      g.globalAlpha = alphaK;
      g.strokeStyle = 'rgba(160,255,230,0.95)';
      g.lineWidth = Math.max(2, s * 0.14);
      g.lineCap = 'round'; g.lineJoin = 'round';
      g.beginPath();
      for (let k = 0; k <= upto; k++) {
        const [x, y] = center(viz.path[k]);
        if (k) g.lineTo(x, y); else g.moveTo(x, y);
      }
      g.stroke();
      g.restore();
    }
  }

  function drawOverloadedBridges(g, s) {
    if (!isLive()) return;
    const W = sumWeight(run.carried);
    if (!W) return;
    g.fillStyle = 'rgba(239,91,91,0.22)';
    g.strokeStyle = 'rgba(239,91,91,0.7)';
    g.lineWidth = 1;
    for (let i = 0; i < N; i++) {
      if (map.tiles[i] !== T.BRIDGE || map.limit[i] >= W) continue;
      g.fillRect(cx(i) * s, cy(i) * s, s, s);
      g.strokeRect(cx(i) * s + 0.5, cy(i) * s + 0.5, s - 1, s - 1);
    }
  }

  function drawRoute(g, s) {
    const r = run.route;
    if (!r || r.length < 2) return;
    if (viz.active && viz.phase === 'search') return;
    const live = isLive() || isFinished();
    const pts = [];
    if (live) pts.push([(run.explorer.rx + 0.5) * s, (run.explorer.ry + 0.5) * s]);
    else pts.push(center(r[0]));
    for (let k = 1; k < r.length; k++) pts.push(center(r[k]));
    const firstStop = run.plan && run.plan.order.length ? r.indexOf(run.plan.order[0]) : -1;
    const split = firstStop > 0 ? firstStop : pts.length - 1;

    g.save();
    g.lineCap = 'round';
    g.lineJoin = 'round';
    const stroke = (from, to, alpha) => {
      if (to <= from) return;
      g.beginPath();
      g.moveTo(pts[from][0], pts[from][1]);
      for (let k = from + 1; k <= to; k++) g.lineTo(pts[k][0], pts[k][1]);
      g.setLineDash([]);
      g.strokeStyle = `rgba(212,175,95,${(0.16 * alpha).toFixed(3)})`;
      g.lineWidth = s * 0.5;
      g.stroke();
      g.strokeStyle = `rgba(243,210,127,${(0.9 * alpha).toFixed(3)})`;
      g.lineWidth = Math.max(2, s * 0.11);
      g.stroke();
      if (!reducedMotion) {
        g.setLineDash([s * 0.16, s * 0.44]);
        g.lineDashOffset = -animTime * s * 1.6;
        g.strokeStyle = `rgba(255,250,232,${(0.95 * alpha).toFixed(3)})`;
        g.lineWidth = Math.max(1.5, s * 0.07);
        g.stroke();
      }
    };
    stroke(split, pts.length - 1, 0.5);
    stroke(0, split, 1);
    g.restore();
  }

  function drawMarkers(g, s) {
    const live = isLive() || isFinished();
    const e = run.explorer;
    paintCamp(g, cx(map.start) * s, cy(map.start) * s, s, live && e.cell !== map.start);
    const closeFrac = live ? clamp(run.time / settings.gate, 0, 1) : 0;
    paintGate(g, cx(map.exit) * s, cy(map.exit) * s, s, animTime, run.state === 'escaped' ? 0 : closeFrac, run.state);
  }

  function drawLoot(g, s) {
    const order = run.plan ? run.plan.order : [];
    for (const [c, key] of map.loot) {
      const planned = run.pickups.has(c);
      const bob = reducedMotion ? 0 : Math.sin(animTime * 2.2 + hash(c, 3) * TAU) * s * 0.04;
      const [x, y] = center(c);
      paintLoot(g, key, x, y + bob, s, planned ? 1 : 0.5);
      if (planned && s >= 12) {
        const n = order.indexOf(c) + 1;
        const bx = x + s * 0.32, by = y - s * 0.32, br = Math.max(5, s * 0.2);
        g.fillStyle = C.ember;
        g.beginPath(); g.arc(bx, by, br, 0, TAU); g.fill();
        g.strokeStyle = '#08090d'; g.lineWidth = 1.5; g.stroke();
        g.fillStyle = '#fff';
        g.font = `700 ${Math.round(br * 1.15)}px "JetBrains Mono", ui-monospace, monospace`;
        g.textAlign = 'center'; g.textBaseline = 'middle';
        g.fillText(String(n), bx, by + 0.5);
      }
    }
  }

  function drawExplorer(g, s) {
    const e = run.explorer;
    const live = isLive() || isFinished();
    for (let k = 0; k < run.trail.length; k++) {
      const p = run.trail[k], a = (k + 1) / run.trail.length;
      g.fillStyle = `rgba(243,180,100,${(a * 0.28).toFixed(3)})`;
      g.beginPath(); g.arc((p.x + 0.5) * s, (p.y + 0.5) * s, s * 0.12 * a + 1, 0, TAU); g.fill();
    }
    if (run.state === 'escaped' && e.cell === map.exit) return;
    const load = live ? sumWeight(run.carried) / CAPACITY : 0;
    paintExplorer(g, (e.rx + 0.5) * s, (e.ry + 0.5) * s, s, animTime, load);
  }

  function drawFx(g, s, dt) {
    for (let k = fx.rings.length - 1; k >= 0; k--) {
      const r = fx.rings[k];
      r.t += dt;
      const f = r.t / r.dur;
      if (f >= 1) { fx.rings.splice(k, 1); continue; }
      const [x, y] = center(r.c);
      g.strokeStyle = rgba(r.color, (1 - f) * 0.9);
      g.lineWidth = Math.max(1.5, s * 0.1 * (1 - f));
      g.beginPath(); g.arc(x, y, s * (0.3 + f * r.max), 0, TAU); g.stroke();
    }
    for (let k = fx.floaters.length - 1; k >= 0; k--) {
      const f0 = fx.floaters[k];
      f0.t += dt;
      const f = f0.t / f0.dur;
      if (f >= 1) { fx.floaters.splice(k, 1); continue; }
      const [x, y] = center(f0.c);
      g.save();
      g.globalAlpha = 1 - f * f;
      g.font = `700 ${Math.max(11, Math.round(s * 0.5))}px Manrope, system-ui, sans-serif`;
      g.textAlign = 'center'; g.textBaseline = 'middle';
      g.lineWidth = 3; g.strokeStyle = 'rgba(8,9,13,0.85)';
      g.strokeText(f0.text, x, y - s * 0.5 - f * s * 1.1);
      g.fillStyle = f0.color;
      g.fillText(f0.text, x, y - s * 0.5 - f * s * 1.1);
      g.restore();
    }
  }

  function drawHover(g, s) {
    if (!hover.show || hover.cell < 0) return;
    const i = hover.cell, px = cx(i) * s, py = cy(i) * s;
    const erase = settings.tool === 'erase';
    g.strokeStyle = erase ? 'rgba(239,91,91,0.9)' : 'rgba(243,210,127,0.85)';
    g.lineWidth = 1.5;
    g.strokeRect(px + 0.75, py + 0.75, s - 1.5, s - 1.5);
    g.fillStyle = erase ? 'rgba(239,91,91,0.1)' : 'rgba(243,210,127,0.08)';
    g.fillRect(px, py, s, s);
  }

  function render(dt) {
    const s = cell;
    if (staticDirty) drawStatic();
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, COLS * s, ROWS * s);
    ctx.save();
    if (fx.shakeT > 0) {
      fx.shakeT = Math.max(0, fx.shakeT - dt);
      const m = fx.shakeMag * s * 0.22 * (fx.shakeT / fx.shakeDur);
      ctx.translate((Math.random() - 0.5) * 2 * m, (Math.random() - 0.5) * 2 * m);
    }
    ctx.drawImage(staticCanvas, 0, 0, COLS * s, ROWS * s);
    drawWater(ctx, s);
    drawSearch(ctx, s);
    drawOverloadedBridges(ctx, s);
    drawRoute(ctx, s);
    drawMarkers(ctx, s);
    drawLoot(ctx, s);
    drawExplorer(ctx, s);
    drawFx(ctx, s, dt);
    ctx.restore();
    drawHover(ctx, s);
  }

  /* ======================================================================
     10. Interface
     ====================================================================== */
  const els = {
    canvasFrame: $('#canvasFrame'), tooltip: $('#tooltip'),
    scenarioSelect: $('#scenarioSelect'), scenarioName: $('#scenarioName'),
    statusPill: $('#statusPill'), statusText: $('#statusText'),
    mGate: $('#mGate'), mEta: $('#mEta'), mMargin: $('#mMargin'), mHaul: $('#mHaul'),
    gatebarFill: $('#gatebarFill'),
    btnPlay: $('#btnPlay'), playIcon: $('#playIcon'), playLabel: $('#playLabel'),
    btnRestart: $('#btnRestart'), btnVisualize: $('#btnVisualize'),
    btnGenerate: $('#btnGenerate'), btnUndo: $('#btnUndo'), btnRedo: $('#btnRedo'), btnClear: $('#btnClear'),
    btnShare: $('#btnShare'), btnExport: $('#btnExport'), btnImport: $('#btnImport'), fileImport: $('#fileImport'),
    btnHelp: $('#btnHelp'),
    tools: $('#tools'), toolHint: $('#toolHint'),
    bridgeRange: $('#bridgeRange'), bridgeOut: $('#bridgeOut'), floodSeg: $('#floodSeg'), lootSelect: $('#lootSelect'),
    algoSeg: $('#algoSeg'), strategySeg: $('#strategySeg'), speedSeg: $('#speedSeg'),
    gateRange: $('#gateRange'), gateOut: $('#gateOut'),
    tgFlood: $('#tgFlood'), tgChaos: $('#tgChaos'), tgDiag: $('#tgDiag'), tgHeat: $('#tgHeat'),
    legend: $('#legend'),
    gateRing: $('#gateRing'), ringFg: $('#ringFg'), ringTime: $('#ringTime'),
    sEta: $('#sEta'), sMargin: $('#sMargin'), sReplans: $('#sReplans'),
    packWeight: $('#packWeight'), packSpeed: $('#packSpeed'), packMeter: $('#packMeter'), packValue: $('#packValue'),
    carriedList: $('#carriedList'),
    planSummary: $('#planSummary'), planList: $('#planList'), benchBody: $('#benchBody'),
    log: $('#log'),
    sbAlgo: $('#sbAlgo'), sbMode: $('#sbMode'), sbSeed: $('#sbSeed'), sbFps: $('#sbFps'),
    toasts: $('#toasts'), srLive: $('#srLive'),
    helpDialog: $('#helpDialog'), helpDontShow: $('#helpDontShow'),
    resultDialog: $('#resultDialog'), resultEyebrow: $('#resultEyebrow'), resultTitle: $('#resultTitle'),
    resultStars: $('#resultStars'), resultLead: $('#resultLead'), resultStats: $('#resultStats'), resultLoot: $('#resultLoot'),
  };

  const ui = {
    planDirty: true, benchDirty: true, benchAt: 0, packDirty: true,
    hudClock: 0, lastStatus: '', resultTimer: 0, saveTimer: 0,
    fpsFrames: 0, fpsClock: 0,
  };

  const RING_LEN = 2 * Math.PI * 60;
  const undoStack = [];
  const redoStack = [];

  function announce(msg) { els.srLive.textContent = msg; }

  function log(tag, msg) {
    const li = document.createElement('li');
    li.className = `t-${tag.toLowerCase()}`;
    const time = run.state === 'edit' ? '--:--' : fmtTime(run.time);
    li.innerHTML = `<time>T+${time}</time><b>${tag}</b><span>${escapeHtml(msg)}</span>`;
    els.log.prepend(li);
    while (els.log.children.length > 80) els.log.lastElementChild.remove();
  }

  function toast(msg, type = 'info', ms = 3200) {
    const el = document.createElement('div');
    el.className = `toast toast-${type}`;
    el.setAttribute('role', 'status');
    el.innerHTML = `<span class="toast-dot"></span><span>${escapeHtml(msg)}</span>`;
    els.toasts.append(el);
    while (els.toasts.children.length > 4) els.toasts.firstElementChild.remove();
    requestAnimationFrame(() => requestAnimationFrame(() => el.classList.add('show')));
    setTimeout(() => {
      el.classList.remove('show');
      setTimeout(() => el.remove(), 400);
    }, ms);
  }

  function drawIcon(cv, kind, size) {
    const d = Math.min(2, window.devicePixelRatio || 1);
    cv.width = size * d;
    cv.height = size * d;
    cv.style.width = `${size}px`;
    cv.style.height = `${size}px`;
    const g = cv.getContext('2d');
    g.setTransform(d, 0, 0, d, 0, 0);
    const s = size;
    const floorAround = () => T.FLOOR;
    switch (kind) {
      case 'floor': paintFloor(g, 0, 0, s, 0.2); break;
      case 'wall': paintWall(g, 0, 0, s, floorAround, 0.3); break;
      case 'rubble': paintRubble(g, 0, 0, s, 0.2, 77); break;
      case 'flood':
      case 'water1': paintFloor(g, 0, 0, s, 0.2); paintWaterCell(g, 5, 0, 0, s, 1, 0.4); break;
      case 'water2': paintFloor(g, 0, 0, s, 0.2); paintWaterCell(g, 5, 0, 0, s, 2, 0.4); break;
      case 'water3': paintFloor(g, 0, 0, s, 0.2); paintWaterCell(g, 5, 0, 0, s, 3, 0.4); break;
      case 'chasm': paintChasm(g, 0, 0, s, (dx, dy) => (dy < 0 ? T.FLOOR : T.CHASM)); break;
      case 'bridge': paintBridge(g, 0, 0, s, (dx) => (dx !== 0 ? T.FLOOR : T.CHASM)); break;
      case 'collapse': paintCollapsed(g, 0, 0, s, 31); break;
      case 'loot': paintFloor(g, 0, 0, s, 0.2); paintLoot(g, 'amulet', s / 2, s / 2 + 1, s * 1.15); break;
      case 'start': paintFloor(g, 0, 0, s, 0.2); paintExplorer(g, s / 2, s / 2, s * 1.1, 0.6, 0); break;
      case 'exit': paintFloor(g, 0, 0, s, 0.2); paintGate(g, 0, 0, s, 0.5, 0, 'edit'); break;
      case 'erase':
        paintFloor(g, 0, 0, s, 0.2);
        g.strokeStyle = C.danger; g.lineWidth = 2; g.lineCap = 'round';
        g.beginPath(); g.moveTo(s * 0.3, s * 0.3); g.lineTo(s * 0.7, s * 0.7); g.moveTo(s * 0.7, s * 0.3); g.lineTo(s * 0.3, s * 0.7); g.stroke();
        break;
      default: break;
    }
  }

  function buildTools() {
    const frag = document.createDocumentFragment();
    TOOLS.forEach((t) => {
      const b = document.createElement('button');
      b.type = 'button';
      b.className = 'tool';
      b.dataset.tool = t.id;
      b.title = `${t.label} (${t.key})`;
      b.setAttribute('aria-pressed', 'false');
      const cv = document.createElement('canvas');
      drawIcon(cv, t.id, 28);
      const name = document.createElement('span');
      name.className = 'tool-name';
      name.textContent = t.label;
      const key = document.createElement('span');
      key.className = 'tool-key';
      key.textContent = t.key;
      b.append(cv, name, key);
      b.addEventListener('click', () => selectTool(t.id));
      frag.append(b);
    });
    els.tools.append(frag);
  }

  function buildLegend() {
    const rows = [
      ['floor', 'Floor', '1'],
      ['bridge', 'Rope bridge · load limit', '2'],
      ['rubble', 'Rubble', '3'],
      ['water1', 'Shallow water', '+2'],
      ['water2', 'Deep water', '+5'],
      ['water3', 'Submerged', 'blocked'],
      ['wall', 'Wall', 'blocked'],
      ['chasm', 'Chasm', 'blocked'],
      ['collapse', 'Cave-in', 'blocked'],
    ];
    const frag = document.createDocumentFragment();
    rows.forEach(([kind, name, cost]) => {
      const li = document.createElement('li');
      const cv = document.createElement('canvas');
      drawIcon(cv, kind, 22);
      const span = document.createElement('span');
      span.textContent = name;
      const c = document.createElement('span');
      c.className = `cost${cost === 'blocked' ? ' blocked' : ''}`;
      c.textContent = cost;
      li.append(cv, span, c);
      frag.append(li);
    });
    els.legend.append(frag);
  }

  function buildSeg(el, options, current, onPick) {
    el.innerHTML = '';
    options.forEach(([value, text, title]) => {
      const b = document.createElement('button');
      b.type = 'button';
      b.setAttribute('role', 'radio');
      b.dataset.value = String(value);
      b.textContent = text;
      if (title) b.title = title;
      b.addEventListener('click', () => onPick(value));
      el.append(b);
    });
    setSeg(el, current);
  }

  function setSeg(el, value) {
    el.querySelectorAll('button').forEach((b) => b.setAttribute('aria-checked', String(b.dataset.value === String(value))));
  }

  function setRangeFill(input) {
    const pct = ((input.value - input.min) / (input.max - input.min)) * 100;
    input.style.setProperty('--fill', `${pct}%`);
  }

  function buildControls() {
    SCENARIO_ORDER.forEach((id) => {
      const o = document.createElement('option');
      o.value = id;
      o.textContent = SCENARIOS[id].name;
      els.scenarioSelect.append(o);
    });
    const custom = document.createElement('option');
    custom.value = 'custom';
    custom.textContent = 'Custom map';
    custom.hidden = true;
    els.scenarioSelect.append(custom);

    const auto = document.createElement('option');
    auto.value = 'auto';
    auto.textContent = 'Cycle through all treasures';
    els.lootSelect.append(auto);
    ITEM_KEYS.forEach((k) => {
      const o = document.createElement('option');
      o.value = k;
      o.textContent = `${ITEMS[k].name} · ${ITEMS[k].value} gold · ${ITEMS[k].weight} kg`;
      els.lootSelect.append(o);
    });

    buildSeg(els.algoSeg, ALGO_ORDER.map((a) => [a, ALGOS[a].name, ALGOS[a].long]), settings.algo, setAlgo);
    buildSeg(els.strategySeg, STRATEGY_ORDER.map((s) => [s, STRATEGIES[s]]), settings.strategy, setStrategy);
    buildSeg(els.speedSeg, SPEEDS.map((v) => [v, `${v}×`]), settings.speed, (v) => { settings.speed = v; setSeg(els.speedSeg, v); saveSettings(); });
    buildSeg(els.floodSeg, [[1, 'Shallow'], [2, 'Deep'], [3, 'Submerged']], settings.floodDepth, (v) => { settings.floodDepth = v; setSeg(els.floodSeg, v); saveSettings(); });

    els.scenarioSelect.addEventListener('change', () => {
      const v = els.scenarioSelect.value;
      if (v !== 'custom') loadScenario(v);
    });
    els.btnGenerate.addEventListener('click', () => loadScenario('random'));
    els.btnPlay.addEventListener('click', togglePlay);
    els.btnRestart.addEventListener('click', () => { if (run.state !== 'edit') { closeDialog(els.resultDialog); restartRun(); } });
    els.btnVisualize.addEventListener('click', visualize);
    els.btnUndo.addEventListener('click', undo);
    els.btnRedo.addEventListener('click', redo);
    els.btnClear.addEventListener('click', clearMap);
    els.btnShare.addEventListener('click', shareLink);
    els.btnExport.addEventListener('click', exportMap);
    els.btnImport.addEventListener('click', () => els.fileImport.click());
    els.fileImport.addEventListener('change', importMap);
    els.btnHelp.addEventListener('click', () => openDialog(els.helpDialog));

    els.bridgeRange.addEventListener('input', () => {
      settings.bridgeLimit = +els.bridgeRange.value;
      els.bridgeOut.textContent = `${settings.bridgeLimit} kg`;
      setRangeFill(els.bridgeRange);
      saveSettings();
    });
    els.lootSelect.addEventListener('change', () => { settings.lootItem = els.lootSelect.value; saveSettings(); });
    els.gateRange.addEventListener('input', () => {
      settings.gate = +els.gateRange.value;
      els.gateOut.textContent = `${settings.gate} s`;
      setRangeFill(els.gateRange);
      markDirty('edit', false);
    });

    const bindToggle = (el, key, after) => el.addEventListener('change', () => { settings[key] = el.checked; if (after) after(); saveSettings(); });
    bindToggle(els.tgFlood, 'flood', () => log('SYS', `Rising water ${settings.flood ? 'enabled' : 'disabled'}`));
    bindToggle(els.tgChaos, 'chaos', () => log('SYS', `Structural collapses ${settings.chaos ? 'enabled' : 'disabled'}`));
    bindToggle(els.tgDiag, 'diag', () => { markDirty('engine', false); log('PLAN', `${settings.diag ? '8-way' : '4-way'} movement`); });
    bindToggle(els.tgHeat, 'heat');

    els.helpDialog.addEventListener('close', () => {
      try { localStorage.setItem('pfx.hideHelp', els.helpDontShow.checked ? '1' : '0'); } catch (_) { /* storage blocked */ }
    });
    els.resultDialog.addEventListener('close', () => {
      const v = els.resultDialog.returnValue;
      if (v === 'retry') { restartRun(true); startRun(); }
      else if (v === 'edit') restartRun();
    });
  }

  function syncControls() {
    setSeg(els.algoSeg, settings.algo);
    setSeg(els.strategySeg, settings.strategy);
    setSeg(els.speedSeg, settings.speed);
    setSeg(els.floodSeg, settings.floodDepth);
    els.gateRange.value = settings.gate;
    els.gateOut.textContent = `${settings.gate} s`;
    setRangeFill(els.gateRange);
    els.bridgeRange.value = settings.bridgeLimit;
    els.bridgeOut.textContent = `${settings.bridgeLimit} kg`;
    setRangeFill(els.bridgeRange);
    els.lootSelect.value = settings.lootItem;
    els.tgFlood.checked = settings.flood;
    els.tgChaos.checked = settings.chaos;
    els.tgDiag.checked = settings.diag;
    els.tgHeat.checked = settings.heat;
    els.sbAlgo.textContent = ALGOS[settings.algo].long;
    els.sbSeed.textContent = String(world.seed);
    els.scenarioName.textContent = world.name;
    const opt = [...els.scenarioSelect.options].find((o) => o.value === world.id);
    els.scenarioSelect.querySelector('option[value="custom"]').hidden = world.id !== 'custom';
    els.scenarioSelect.value = opt ? world.id : 'custom';
    selectTool(settings.tool, true);
  }

  function selectTool(id, quiet) {
    const tool = TOOLS.find((t) => t.id === id) || TOOLS[0];
    settings.tool = tool.id;
    els.tools.querySelectorAll('.tool').forEach((b) => b.setAttribute('aria-pressed', String(b.dataset.tool === tool.id)));
    document.querySelectorAll('.tool-opt').forEach((o) => { o.hidden = o.dataset.for !== tool.id; });
    els.toolHint.textContent = tool.hint;
    if (!quiet) saveSettings();
  }

  function setAlgo(a) {
    if (settings.algo === a) return;
    settings.algo = a;
    setSeg(els.algoSeg, a);
    els.sbAlgo.textContent = ALGOS[a].long;
    markDirty('engine', false);
    log('PLAN', `Pathfinding switched to ${ALGOS[a].long}`);
    saveSettings();
  }

  function setStrategy(s) {
    if (settings.strategy === s) return;
    settings.strategy = s;
    setSeg(els.strategySeg, s);
    markDirty('engine', false);
    log('PLAN', `Loot strategy: ${STRATEGIES[s]}`);
    saveSettings();
  }

  function syncPlayButton() {
    const st = run.state;
    const running = st === 'running';
    els.btnPlay.classList.toggle('is-running', running);
    els.playIcon.querySelector('use').setAttribute('href', running ? '#i-pause' : '#i-play');
    els.playLabel.textContent = st === 'edit' ? 'Launch escape' : running ? 'Pause' : st === 'paused' ? 'Resume' : 'Run again';
    els.btnRestart.disabled = st === 'edit';
  }

  function computeStatus() {
    const p = run.plan;
    switch (run.state) {
      case 'edit':
        if (!p || !p.reachable) return ['danger', 'No route'];
        return p.atRisk ? ['warn', 'Route at risk'] : ['gold', 'Route ready'];
      case 'running':
        if (!p || !p.reachable) return ['danger', 'Trapped'];
        if (run.rerouteFlash > 0) return ['warn', 'Re-routing'];
        if (p.atRisk) return ['danger', 'At risk'];
        return ['ok', 'En route'];
      case 'paused': return ['info', 'Paused'];
      case 'escaped': return ['ok', 'Escaped'];
      default: return ['danger', run.endReason === 'trapped' ? 'Trapped' : 'Gate sealed'];
    }
  }

  function updateHud() {
    const live = isLive();
    const now = run.state === 'edit' ? 0 : run.time;
    const remaining = Math.max(0, settings.gate - now);
    const p = run.plan;
    let eta = Infinity;
    if (p && p.reachable && (live || run.state === 'edit')) eta = Math.max(0, p.etaAbs - now);
    if (run.state === 'escaped') eta = 0;
    const margin = remaining - eta;

    els.mGate.textContent = fmtTime(remaining);
    els.ringTime.textContent = fmtTime(remaining);
    els.mEta.textContent = run.state === 'escaped' ? 'Out' : fmtTime(eta);
    els.sEta.textContent = run.state === 'escaped' ? 'Escaped' : (Number.isFinite(eta) ? fmtSec(eta) : '—');

    let marginText = '—', marginCls = '';
    if (run.state === 'escaped') { marginText = `+${(settings.gate - run.time).toFixed(1)} s`; marginCls = 'is-good'; }
    else if (Number.isFinite(margin) && run.state !== 'failed') {
      marginText = `${margin >= 0 ? '+' : '−'}${Math.abs(margin).toFixed(1)} s`;
      marginCls = margin < 0 ? 'is-bad' : margin < settings.gate * 0.12 ? 'is-warn' : 'is-good';
    }
    [els.mMargin, els.sMargin].forEach((el) => { el.textContent = marginText; el.className = marginCls; });
    els.sReplans.textContent = String(run.replans);

    const carriedValue = sumValue(run.carried);
    const haul = run.state === 'edit' ? (p ? p.pickValue : 0) : carriedValue;
    els.mHaul.textContent = fmtGold(haul);

    const frac = remaining / settings.gate;
    els.ringFg.style.strokeDashoffset = String(RING_LEN * (1 - frac));
    const ring = els.gateRing.classList;
    ring.toggle('is-ok', run.state === 'escaped');
    ring.toggle('is-bad', run.state !== 'escaped' && (frac < 0.15 || run.state === 'failed'));
    ring.toggle('is-warn', run.state !== 'escaped' && frac >= 0.15 && frac < 0.35);
    ring.toggle('is-live', run.state === 'running');
    els.gatebarFill.style.width = `${(frac * 100).toFixed(2)}%`;
    els.gatebarFill.style.background = run.state === 'escaped' ? C.emerald : frac < 0.15 ? C.danger : frac < 0.35 ? '#f2a541' : `linear-gradient(90deg, ${C.gold}, ${C.goldBright})`;

    const [tone, text] = computeStatus();
    const key = tone + text;
    if (key !== ui.lastStatus) {
      ui.lastStatus = key;
      els.statusPill.dataset.tone = tone;
      els.statusText.textContent = text;
      els.statusPill.classList.toggle('is-live', run.state === 'running');
      announce(text);
    }
    els.sbMode.textContent = run.state === 'edit' ? 'Editing' : run.state === 'running' ? `Live · ${settings.speed}×` : run.state === 'paused' ? 'Paused' : 'Complete';
  }

  function renderPack() {
    ui.packDirty = false;
    const W = sumWeight(run.carried);
    els.packWeight.textContent = String(W);
    els.packSpeed.textContent = `${Math.round(100 / speedFactor(W))}%`;
    els.packMeter.style.width = `${(Math.min(1, W / CAPACITY) * 100).toFixed(1)}%`;
    els.packValue.textContent = fmtGold(sumValue(run.carried));
    els.carriedList.innerHTML = '';
    if (!run.carried.length) {
      els.carriedList.innerHTML = `<li class="chip chip-empty">${run.state === 'edit' ? 'Launch to start collecting' : 'Nothing carried'}</li>`;
      return;
    }
    run.carried.forEach((k) => {
      const li = document.createElement('li');
      li.className = 'chip';
      li.style.setProperty('--c', ITEMS[k].color);
      li.innerHTML = `<i></i>${escapeHtml(ITEMS[k].name)}<small>${ITEMS[k].weight} kg</small>`;
      els.carriedList.append(li);
    });
  }

  function renderPlan() {
    ui.planDirty = false;
    const p = run.plan;
    const list = els.planList;
    list.innerHTML = '';
    if (!p) return;
    if (isFinished()) {
      els.planSummary.innerHTML = run.state === 'escaped' ? '<b>Run complete.</b> The party is out.' : '<b>Run over.</b> The gate is sealed.';
      return;
    }
    if (!p.reachable) {
      els.planSummary.innerHTML = '<b>No route.</b> The exit is cut off for the current pack.';
      list.innerHTML = '<li class="plan-empty">Open a corridor, add a bridge, or lighten the load to restore a route.</li>';
      return;
    }
    const picks = p.order.length;
    const skipped = Math.max(0, map.loot.size - picks);
    const via = `via ${ALGOS[settings.algo].name}`;
    if (settings.strategy === 'escape') {
      els.planSummary.innerHTML = `<b>Fastest escape</b> · ${fmtSec(p.eta)} ${via}`;
    } else {
      els.planSummary.innerHTML = `<b>${picks}</b> treasure${picks === 1 ? '' : 's'} · <b>${fmtGold(p.pickValue)}</b> gold · ${fmtSec(p.eta)} ${via}` +
        (skipped ? ` · ${skipped} skipped` : '');
    }
    const live = isLive();
    const now = live ? run.time : 0;
    let tcum = now + (p.edgeRemain || 0);
    const frag = document.createDocumentFragment();
    const item = (cls, badge, name, meta, time, color) => {
      const li = document.createElement('li');
      li.innerHTML = `<span class="plan-badge ${cls}"${color ? ` style="--c:${color}"` : ''}>${badge}</span>` +
        `<span class="plan-name">${escapeHtml(name)}<small>${escapeHtml(meta)}</small></span>` +
        `<span class="plan-time">${time}</span>`;
      frag.append(li);
    };
    item('is-start', 'S', live ? 'Current position' : 'Explorers’ camp', `${label(p.origin)} · pack ${sumWeight(p.keep)} kg`, fmtTime(now));
    p.legs.forEach((leg, k) => {
      tcum += leg.time;
      if (leg.loot) {
        const it = ITEMS[leg.loot];
        item('is-loot', String(k + 1), it.name, `+${it.value} gold · ${it.weight} kg · leg ${fmtSec(leg.time)}`, fmtTime(tcum), it.color);
      } else {
        const margin = settings.gate - tcum;
        item('is-exit', 'E', 'Exit gate', `leg ${fmtSec(leg.time)} · margin ${margin >= 0 ? '+' : '−'}${Math.abs(margin).toFixed(1)} s`, fmtTime(tcum));
      }
    });
    list.append(frag);
  }

  function renderBench() {
    ui.benchDirty = false;
    const p = run.plan;
    const body = els.benchBody;
    const leg = p && p.reachable ? firstLeg(p) : null;
    if (!leg) {
      body.innerHTML = '<tr><td colspan="4">No route to benchmark</td></tr>';
      return;
    }
    const sf = speedFactor(leg.W);
    const reps = 5;
    const rows = ALGO_ORDER.map((a) => {
      let total = 0, r = null;
      for (let k = 0; k < reps; k++) { r = search(a, leg.from, leg.to, leg.W, settings.diag, false); total += r.ms; }
      return { a, r, ms: total / reps };
    });
    const found = rows.filter((x) => x.r.found);
    const best = found.length ? Math.min(...found.map((x) => x.r.cost)) : Infinity;
    body.innerHTML = rows.map(({ a, r, ms }) => {
      const worse = r.found && r.cost > best + 1e-6;
      const pct = worse ? Math.round((r.cost / best - 1) * 100) : 0;
      const cls = r.found ? (worse ? 'is-worse' : 'is-best') : '';
      const cost = r.found ? `${(r.cost * sf).toFixed(1)} s${worse ? `<small>+${pct}%</small>` : ''}` : '—';
      return `<tr class="${a === settings.algo ? 'is-active' : ''}"><td>${ALGOS[a].name}</td><td class="${cls}">${cost}</td><td>${r.expanded}</td><td>${fmtMs(ms)}</td></tr>`;
    }).join('');
  }

  function uiTick(dt) {
    ui.hudClock -= dt;
    if (ui.hudClock <= 0) { ui.hudClock = 0.1; updateHud(); }
    if (ui.packDirty) renderPack();
    if (ui.planDirty) renderPlan();
    if (ui.benchDirty && performance.now() >= ui.benchAt) renderBench();
    ui.fpsFrames++;
    ui.fpsClock += dt;
    if (ui.fpsClock >= 0.5) {
      els.sbFps.textContent = String(Math.round(ui.fpsFrames / ui.fpsClock));
      ui.fpsFrames = 0;
      ui.fpsClock = 0;
    }
  }

  function showResults() {
    if (!isFinished()) return;
    const win = run.state === 'escaped';
    const value = sumValue(run.carried);
    const ratio = run.launchLootValue ? value / run.launchLootValue : 0;
    const stars = win ? 1 + (ratio >= 0.4 ? 1 : 0) + (ratio >= 0.7 ? 1 : 0) : 0;
    const dlg = els.resultDialog;
    dlg.classList.toggle('is-win', win);
    dlg.classList.toggle('is-fail', !win);
    els.resultEyebrow.textContent = win ? 'Escape successful' : 'Mission failed';
    els.resultTitle.textContent = win ? 'The explorers escaped' : run.endReason === 'trapped' ? 'Cut off in the dark' : 'The gate sealed';
    els.resultStars.innerHTML = '<span></span><span></span><span></span>';
    els.resultStars.setAttribute('aria-label', `${stars} of 3 stars`);
    [...els.resultStars.children].forEach((s, k) => s.classList.toggle('on', k < stars));
    const left = settings.gate - run.time;
    const n = run.carried.length;
    if (win) {
      els.resultLead.textContent = `They cleared the gate with ${left.toFixed(1)} s to spare, carrying ${n ? `${n} treasure${n > 1 ? 's' : ''} worth ${fmtGold(value)} gold` : 'nothing but their lives'}.`;
    } else {
      const tiles = Math.max(0, run.route.length - 1);
      els.resultLead.textContent = run.endReason === 'trapped'
        ? 'Every way to the exit was cut off before the gate closed. Try Balanced or Escape only, or give them a second bridge.'
        : `They were ${tiles} tile${tiles === 1 ? '' : 's'} from the exit. A lighter pack or a safer strategy would have bought the time.`;
    }
    const stats = [
      ['Haul', `${fmtGold(value)}`],
      ['Time left', win ? `${left.toFixed(1)} s` : '0.0 s'],
      ['Distance', `${run.distance.toFixed(0)} tiles`],
      ['Re-routes', String(run.replans)],
      ['Left behind', `${fmtGold(sumValue(run.lost))}`],
      ['Engine', ALGOS[settings.algo].name],
    ];
    els.resultStats.innerHTML = stats.map(([k, v]) => `<div><dt>${k}</dt><dd>${v}</dd></div>`).join('');
    els.resultLoot.innerHTML = run.carried.map((k) => `<li class="chip" style="--c:${ITEMS[k].color}"><i></i>${escapeHtml(ITEMS[k].name)}<small>${ITEMS[k].value}</small></li>`).join('');
    openDialog(dlg);
  }

  function openDialog(d) {
    if (d.open) return;
    d.returnValue = '';
    if (typeof d.showModal === 'function') d.showModal();
    else d.setAttribute('open', '');
  }

  function closeDialog(d) {
    if (!d.open) return;
    d.returnValue = 'close';
    if (typeof d.close === 'function') d.close();
    else d.removeAttribute('open');
  }

  function visualize() {
    if (run.dirty) replan();
    const p = run.plan;
    let leg = p && p.reachable ? firstLeg(p) : null;
    let r;
    if (leg) {
      r = search(settings.algo, leg.from, leg.to, leg.W, settings.diag, true);
    } else {
      const from = run.explorer.cell;
      r = search(settings.algo, from, map.exit, sumWeight(run.carried), settings.diag, true);
      leg = { from, to: map.exit, W: sumWeight(run.carried) };
      toast('No route. Showing how far the search got.', 'warn');
    }
    viz.active = true;
    viz.order = r.order;
    viz.path = r.path;
    viz.phase = 'search';
    viz.t = 0;
    viz.revealed = 0;
    viz.searchDur = reducedMotion ? 0.01 : clamp(r.order.length / 260, 0.7, 2.2);
    const target = leg.to === map.exit ? 'the exit' : ITEMS[map.loot.get(leg.to)] ? ITEMS[map.loot.get(leg.to)].name : 'the next stop';
    log('PLAN', `${ALGOS[settings.algo].long} explored ${r.expanded} cells to reach ${target}` + (r.found ? ` (${fmtSec(r.cost * speedFactor(leg.W))})` : ' — no path'));
  }

  function updateViz(dt) {
    if (!viz.active) return;
    viz.t += dt;
    if (viz.phase === 'search') {
      const k = Math.min(1, viz.t / viz.searchDur);
      viz.revealed = Math.floor(easeInOut(k) * viz.order.length);
      if (k >= 1) { viz.phase = 'path'; viz.t = 0; }
    } else if (viz.phase === 'path') {
      if (viz.t >= viz.pathDur) { viz.phase = 'hold'; viz.t = 0; }
    } else if (viz.phase === 'hold') {
      if (viz.t >= 1.6) { viz.phase = 'fade'; viz.t = 0; }
    } else if (viz.phase === 'fade' && viz.t >= 0.5) {
      viz.active = false;
      viz.phase = 'idle';
    }
  }

  /* ---- tooltip ---- */
  function tooltipHtml(i) {
    const t = map.tiles[i], d = map.water[i];
    const rows = [];
    let title = TILE_NAMES[t];
    if (i === map.exit) title = 'Exit gate';
    else if (i === map.start) title = 'Explorers’ camp';
    if (map.loot.has(i)) {
      const it = ITEMS[map.loot.get(i)];
      title = it.name;
      rows.push(['Value', `${it.value} gold`], ['Weight', `${it.weight} kg`]);
      if (run.pickups.has(i)) rows.push(['Plan', `pickup #${run.plan.order.indexOf(i) + 1}`]);
      else if (settings.strategy !== 'escape') rows.push(['Plan', 'skipped (not worth it)']);
    }
    if (t === T.BRIDGE) rows.push(['Load limit', `${map.limit[i]} kg`]);
    if (d) rows.push(['Water', WATER_NAMES[d]]);
    const cost = stepCost(i);
    rows.push(['Step cost', Number.isFinite(cost) ? String(cost) : 'blocked']);
    return `<span class="tt-coord">${label(i)}</span><b>${escapeHtml(title)}</b>` +
      rows.map(([k, v]) => `<div class="tt-row"><span>${k}</span><span>${escapeHtml(v)}</span></div>`).join('');
  }

  function showTooltip(i, ev) {
    const tip = els.tooltip;
    if (i < 0 || ev.pointerType === 'touch') { tip.hidden = true; return; }
    tip.innerHTML = tooltipHtml(i);
    tip.hidden = false;
    const fr = els.canvasFrame.getBoundingClientRect();
    let x = ev.clientX - fr.left + 16;
    let y = ev.clientY - fr.top + 16;
    const w = tip.offsetWidth, h = tip.offsetHeight;
    if (x + w > fr.width - 8) x = ev.clientX - fr.left - w - 16;
    if (y + h > fr.height - 8) y = ev.clientY - fr.top - h - 16;
    tip.style.transform = `translate(${Math.round(x)}px, ${Math.round(y)}px)`;
  }

  /* ======================================================================
     11. Editing
     ====================================================================== */
  function pushUndo() {
    undoStack.push(snapshot());
    if (undoStack.length > 80) undoStack.shift();
    redoStack.length = 0;
    syncUndo();
  }

  function syncUndo() {
    els.btnUndo.disabled = !undoStack.length;
    els.btnRedo.disabled = !redoStack.length;
  }

  function prepareForEdit() {
    if (isFinished()) { closeDialog(els.resultDialog); restartRun(true); }
  }

  function undo() {
    prepareForEdit();
    if (!undoStack.length) return;
    redoStack.push(snapshot());
    restore(undoStack.pop());
    afterMapChange();
    syncUndo();
  }

  function redo() {
    prepareForEdit();
    if (!redoStack.length) return;
    undoStack.push(snapshot());
    restore(redoStack.pop());
    afterMapChange();
    syncUndo();
  }

  function afterMapChange(reason = 'edit') {
    if (!isLive()) resetExplorer();
    markDirty(reason, true);
    scheduleSave();
  }

  function clearMap() {
    prepareForEdit();
    if (isLive()) restartRun(true);
    pushUndo();
    applyMapData(parseRows(SCENARIOS.blank));
    world.id = 'custom';
    world.name = 'Custom map';
    syncControls();
    afterMapChange();
    log('SYS', 'Map cleared');
  }

  function nextLootItem() {
    if (settings.lootItem !== 'auto') return settings.lootItem;
    const present = new Set(map.loot.values());
    for (let k = 0; k < ITEM_KEYS.length; k++) {
      const key = ITEM_KEYS[(lootCycle + k) % ITEM_KEYS.length];
      if (!present.has(key)) { lootCycle = (lootCycle + k + 1) % ITEM_KEYS.length; return key; }
    }
    const key = ITEM_KEYS[lootCycle % ITEM_KEYS.length];
    lootCycle++;
    return key;
  }

  /** Applies the active tool to a cell. Returns true if the map changed. */
  function applyTool(c, toolId) {
    const live = isLive();
    const e = run.explorer;
    const t = map.tiles;
    if (c === map.start || c === map.exit) return false;
    const blocking = toolId === 'wall' || toolId === 'chasm' || toolId === 'collapse';
    if (live && blocking && c === e.cell) return false;

    switch (toolId) {
      case 'wall':
        if (t[c] === T.WALL) return false;
        t[c] = T.WALL; map.water[c] = 0; map.loot.delete(c);
        break;
      case 'rubble':
        if (t[c] === T.RUBBLE) return false;
        t[c] = T.RUBBLE;
        break;
      case 'chasm':
        if (t[c] === T.CHASM) return false;
        t[c] = T.CHASM; map.water[c] = 0; map.loot.delete(c);
        break;
      case 'bridge':
        if (t[c] === T.BRIDGE && map.limit[c] === settings.bridgeLimit) return false;
        t[c] = T.BRIDGE; map.limit[c] = settings.bridgeLimit; map.water[c] = 0;
        break;
      case 'flood':
        if (t[c] === T.WALL || t[c] === T.CHASM || t[c] === T.BRIDGE || t[c] === T.COLLAPSED) return false;
        if (map.water[c] === settings.floodDepth) return false;
        map.water[c] = settings.floodDepth;
        break;
      case 'collapse':
        if (t[c] === T.BRIDGE) { t[c] = T.CHASM; map.limit[c] = 0; }
        else if (t[c] === T.FLOOR || t[c] === T.RUBBLE) { t[c] = T.COLLAPSED; map.water[c] = 0; map.loot.delete(c); }
        else return false;
        addRing(c, C.ember, 1);
        if (live) log('STRUCT', `Manual cave-in at ${label(c)}`);
        break;
      case 'erase':
        if (t[c] === T.FLOOR && !map.water[c] && !map.loot.has(c)) return false;
        t[c] = T.FLOOR; map.water[c] = 0; map.loot.delete(c);
        break;
      default:
        return false;
    }
    return true;
  }

  function toggleLoot(c) {
    if (c === map.start || c === map.exit) return false;
    if (map.loot.has(c)) { map.loot.delete(c); return true; }
    const t = map.tiles[c];
    if (t !== T.FLOOR && t !== T.RUBBLE && t !== T.BRIDGE) { toast('Treasure needs walkable ground', 'warn'); return false; }
    if (map.loot.size >= MAX_LOOT) { toast(`Up to ${MAX_LOOT} treasures. The planner checks every combination.`, 'warn'); return false; }
    if (isLive() && c === run.explorer.cell) return false;
    const key = nextLootItem();
    map.loot.set(c, key);
    addRing(c, ITEMS[key].color, 0.8);
    return true;
  }

  function moveMarker(which, c) {
    const other = which === 'start' ? map.exit : map.start;
    if (c === other || c === map[which]) return false;
    if (which === 'start' && isLive()) { toast('The explorers have already left camp', 'warn'); return false; }
    map[which] = c;
    if (!passable(c, 0)) { map.tiles[c] = T.FLOOR; map.water[c] = 0; }
    map.loot.delete(c);
    if (which === 'exit' && isLive()) log('STRUCT', `Exit moved to ${label(c)}`);
    return true;
  }

  const stroke = { active: false, mode: null, last: -1, tool: null, changed: false, pointerId: null };

  function cellFromEvent(ev) {
    const r = canvas.getBoundingClientRect();
    const x = Math.floor(((ev.clientX - r.left) / r.width) * COLS);
    const y = Math.floor(((ev.clientY - r.top) / r.height) * ROWS);
    if (x < 0 || y < 0 || x >= COLS || y >= ROWS) return -1;
    return idx(x, y);
  }

  function lineCells(a, b, fn) {
    let x0 = cx(a), y0 = cy(a);
    const x1 = cx(b), y1 = cy(b);
    const dx = Math.abs(x1 - x0), dy = -Math.abs(y1 - y0);
    const sx = x0 < x1 ? 1 : -1, sy = y0 < y1 ? 1 : -1;
    let err = dx + dy;
    for (let guard = 0; guard < 200; guard++) {
      fn(idx(x0, y0));
      if (x0 === x1 && y0 === y1) break;
      const e2 = 2 * err;
      if (e2 >= dy) { err += dy; x0 += sx; }
      if (e2 <= dx) { err += dx; y0 += sy; }
    }
  }

  function onPointerDown(ev) {
    if (ev.button === 1) return;
    const c = cellFromEvent(ev);
    if (c < 0) return;
    ev.preventDefault();
    prepareForEdit();
    canvas.setPointerCapture(ev.pointerId);
    pushUndo();
    stroke.active = true;
    stroke.pointerId = ev.pointerId;
    stroke.changed = false;
    stroke.last = c;
    const erase = ev.button === 2 || settings.tool === 'erase';
    stroke.tool = erase ? 'erase' : settings.tool;

    if (!erase && (c === map.start || c === map.exit) && settings.tool !== 'start' && settings.tool !== 'exit') {
      stroke.mode = c === map.start ? 'start' : 'exit';
      if (stroke.mode === 'start' && isLive()) { stroke.mode = 'none'; }
      canvas.classList.add('is-grabbing');
    } else if (!erase && (settings.tool === 'start' || settings.tool === 'exit')) {
      stroke.mode = settings.tool;
      if (moveMarker(stroke.mode, c)) { stroke.changed = true; afterMapChange(stroke.mode === 'exit' ? 'exit' : 'edit'); }
    } else if (!erase && settings.tool === 'loot') {
      stroke.mode = 'loot';
      if (toggleLoot(c)) { stroke.changed = true; afterMapChange(); }
    } else {
      stroke.mode = 'paint';
      if (applyTool(c, stroke.tool)) { stroke.changed = true; afterMapChange(stroke.tool === 'collapse' ? 'collapse' : 'edit'); }
    }
    els.tooltip.hidden = true;
  }

  function onPointerMove(ev) {
    const c = cellFromEvent(ev);
    hover.cell = c;
    hover.show = ev.pointerType !== 'touch';
    canvas.classList.toggle('is-grab', !stroke.active && (c === map.start || c === map.exit) && settings.tool !== 'erase');
    if (!stroke.active) { showTooltip(c, ev); return; }
    if (c < 0 || c === stroke.last) return;
    if (stroke.mode === 'paint') {
      let changed = false;
      lineCells(stroke.last, c, (i) => { if (applyTool(i, stroke.tool)) changed = true; });
      if (changed) { stroke.changed = true; afterMapChange(stroke.tool === 'collapse' ? 'collapse' : 'edit'); }
    } else if (stroke.mode === 'start' || stroke.mode === 'exit') {
      if (moveMarker(stroke.mode, c)) { stroke.changed = true; afterMapChange(stroke.mode === 'exit' ? 'exit' : 'edit'); }
    }
    stroke.last = c;
  }

  function onPointerUp(ev) {
    if (!stroke.active || ev.pointerId !== stroke.pointerId) return;
    stroke.active = false;
    canvas.classList.remove('is-grabbing');
    if (canvas.hasPointerCapture(ev.pointerId)) canvas.releasePointerCapture(ev.pointerId);
    if (!stroke.changed) { undoStack.pop(); syncUndo(); }
    else if (world.id !== 'custom' && !isLive()) {
      // An edited scenario becomes a custom map, but keeps its timings.
      world.id = 'custom';
      world.name = `${world.name.replace(/ \(edited\)$/, '')} (edited)`;
      syncControls();
    }
  }

  function bindCanvas() {
    canvas.addEventListener('pointerdown', onPointerDown);
    canvas.addEventListener('pointermove', onPointerMove);
    canvas.addEventListener('pointerup', onPointerUp);
    canvas.addEventListener('pointercancel', onPointerUp);
    canvas.addEventListener('pointerleave', () => { hover.show = false; els.tooltip.hidden = true; });
    canvas.addEventListener('contextmenu', (e) => e.preventDefault());
  }

  /* ======================================================================
     12. Keyboard
     ====================================================================== */
  function bindKeys() {
    document.addEventListener('keydown', (ev) => {
      if (ev.target.closest && ev.target.closest('input, select, textarea')) {
        if (ev.target.type !== 'range' && ev.target.type !== 'checkbox') return;
      }
      if (document.querySelector('dialog[open]')) return;
      const k = ev.key;
      const mod = ev.ctrlKey || ev.metaKey;
      if (mod && (k === 'z' || k === 'Z')) { ev.preventDefault(); if (ev.shiftKey) redo(); else undo(); return; }
      if (mod && (k === 'y' || k === 'Y')) { ev.preventDefault(); redo(); return; }
      if (mod || ev.altKey) return;
      if (ev.code === 'Space') { ev.preventDefault(); togglePlay(); return; }
      const tool = TOOLS.find((t) => t.key === k);
      if (tool) { selectTool(tool.id); return; }
      switch (k.toLowerCase()) {
        case 'r': if (run.state !== 'edit') { closeDialog(els.resultDialog); restartRun(); } break;
        case 'v': visualize(); break;
        case 'g': loadScenario('random'); break;
        case 'a': setAlgo(ALGO_ORDER[(ALGO_ORDER.indexOf(settings.algo) + 1) % ALGO_ORDER.length]); break;
        case 's': setStrategy(STRATEGY_ORDER[(STRATEGY_ORDER.indexOf(settings.strategy) + 1) % STRATEGY_ORDER.length]); break;
        case 'f': els.tgFlood.click(); break;
        case 'c': els.tgChaos.click(); break;
        case 'd': els.tgDiag.click(); break;
        case 'h': els.tgHeat.click(); break;
        case '?': case '/': openDialog(els.helpDialog); break;
        case '+': case '=': { const i = SPEEDS.indexOf(settings.speed); if (i < SPEEDS.length - 1) els.speedSeg.children[i + 1].click(); break; }
        case '-': case '_': { const i = SPEEDS.indexOf(settings.speed); if (i > 0) els.speedSeg.children[i - 1].click(); break; }
        default: break;
      }
    });
    // Space on a focused button must not also "click" it.
    document.addEventListener('keyup', (ev) => { if (ev.code === 'Space' && ev.target.tagName === 'BUTTON') ev.preventDefault(); });
  }

  /* ======================================================================
     13. Scenarios, persistence and sharing
     ====================================================================== */
  function loadScenario(id, opts = {}) {
    const sc = SCENARIOS[id];
    if (!sc) return;
    closeDialog(els.resultDialog);
    if (!opts.boot) pushUndo();
    run.snapshot = null;
    run.state = 'edit';
    run.time = 0;
    run.carried = [];
    run.lost = [];
    run.replans = 0;
    let data;
    if (sc.rows) data = parseRows(sc);
    else {
      const seed = id === 'random' ? (opts.seed || 1 + Math.floor(Math.random() * 9999)) : sc.seed;
      data = generateCatacomb(seed, sc.gen);
    }
    applyMapData(data);
    world.id = id;
    world.seed = data.seed || sc.seed;
    world.name = id === 'random' ? `Random Catacomb #${world.seed}` : sc.name;
    world.floodEvery = sc.floodEvery;
    world.chaosEvery = sc.chaosEvery;
    settings.gate = sc.gate || autoGate();
    resetExplorer();
    syncControls();
    syncPlayButton();
    markDirty('edit', true);
    replan();
    ui.packDirty = true;
    log('SYS', `Loaded “${world.name}” · ${sc.blurb}`);
    scheduleSave();
  }

  function loadMapObject(o, source) {
    const d = deserialiseMap(o);
    closeDialog(els.resultDialog);
    run.snapshot = null;
    run.state = 'edit';
    run.time = 0;
    run.carried = [];
    applyMapData(d);
    world.id = source === 'your last session' ? d.id : 'custom';
    world.name = d.name;
    world.seed = d.seed;
    world.floodEvery = d.floodEvery;
    world.chaosEvery = d.chaosEvery;
    settings.gate = d.gate;
    resetExplorer();
    syncControls();
    syncPlayButton();
    markDirty('edit', true);
    replan();
    ui.packDirty = true;
    log('SYS', `Loaded “${world.name}” from ${source}`);
  }

  function scheduleSave() {
    clearTimeout(ui.saveTimer);
    ui.saveTimer = setTimeout(() => {
      if (isLive()) return;
      try { localStorage.setItem('pfx.map.v1', JSON.stringify(serialiseMap())); } catch (_) { /* storage blocked */ }
    }, 400);
  }

  function saveSettings() {
    try {
      const { algo, strategy, speed, flood, chaos, diag, heat, tool, bridgeLimit, floodDepth, lootItem } = settings;
      localStorage.setItem('pfx.settings.v1', JSON.stringify({ algo, strategy, speed, flood, chaos, diag, heat, tool, bridgeLimit, floodDepth, lootItem }));
    } catch (_) { /* storage blocked */ }
  }

  function loadSettings() {
    try {
      const s = JSON.parse(localStorage.getItem('pfx.settings.v1') || 'null');
      if (!s) return;
      if (ALGOS[s.algo]) settings.algo = s.algo;
      if (STRATEGIES[s.strategy]) settings.strategy = s.strategy;
      if (SPEEDS.includes(s.speed)) settings.speed = s.speed;
      ['flood', 'chaos', 'diag', 'heat'].forEach((k) => { if (typeof s[k] === 'boolean') settings[k] = s[k]; });
      if (TOOLS.some((t) => t.id === s.tool)) settings.tool = s.tool;
      if (s.bridgeLimit >= 2 && s.bridgeLimit <= 30) settings.bridgeLimit = s.bridgeLimit | 0;
      if ([1, 2, 3].includes(s.floodDepth)) settings.floodDepth = s.floodDepth;
      if (s.lootItem === 'auto' || ITEMS[s.lootItem]) settings.lootItem = s.lootItem;
    } catch (_) { /* ignore corrupt settings */ }
  }

  async function shareLink() {
    const code = b64.encode(JSON.stringify(serialiseMap()));
    const url = `${location.href.split('#')[0]}#map=${code}`;
    try { history.replaceState(null, '', url); } catch (_) { /* file:// in some browsers */ }
    try {
      await navigator.clipboard.writeText(url);
      toast('Share link copied. Anyone who opens it gets this exact map.', 'ok');
    } catch (_) {
      toast('Share link is in the address bar. Copy it from there.', 'info');
    }
  }

  function exportMap() {
    const blob = new Blob([JSON.stringify(serialiseMap(), null, 2)], { type: 'application/json' });
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = `pathfinder-x-${(world.name || 'map').toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '')}.json`;
    document.body.append(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
    toast('Map exported', 'ok');
  }

  function importMap() {
    const file = els.fileImport.files && els.fileImport.files[0];
    els.fileImport.value = '';
    if (!file) return;
    if (file.size > 200000) { toast('That file is too large to be a Pathfinder X map', 'danger'); return; }
    const reader = new FileReader();
    reader.onload = () => {
      try {
        if (isLive()) restartRun(true);
        pushUndo();
        loadMapObject(JSON.parse(String(reader.result)), file.name);
        toast(`Imported ${file.name}`, 'ok');
        scheduleSave();
      } catch (err) {
        undoStack.pop(); syncUndo();
        toast(`Couldn't import that map: ${err.message}`, 'danger');
      }
    };
    reader.readAsText(file);
  }

  function bootMap() {
    const m = location.hash.match(/map=([A-Za-z0-9_-]+)/);
    if (m) {
      try { loadMapObject(JSON.parse(b64.decode(m[1])), 'a share link'); return; }
      catch (err) { toast('That share link is damaged. Loading the default map.', 'warn'); }
    }
    try {
      const saved = JSON.parse(localStorage.getItem('pfx.map.v1') || 'null');
      if (saved) {
        loadMapObject(saved, 'your last session');
        if (world.id === 'custom') toast('Restored your last map. Pick a scenario to start fresh.', 'info');
        return;
      }
    } catch (_) { /* fall through to default */ }
    loadScenario('chamber', { boot: true });
  }

  /* ======================================================================
     14. Main loop & boot
     ====================================================================== */
  let lastFrame = performance.now();

  function frame(now) {
    const dt = Math.min(0.1, Math.max(0, (now - lastFrame) / 1000));
    lastFrame = now;
    animTime += dt;

    if (run.state === 'running') simUpdate(dt);
    else if (run.dirty && !isFinished()) replan();

    const e = run.explorer;
    let tx = cx(e.cell), ty = cy(e.cell);
    if (isLive() && e.next >= 0) {
      tx += (cx(e.next) - tx) * e.t;
      ty += (cy(e.next) - ty) * e.t;
    }
    const k = 1 - Math.exp(-dt * 22);
    e.rx += (tx - e.rx) * k;
    e.ry += (ty - e.ry) * k;
    if (run.state === 'running') {
      run.trailClock += dt;
      if (run.trailClock > 0.05) {
        run.trailClock = 0;
        run.trail.push({ x: e.rx, y: e.ry });
        if (run.trail.length > 16) run.trail.shift();
      }
      run.rerouteFlash = Math.max(0, run.rerouteFlash - dt);
    }

    updateViz(dt);
    render(dt);
    uiTick(dt);
    requestAnimationFrame(frame);
  }

  function boot() {
    loadSettings();
    buildTools();
    buildLegend();
    buildControls();
    bindCanvas();
    bindKeys();
    resize();
    if ('ResizeObserver' in window) new ResizeObserver(resize).observe(els.canvasFrame);
    window.addEventListener('resize', resize);
    bootMap();
    syncControls();
    syncPlayButton();
    syncUndo();
    renderPack();
    log('SYS', `Pathfinder X ${VERSION} online · sensors nominal`);
    if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { staticDirty = true; });
    let hideHelp = false;
    try { hideHelp = localStorage.getItem('pfx.hideHelp') === '1'; } catch (_) { /* storage blocked */ }
    els.helpDontShow.checked = hideHelp;
    if (!hideHelp && !location.hash.includes('map=')) setTimeout(() => openDialog(els.helpDialog), 350);
    requestAnimationFrame((t) => { lastFrame = t; frame(t); });
  }

  // A small public API for judges, demos and automated tests.
  window.PathfinderX = Object.freeze({
    version: VERSION,
    loadScenario: (id) => loadScenario(id),
    launch: () => { if (run.state === 'edit') startRun(); },
    state: () => ({
      state: run.state, time: +run.time.toFixed(2), gate: settings.gate,
      explorer: { at: label(run.explorer.cell), next: run.explorer.next >= 0 ? label(run.explorer.next) : null },
      replans: run.replans,
      carried: run.carried.slice(), plan: run.plan && {
        reachable: run.plan.reachable, order: run.plan.order.map((c) => map.loot.get(c)),
        eta: +run.plan.eta.toFixed(2), value: run.plan.pickValue,
      },
    }),
  });

  boot();
})();
