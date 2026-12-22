// Mesh core: polygon cage, modelling operations and Catmull-Clark subdivision.
// A mesh is {V:[[x,y,z]], F:[[vertex indices]], C:Map(edge key -> sharpness), S:Map(vertex -> sharpness)}.
// Operations never change their input. They return {m, mode, ids}: the new mesh and what to select.
const M3D = (() => {
const KEY = 2097152;
const ek = (a, b) => a < b ? a * KEY + b : b * KEY + a;
const ends = k => [Math.floor(k / KEY), k % KEY];
const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
const mul = (a, s) => [a[0] * s, a[1] * s, a[2] * s];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const len = a => Math.hypot(a[0], a[1], a[2]);
const unit = a => { const l = len(a); return l > 1e-12 ? mul(a, 1 / l) : [0, 0, 0]; };
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
const mean = ps => mul(ps.reduce(add, [0, 0, 0]), 1 / ps.length);
const fail = msg => { const e = new Error(msg); e.user = true; throw e; };

const mesh = (V, F, C = new Map(), S = new Map()) => ({ V, F, C, S });

// Connectivity, cached against the face list (moving points does not change it).
const cache = new WeakMap();
function topo(m) {
  let t = cache.get(m.F);
  if (t && t.n === m.V.length) return t;
  const E = new Map(), vf = m.V.map(() => []), ve = m.V.map(() => []);
  m.F.forEach((f, i) => f.forEach((a, j) => {
    const b = f[(j + 1) % f.length], k = ek(a, b);
    vf[a].push(i);
    let e = E.get(k);
    if (!e) { E.set(k, e = { a, b, k, f: [] }); ve[a].push(k); ve[b].push(k); }
    e.f.push(i);
  }));
  cache.set(m.F, t = { E, vf, ve, n: m.V.length });
  return t;
}
function normal(V, f) {
  let n = [0, 0, 0];
  for (let i = 0; i < f.length; i++) n = add(n, cross(V[f[i]], V[f[(i + 1) % f.length]]));
  return unit(n);
}
const centre = (V, f) => mean(f.map(v => V[v]));

// Drop broken faces and unused points, then renumber. items: vertex indices, [a,b] pairs or face arrays.
function finish(V, F, C, S, mode, items = []) {
  const at = new Map(), nf = [];
  for (const f of F) {
    const g = f.filter((v, i) => v !== f[(i + 1) % f.length]);
    if (g.length < 3 || new Set(g).size !== g.length) continue;
    at.set(f, nf.length); nf.push(g);
  }
  const map = new Int32Array(V.length).fill(-1), nv = [];
  for (const f of nf) for (let i = 0; i < f.length; i++) {
    if (map[f[i]] < 0) { map[f[i]] = nv.length; nv.push(V[f[i]]); }
    f[i] = map[f[i]];
  }
  const m = mesh(nv, nf), t = topo(m);
  for (const [k, s] of C) { const [a, b] = ends(k), x = map[a], y = map[b]; if (s > 0 && x >= 0 && y >= 0 && t.E.has(ek(x, y))) m.C.set(ek(x, y), s); }
  for (const [v, s] of S) if (s > 0 && map[v] >= 0) m.S.set(map[v], s);
  let ids = [];
  if (mode === 'face') ids = items.map(f => at.get(f)).filter(i => i !== undefined);
  else if (mode === 'edge') ids = items.map(([a, b]) => ek(map[a], map[b])).filter(k => t.E.has(k));
  else ids = items.map(v => map[v]).filter(v => v >= 0);
  return { m, mode, ids: [...new Set(ids)] };
}

// ---------- operations ----------

// Extrude and inset are one operation: lift a region of faces and pull its border inwards.
function lift(m, faces, depth, inset, cap) {
  const V = m.V.slice(), C = new Map(m.C), S = new Map(m.S), t = topo(m), sel = new Set(faces);
  const N = new Map(), ins = new Map(), border = []; let attached = false;
  for (const i of sel) { const n = normal(m.V, m.F[i]); for (const v of m.F[i]) N.has(v) ? N.get(v).push(n) : N.set(v, [n]); }
  for (const i of sel) {
    const f = m.F[i], n = normal(m.V, f);
    f.forEach((a, j) => {
      const b = f[(j + 1) % f.length], e = t.E.get(ek(a, b));
      if (e.f.some(x => !sel.has(x))) attached = true;
      if (e.f.filter(x => sel.has(x)).length > 1) return;
      border.push([a, b]);
      const inw = unit(cross(n, sub(m.V[b], m.V[a])));
      for (const v of [a, b]) ins.has(v) ? ins.get(v).push(inw) : ins.set(v, [inw]);
    });
  }
  const bottom = cap && !attached && border.length > 0, to = new Map();
  for (const [v, ns] of N) {
    const n = unit(ns.reduce(add)), c = ns.reduce((s, x) => s + dot(x, n), 0) / ns.length;
    let o = mul(n, depth / Math.max(.4, c));
    if (ins.has(v)) { const l = ins.get(v), b = unit(l.reduce(add)); o = add(o, mul(b, inset / Math.max(.35, dot(b, l[0])))); }
    const p = add(m.V[v], o);
    if (bottom || ins.has(v)) { to.set(v, V.length); V.push(p); if (S.has(v)) S.set(to.get(v), S.get(v)); }
    else { to.set(v, v); V[v] = p; }
  }
  const F = m.F.filter((f, i) => !sel.has(i)), tops = [...sel].map(i => m.F[i].map(v => to.get(v)));
  for (const i of sel) m.F[i].forEach((a, j, f) => {
    const b = f[(j + 1) % f.length], s = m.C.get(ek(a, b)); if (s) C.set(ek(to.get(a), to.get(b)), s);
  });
  if (bottom) for (const i of sel) F.push(m.F[i].slice().reverse());
  for (const [a, b] of border) F.push([a, b, to.get(b), to.get(a)]);
  F.push(...tops);
  return finish(V, F, C, S, 'face', tops);
}

function extrudeEdges(m, keys, d) {
  const t = topo(m), V = m.V.slice(), F = m.F.slice(), out = new Map(), to = new Map(), es = [];
  for (const k of keys) {
    const e = t.E.get(k); if (!e || e.f.length !== 1) continue;
    const o = mul(unit(cross(normal(m.V, m.F[e.f[0]]), sub(m.V[e.b], m.V[e.a]))), -1);
    for (const v of [e.a, e.b]) out.has(v) ? out.get(v).push(o) : out.set(v, [o]);
    es.push(e);
  }
  if (!es.length) fail('Only open border edges can be extruded. Use Bevel or Loop cut here.');
  for (const [v, l] of out) { const b = unit(l.reduce(add)); to.set(v, V.length); V.push(add(m.V[v], mul(b, d / Math.max(.35, dot(b, l[0]))))); }
  for (const e of es) F.push([e.b, e.a, to.get(e.a), to.get(e.b)]);
  return finish(V, F, m.C, m.S, 'edge', es.map(e => [to.get(e.a), to.get(e.b)]));
}

// Faces around a vertex in counter-clockwise order. Each entry spans edge v-n to edge v-p.
function fan(m, v) {
  const t = topo(m), at = new Map(), ps = new Set(), all = [];
  for (const i of t.vf[v]) {
    const f = m.F[i], j = f.indexOf(v), c = { i, n: f[(j + 1) % f.length], p: f[(j + f.length - 1) % f.length] };
    if (at.has(c.n)) return null;
    at.set(c.n, c); ps.add(c.p); all.push(c);
  }
  const first = all.find(c => !ps.has(c.n)), out = [];
  let c = first || all[0];
  while (c && out.length <= all.length) { out.push(c); c = at.get(c.p); if (c === out[0]) break; }
  return out.length === all.length ? { list: out, closed: !first } : null;
}

// amount: 0..1, a fraction of the widest bevel that still fits.
function bevel(m, keys, amount) {
  const t = topo(m), bev = new Set([...keys].filter(k => t.E.get(k)?.f.length === 2));
  if (!bev.size) fail('Border edges cannot be bevelled.');
  const V = m.V.slice(), touched = new Set(); let short = Infinity;
  for (const k of bev) for (const v of ends(k)) touched.add(v);
  for (const v of touched) for (const k of t.ve[v]) { const e = t.E.get(k); short = Math.min(short, len(sub(m.V[e.a], m.V[e.b]))); }
  const d = short * .48 * amount, corner = new Map(), caps = [];
  const put = (i, v, l) => { if (!corner.has(i)) corner.set(i, new Map()); corner.get(i).set(v, l); };
  const slide = (v, us) => { V.push(add(m.V[v], mul(mean(us.map(u => unit(sub(m.V[u], m.V[v])))), d))); return V.length - 1; };
  for (const v of touched) {
    const fn = fan(m, v); if (!fn) fail('This edge touches a non-manifold point, so it cannot be bevelled.');
    let L = fn.list; const is = u => bev.has(ek(v, u));
    if (fn.closed) { const s = L.findIndex(c => is(c.n)); L = L.slice(s).concat(L.slice(0, s)); }
    const count = L.filter(c => is(c.n)).length, n = L.length;
    if (fn.closed && count === 1) {
      const p1 = slide(v, [L[0].p]), p2 = n > 2 ? slide(v, [L[n - 1].n]) : p1;
      put(L[0].i, v, [p1]); put(L[n - 1].i, v, [p2]);
      if (n === 3) put(L[1].i, v, [p2, p1]);
      else if (n > 3) { put(L[1].i, v, [v, p1]); put(L[n - 2].i, v, [p2, v]); caps.push([p1, v, p2]); }
      continue;
    }
    const sectors = [];
    for (const c of L) if (!sectors.length || is(c.n)) sectors.push([c]); else sectors[sectors.length - 1].push(c);
    const q = sectors.map(s => {
      const free = [...new Set(s.flatMap(c => [c.n, c.p]))].filter(u => !is(u));
      let p;
      if (free.length) p = slide(v, free);
      else {
        const a = unit(sub(m.V[s[0].n], m.V[v])), b = unit(sub(m.V[s[0].p], m.V[v]));
        V.push(add(m.V[v], mul(add(a, b), d / Math.max(.35, len(cross(a, b)))))); p = V.length - 1;
      }
      for (const c of s) put(c.i, v, [p]);
      return p;
    });
    if (q.length > 2) caps.push(q);
  }
  const at = (i, v) => corner.get(i)?.get(v) || [v];
  const F = m.F.map((f, i) => corner.has(i) ? f.flatMap(v => at(i, v)) : f), C = new Map(), pick = [];
  for (const [k, s] of m.C) {
    if (bev.has(k)) continue;
    const e = t.E.get(k); if (!e) continue;
    C.set(ek(at(e.f[0], e.a).at(-1), at(e.f[0], e.b)[0]), s);
  }
  for (const k of bev) {
    const e = t.E.get(k), A = e.f[0], B = e.f[1], q = [at(A, e.b)[0], at(A, e.a)[0], at(B, e.a)[0], at(B, e.b)[0]];
    F.push(q); pick.push([q[0], q[1]], [q[2], q[3]]);
  }
  F.push(...caps);
  return finish(V, F, C, m.S, 'edge', pick);
}

// Walk across quads from an edge. Returns oriented edges and the faces crossed.
function ring(m, key) {
  const t = topo(m), e0 = t.E.get(key), edges = new Map([[key, [e0.a, e0.b]]]), crossed = [];
  for (const start of e0.f) {
    let [a, b] = [e0.a, e0.b], fi = start;
    for (;;) {
      const f = m.F[fi]; if (f.length !== 4 || crossed.some(c => c.f === fi && c.k === ek(a, b))) break;
      const i = f.findIndex((v, j) => ek(v, f[(j + 1) % 4]) === ek(a, b));
      const o = f[i] === a ? [f[(i + 3) % 4], f[(i + 2) % 4]] : [f[(i + 2) % 4], f[(i + 3) % 4]], k = ek(...o);
      if (crossed.some(c => c.f === fi && c.k === k)) break;
      crossed.push({ f: fi, k: ek(a, b) });
      if (edges.has(k)) break;
      edges.set(k, o); [a, b] = o;
      const next = t.E.get(k).f.filter(x => x !== fi);
      if (next.length !== 1) break;
      fi = next[0];
    }
  }
  return { edges, crossed };
}

function loopCut(m, keys, pos) {
  const V = m.V.slice(), C = new Map(m.C), cut = new Map(), cross4 = new Set();
  for (const key of keys) {
    if (cut.has(key)) continue;
    const r = ring(m, key), [a, b] = r.edges.get(key), p = V[a], q = V[b];
    // Mirrored edges must slide the same way, so orient by distance from the mirror plane, then height, then depth.
    const o = Math.abs(p[0]) - Math.abs(q[0]), y = p[1] - q[1], z = p[2] - q[2], E = 1e-5;
    let u = pos;
    if ((Math.abs(o) > E ? o : Math.abs(y) > E ? y : z) > 0) u = 1 - pos;
    if (Math.abs(o) < E && Math.abs(y) < E && Math.abs(z) < E) u = .5;
    for (const [k, [x, w]] of r.edges) {
      if (cut.has(k)) continue;
      const n = V.length; V.push(mix(V[x], V[w], u)); cut.set(k, n);
      const s = m.C.get(k); if (s) { C.delete(k); C.set(ek(x, n), s); C.set(ek(n, w), s); }
    }
    for (const c of r.crossed) cross4.add(c.f);
  }
  const F = [], pick = [];
  m.F.forEach((f, fi) => {
    const c = f.map((v, i) => cut.get(ek(v, f[(i + 1) % f.length])));
    const n = c.filter(x => x !== undefined).length;
    if (!n) return F.push(f);
    if (cross4.has(fi) && f.length === 4 && n === 4) {
      const o = V.length; V.push(mean(c.map(x => V[x])));
      for (let i = 0; i < 4; i++) { F.push([f[i], c[i], o, c[(i + 3) % 4]]); pick.push([c[i], o]); }
      return;
    }
    if (cross4.has(fi) && n === 2) {
      const i = c[0] !== undefined ? 0 : 1, x = c[i], y = c[i + 2];
      if (x !== undefined && y !== undefined) {
        F.push([f[i], x, y, f[(i + 3) % 4]], [x, f[i + 1], f[(i + 2) % 4], y]); pick.push([x, y]); return;
      }
    }
    F.push(f.flatMap((v, i) => c[i] === undefined ? [v] : [v, c[i]]));
  });
  if (!pick.length) fail('A loop cut needs an edge beside a four-sided face.');
  return finish(V, F, C, m.S, 'edge', pick);
}

function connect(m, verts) {
  const s = new Set(verts), F = [], pick = [];
  for (const f of m.F) {
    const at = f.map((v, i) => s.has(v) ? i : -1).filter(i => i >= 0);
    if (at.length === 2 && at[1] - at[0] > 1 && at[1] - at[0] < f.length - 1) {
      const [i, j] = at; F.push(f.slice(i, j + 1), f.slice(j).concat(f.slice(0, i + 1))); pick.push(f[i], f[j]);
    } else F.push(f);
  }
  if (!pick.length) fail('Select two opposite points of one face to connect them.');
  return finish(m.V, F, m.C, m.S, 'vertex', pick);
}

function splitFaces(m, faces) {
  const sel = new Set(faces), V = m.V.slice(), C = new Map(m.C), mid = new Map(), F = [], pick = [];
  for (const i of sel) m.F[i].forEach((a, j, f) => {
    const b = f[(j + 1) % f.length], k = ek(a, b); if (mid.has(k)) return;
    const n = V.length; V.push(mix(V[a], V[b], .5)); mid.set(k, n);
    const s = m.C.get(k); if (s) { C.set(ek(a, n), s); C.set(ek(n, b), s); }
  });
  m.F.forEach((f, i) => {
    const c = f.map((v, j) => mid.get(ek(v, f[(j + 1) % f.length])));
    if (!sel.has(i)) return F.push(f.flatMap((v, j) => c[j] === undefined ? [v] : [v, c[j]]));
    const o = V.length; V.push(centre(m.V, f));
    f.forEach((v, j) => { const q = [v, c[j], o, c[(j + f.length - 1) % f.length]]; F.push(q); pick.push(q); });
  });
  return finish(V, F, C, m.S, 'face', pick);
}

function dissolve(m, keys, mode) {
  const t = topo(m), up = m.F.map((_, i) => i), find = i => up[i] === i ? i : (up[i] = find(up[i])), touched = new Set();
  for (const k of keys) { const e = t.E.get(k); if (e?.f.length === 2) { up[find(e.f[0])] = find(e.f[1]); touched.add(e.a); touched.add(e.b); } }
  const groups = new Map(); m.F.forEach((_, i) => { const r = find(i); groups.has(r) ? groups.get(r).push(i) : groups.set(r, [i]); });
  let F = [], done = 0;
  for (const g of groups.values()) {
    if (g.length === 1) { F.push(m.F[g[0]]); continue; }
    const inside = new Set(g), next = new Map(); let count = 0, ok = true;
    for (const i of g) m.F[i].forEach((a, j, f) => {
      const b = f[(j + 1) % f.length]; if (t.E.get(ek(a, b)).f.every(x => inside.has(x)) && t.E.get(ek(a, b)).f.length > 1) return;
      if (next.has(a)) ok = false; next.set(a, b); count++;
    });
    const loop = []; if (ok && count) { let v = next.keys().next().value; do { loop.push(v); v = next.get(v); } while (v !== loop[0] && v !== undefined && loop.length <= count); }
    if (!ok || loop.length !== count || count < 3) { for (const i of g) F.push(m.F[i]); continue; }
    F.push(loop); done++;
  }
  if (!done) fail('Nothing here can be dissolved.');
  const near = new Map([...touched].map(v => [v, new Set()]));
  for (const f of F) f.forEach((v, i) => { if (near.has(v)) { near.get(v).add(f[(i + 1) % f.length]); near.get(v).add(f[(i + f.length - 1) % f.length]); } });
  const C = new Map(m.C);
  for (const [v, s] of near) {
    if (s.size !== 2) continue;
    const fs = F.filter(f => f.includes(v)); if (fs.some(f => f.length < 4)) continue;
    const [a, b] = s, c = Math.min(C.get(ek(a, v)) || 0, C.get(ek(v, b)) || 0); if (c) C.set(ek(a, b), c);
    F = F.map(f => f.includes(v) ? f.filter(x => x !== v) : f);
    for (const [x, y] of [[a, b], [b, a]]) if (near.has(x)) { near.get(x).delete(v); near.get(x).add(y); }
  }
  return finish(m.V, F, C, m.S, mode, []);
}

function remove(m, mode, ids) {
  const s = new Set(ids);
  const F = m.F.filter((f, i) => mode === 'face' ? !s.has(i) : mode === 'vertex' ? !f.some(v => s.has(v)) : !f.some((v, j) => s.has(ek(v, f[(j + 1) % f.length]))));
  return finish(m.V, F, m.C, m.S, mode, []);
}

function merge(m, groups, mode) {
  const V = m.V.slice(), to = new Map(), kept = [];
  for (const g of groups) { if (g.length < 2) continue; const p = mean(g.map(v => m.V[v])); V[g[0]] = p; kept.push(g[0]); for (const v of g) to.set(v, g[0]); }
  if (!kept.length) fail('Select at least two points to merge.');
  const r = v => to.has(v) ? to.get(v) : v, C = new Map();
  for (const [k, s] of m.C) { const [a, b] = ends(k); if (r(a) !== r(b)) C.set(ek(r(a), r(b)), s); }
  // Zero-area pairs left behind by a collapse (two faces with the same points) are removed together.
  const F = m.F.map(f => f.map(r)), clean = F.map(f => f.filter((v, i) => v !== f[(i + 1) % f.length])), seen = new Map();
  clean.forEach((f, i) => { const k = f.slice().sort((a, b) => a - b).join(); seen.has(k) ? seen.get(k).push(i) : seen.set(k, [i]); });
  const bad = new Set([...seen.values()].filter(l => l.length > 1).flat());
  return finish(V, F.filter((_, i) => !bad.has(i)), C, m.S, 'vertex', kept);
}

// The border loop through an open edge, ordered as the face that would fill the hole.
function holeLoop(m, key) {
  const t = topo(m), e = t.E.get(key); if (!e || e.f.length !== 1) return null;
  const next = new Map(); for (const x of t.E.values()) if (x.f.length === 1) next.set(x.b, x.a);
  const loop = []; let v = e.b; do { loop.push(v); v = next.get(v); } while (v !== undefined && v !== e.b && loop.length <= next.size);
  return v === e.b && loop.length > 2 ? loop : null;
}
function holes(m, keys) {
  const out = [], seen = new Set();
  for (const k of keys) { const l = holeLoop(m, k); if (!l) continue; const id = l.slice().sort((a, b) => a - b).join(); if (!seen.has(id)) { seen.add(id); out.push(l); } }
  return out;
}
function fill(m, mode, ids, groups) {
  let add = [];
  if (mode === 'edge') { add = holes(m, ids); if (!add.length) fail('Select an edge on the rim of a hole to fill it.'); }
  else for (const g of groups) {
    if (g.length < 3) fail('Select three or more points to make a face.');
    const ps = g.map(v => m.V[v]), c = mean(ps);
    let n = [0, 0, 0]; for (let i = 0; i < ps.length; i++) for (let j = i + 1; j < ps.length; j++) { const x = cross(sub(ps[i], c), sub(ps[j], c)); n = add3(n, dot(x, n) < 0 ? mul(x, -1) : x); }
    n = unit(n); const x = unit(sub(ps[0], c)), y = cross(n, x);
    let f = g.slice().sort((a, b) => ang(a) - ang(b)); function ang(v) { const d = sub(m.V[v], c); return Math.atan2(dot(d, y), dot(d, x)); }
    const has = new Set(m.F.flatMap(q => q.map((v, i) => v + '>' + q[(i + 1) % q.length]))), clash = l => l.some((v, i) => has.has(v + '>' + l[(i + 1) % l.length]));
    if (clash(f)) f = f.reverse(); if (clash(f)) fail('Those points already enclose a face.');
    add.push(f);
  }
  return finish(m.V, [...m.F, ...add], m.C, m.S, 'face', add);
}
const add3 = add;

function bridge(m, mode, ids) {
  let loops, F = m.F;
  if (mode === 'face') { loops = ids.map(i => m.F[i]); const s = new Set(ids); F = F.filter((_, i) => !s.has(i)); }
  else loops = holes(m, ids);
  if (loops.length !== 2) fail(mode === 'face' ? 'Select exactly two faces to bridge.' : 'Select an edge on each of two open rims to bridge.');
  const A = loops[0], B = loops[1].slice().reverse(), n = A.length;
  if (B.length !== n) fail(`The two ends need the same number of points (${n} and ${B.length}).`);
  if (A.some(v => B.includes(v))) fail('Those two ends touch each other, so there is nothing to bridge.');
  let best = 0, cost = Infinity;
  for (let s = 0; s < n; s++) { let c = 0; for (let i = 0; i < n; i++) { const d = sub(m.V[A[i]], m.V[B[(i + s) % n]]); c += dot(d, d); } if (c < cost - 1e-9) { cost = c; best = s; } }
  const left = topo({ V: m.V, F }).E;
  if (A.some((a, i) => left.has(ek(a, B[(i + best) % n])))) fail('Those faces share an edge line. Inset both first, then bridge.');
  const add = A.map((a, i) => [a, A[(i + 1) % n], B[(i + 1 + best) % n], B[(i + best) % n]]);
  return finish(m.V, [...F, ...add], m.C, m.S, 'face', add);
}

function duplicate(m, faces, offset) {
  const V = m.V.slice(), to = new Map(), C = new Map(m.C), S = new Map(m.S);
  const r = v => { if (!to.has(v)) { to.set(v, V.length); V.push(add(m.V[v], offset)); if (S.has(v)) S.set(to.get(v), S.get(v)); } return to.get(v); };
  const fs = faces.map(i => m.F[i].map(r));
  for (const [k, s] of m.C) { const [a, b] = ends(k); if (to.has(a) && to.has(b)) C.set(ek(to.get(a), to.get(b)), s); }
  return finish(V, [...m.F, ...fs], C, S, 'face', fs);
}
const flip = m => ({ ...m, F: m.F.map(f => f.slice().reverse()) });
function join(m, o) {
  const n = m.V.length, C = new Map(m.C), S = new Map(m.S), fs = o.F.map(f => f.map(v => v + n));
  for (const [k, s] of o.C) { const [a, b] = ends(k); C.set(ek(a + n, b + n), s); } for (const [v, s] of o.S) S.set(v + n, s);
  return finish([...m.V, ...o.V], [...m.F, ...fs], C, S, 'face', fs);
}
function relax(m, verts) {
  const t = topo(m), V = m.V.slice();
  for (const v of verts) { const ns = t.ve[v].map(k => { const [a, b] = ends(k); return m.V[a === v ? b : a]; }); if (ns.length) V[v] = mix(m.V[v], mean(ns), .5); }
  return { ...m, V };
}
function flatten(m, groups) {
  const V = m.V.slice(), t = topo(m);
  for (const g of groups) {
    const s = new Set(g), c = mean(g.map(v => m.V[v])); let fs = [...new Set(g.flatMap(v => t.vf[v]))]; const full = fs.filter(i => m.F[i].every(v => s.has(v))); if (full.length) fs = full;
    const n = unit(fs.reduce((a, i) => add(a, normal(m.V, m.F[i])), [0, 0, 0])); if (!len(n)) continue;
    for (const v of g) V[v] = sub(m.V[v], mul(n, dot(sub(m.V[v], c), n)));
  }
  return { ...m, V };
}

// Keep the half on one side (sign +1 or -1 in x) and mirror it.
function symmetrize(m, sign = 1) {
  const EPS = 1e-4, V = m.V.map(p => Math.abs(p[0]) < EPS ? [0, p[1], p[2]] : p), F = [], C = new Map(m.C), S = new Map(m.S), cut = new Map();
  const side = v => V[v][0] * sign;
  for (const f of m.F) {
    if (f.every(v => side(v) <= 0)) continue;
    if (f.every(v => side(v) >= 0)) { F.push(f); continue; }
    const g = [];
    f.forEach((a, i) => {
      const b = f[(i + 1) % f.length], x = side(a), y = side(b);
      if (x >= 0) g.push(a);
      if (x * y < 0) {
        const k = ek(a, b);
        if (!cut.has(k)) { const p = mix(V[a], V[b], x / (x - y)); p[0] = 0; cut.set(k, V.length); V.push(p); const s = m.C.get(k); if (s) { C.set(ek(a, cut.get(k)), s); C.set(ek(b, cut.get(k)), s); } }
        g.push(cut.get(k));
      }
    });
    F.push(g);
  }
  if (!F.length) fail('There is nothing on that side to mirror.');
  const to = new Map(), r = v => { if (V[v][0] === 0) return v; if (!to.has(v)) { to.set(v, V.length); V.push([-V[v][0], V[v][1], V[v][2]]); } return to.get(v); };
  const back = F.map(f => f.map(r).reverse());
  for (const [k, s] of [...C]) { const [a, b] = ends(k), x = to.get(a) ?? (V[a][0] === 0 ? a : -1), y = to.get(b) ?? (V[b][0] === 0 ? b : -1); if (x >= 0 && y >= 0) C.set(ek(x, y), s); }
  for (const [v, s] of [...S]) if (to.has(v)) S.set(to.get(v), s);
  return finish(V, [...F, ...back], C, S, 'vertex', []);
}

// For each vertex, the one at its mirror position (-1 when there is none).
function mirrorMap(m) {
  const Q = 1e3, T = 2e-4, grid = new Map(), id = (x, y, z) => x + ',' + y + ',' + z;
  m.V.forEach((p, i) => { const k = id(...p.map(c => Math.floor(c * Q))); grid.has(k) ? grid.get(k).push(i) : grid.set(k, [i]); });
  return m.V.map((p, self) => {
    const q = [-p[0], p[1], p[2]], r = q.map(c => [...new Set([Math.floor((c - T) * Q), Math.floor((c + T) * Q)])]);
    if (Math.abs(p[0]) < T) return self;
    for (const x of r[0]) for (const y of r[1]) for (const z of r[2]) for (const i of grid.get(id(x, y, z)) || []) if (len(sub(m.V[i], q)) < T) return i;
    return -1;
  });
}

// ---------- selection helpers ----------
function edgeLoop(m, key) {
  const t = topo(m), out = new Set([key]), e0 = t.E.get(key);
  for (const dir of [[e0.a, e0.b], [e0.b, e0.a]]) {
    let k = key, v = dir[1];
    for (;;) {
      const e = t.E.get(k), rim = e.f.length === 1; let c;
      if (rim) c = t.ve[v].filter(x => x !== k && t.E.get(x).f.length === 1);
      else { if (t.ve[v].length !== 4 || t.vf[v].length !== 4) break; c = t.ve[v].filter(x => x !== k && !t.E.get(x).f.some(i => e.f.includes(i))); }
      if (c.length !== 1 || out.has(c[0])) break;
      k = c[0]; out.add(k); const [a, b] = ends(k); v = a === v ? b : a;
    }
  }
  return [...out];
}
function vertsOf(m, mode, ids) {
  const s = new Set();
  for (const i of ids) for (const v of mode === 'vertex' ? [i] : mode === 'edge' ? ends(i) : m.F[i]) s.add(v);
  return [...s];
}
function convert(m, from, ids, to) {
  if (from === to) return [...ids];
  const s = new Set(vertsOf(m, from, ids));
  if (to === 'vertex') return [...s];
  if (to === 'face') return m.F.flatMap((f, i) => f.every(v => s.has(v)) ? [i] : []);
  if (from === 'face') return [...new Set([...ids].flatMap(i => m.F[i].map((v, j, f) => ek(v, f[(j + 1) % f.length]))))];
  return [...topo(m).E.values()].filter(e => s.has(e.a) && s.has(e.b)).map(e => e.k);
}
function islands(m, verts, keys) { // groups of vertices joined by the given edges
  const up = new Map(verts.map(v => [v, v])), find = v => up.get(v) === v ? v : (up.set(v, find(up.get(v))), up.get(v));
  for (const k of keys) { const [a, b] = ends(k); if (up.has(a) && up.has(b)) up.set(find(a), find(b)); }
  const g = new Map(); for (const v of verts) { const r = find(v); g.has(r) ? g.get(r).push(v) : g.set(r, [v]); }
  return [...g.values()];
}

// Triangles as corner positions within the face; ear clipping for faces with more than four sides.
function triangulate(V, f) {
  const n = f.length;
  if (n === 3) return [[0, 1, 2]];
  const N = normal(V, f), P = f.map(v => V[v]), area = (a, b, c) => dot(cross(sub(P[b], P[a]), sub(P[c], P[a])), N);
  if (n === 4) {
    const s = Math.min(area(0, 1, 2), area(0, 2, 3)), r = Math.min(area(1, 2, 3), area(1, 3, 0));
    return s >= r - 1e-9 ? [[0, 1, 2], [0, 2, 3]] : [[1, 2, 3], [1, 3, 0]];
  }
  const idx = P.map((_, i) => i), out = [];
  while (idx.length > 3) {
    let best = -1, score = -Infinity;
    for (let i = 0; i < idx.length; i++) {
      const a = idx[(i + idx.length - 1) % idx.length], b = idx[i], c = idx[(i + 1) % idx.length], ar = area(a, b, c);
      if (ar <= 1e-12 || idx.some(p => p !== a && p !== b && p !== c && area(a, b, p) >= 0 && area(b, c, p) >= 0 && area(c, a, p) >= 0)) continue;
      const q = ar / (dot(sub(P[a], P[c]), sub(P[a], P[c])) + 1e-9); if (q > score) { score = q; best = i; }
    }
    if (best < 0) best = 0;
    const l = idx.length; out.push([idx[(best + l - 1) % l], idx[best], idx[(best + 1) % l]]); idx.splice(best, 1);
  }
  out.push(idx.slice()); return out;
}

// ---------- Catmull-Clark ----------
// plan() works out connectivity once; evaluate() then only moves points, which keeps dragging fast.
function plan(m, depth) {
  const nF = m.F.length, off = new Int32Array(nF + 1); m.F.forEach((f, i) => off[i + 1] = off[i] + f.length);
  const idx = new Int32Array(off[nF]), fe = new Int32Array(off[nF]), id = new Map(), E0 = [], E1 = [], A = [], B = [], sharp = [];
  m.F.forEach((f, i) => f.forEach((a, j) => {
    const b = f[(j + 1) % f.length], k = ek(a, b), c = off[i] + j; idx[c] = a;
    let e = id.get(k); if (e === undefined) { id.set(k, e = E0.length); E0.push(a); E1.push(b); A.push(i); B.push(-1); sharp.push(m.C.get(k) || 0); }
    else if (B[e] < 0) B[e] = i; else sharp[e] = 1e6; // more than two faces: hold as a crease
    fe[c] = e;
  }));
  const vs = new Float32Array(m.V.length); for (const [v, s] of m.S) vs[v] = s;
  let l = { nV: m.V.length, nE: E0.length, nF, off, idx, fe, E0: Int32Array.from(E0), E1: Int32Array.from(E1), A: Int32Array.from(A), B: Int32Array.from(B), sh: Float32Array.from(sharp), vs };
  const levels = [rules(l)];
  for (let i = 0; i < depth; i++) levels.push(l = rules(refine(l)));
  return { levels, last: l, isoEdges: E0.length << depth, shading: shading(m, l, depth) };
}
function rules(l) {
  const { nV, nE, E0, E1, B, sh } = l;
  l.val = new Int32Array(nV); l.ne = new Int32Array(nV); l.k = new Int32Array(nV); l.c0 = new Int32Array(nV).fill(-1); l.c1 = new Int32Array(nV).fill(-1); l.w = new Float32Array(nV);
  for (let c = 0; c < l.idx.length; c++) l.val[l.idx[c]]++;
  for (let e = 0; e < nE; e++) {
    const s = B[e] < 0 ? 1e6 : sh[e];
    for (let q = 0; q < 2; q++) { const v = q ? E1[e] : E0[e], o = q ? E0[e] : E1[e]; l.ne[v]++; if (s > 0) { if (l.k[v] === 0) l.c0[v] = o; else if (l.k[v] === 1) l.c1[v] = o; l.k[v]++; l.w[v] += s; } }
  }
  for (let v = 0; v < nV; v++) l.w[v] = l.k[v] ? Math.min(1, l.w[v] / l.k[v]) : 0;
  return l;
}
function refine(l) {
  const { nV, nE, nF, off, idx, fe, E0, E1, B, sh } = l, nC = idx.length, r = { nV: nV + nE + nF, nE: 2 * nE + nC, nF: nC };
  r.off = new Int32Array(nC + 1); r.idx = new Int32Array(4 * nC); r.fe = new Int32Array(4 * nC);
  r.E0 = new Int32Array(r.nE); r.E1 = new Int32Array(r.nE); r.A = new Int32Array(r.nE).fill(-1); r.B = new Int32Array(r.nE).fill(-1); r.sh = new Float32Array(r.nE); r.vs = new Float32Array(r.nV);
  for (let v = 0; v < nV; v++) r.vs[v] = Math.max(0, l.vs[v] - 1);
  for (let e = 0; e < nE; e++) { r.E0[2 * e] = E0[e]; r.E1[2 * e] = nV + e; r.E0[2 * e + 1] = nV + e; r.E1[2 * e + 1] = E1[e]; r.sh[2 * e] = r.sh[2 * e + 1] = Math.max(0, sh[e] - 1); }
  const half = (e, v) => 2 * e + (E0[e] === v ? 0 : 1);
  for (let f = 0; f < nF; f++) for (let c = off[f]; c < off[f + 1]; c++) {
    const p = c === off[f] ? off[f + 1] - 1 : c - 1, v = idx[c], q = 4 * c; r.off[c + 1] = q + 4;
    r.idx[q] = v; r.idx[q + 1] = nV + fe[c]; r.idx[q + 2] = nV + nE + f; r.idx[q + 3] = nV + fe[p];
    r.fe[q] = half(fe[c], v); r.fe[q + 1] = 2 * nE + c; r.fe[q + 2] = 2 * nE + p; r.fe[q + 3] = half(fe[p], v);
    r.E0[2 * nE + c] = nV + fe[c]; r.E1[2 * nE + c] = nV + nE + f;
    for (let i = 0; i < 4; i++) { const e = r.fe[q + i]; if (r.A[e] < 0) r.A[e] = c; else if (r.B[e] < 0) r.B[e] = c; }
  }
  return r;
}
function step(l, P) {
  const { nV, nE, nF, off, idx, E0, E1, A, B, sh } = l, R = new Float32Array(3 * (nV + nE + nF)), eo = 3 * nV, fo = 3 * (nV + nE);
  for (let f = 0; f < nF; f++) {
    let x = 0, y = 0, z = 0; const n = off[f + 1] - off[f];
    for (let c = off[f]; c < off[f + 1]; c++) { const v = 3 * idx[c]; x += P[v]; y += P[v + 1]; z += P[v + 2]; }
    const o = fo + 3 * f; R[o] = x / n; R[o + 1] = y / n; R[o + 2] = z / n;
  }
  const Q = new Float32Array(3 * nV), D = new Float32Array(3 * nV);
  for (let f = 0; f < nF; f++) for (let c = off[f]; c < off[f + 1]; c++) { const v = 3 * idx[c], o = fo + 3 * f; Q[v] += R[o]; Q[v + 1] += R[o + 1]; Q[v + 2] += R[o + 2]; }
  for (let e = 0; e < nE; e++) {
    const a = 3 * E0[e], b = 3 * E1[e], o = eo + 3 * e, s = B[e] < 0 ? 1 : Math.min(1, sh[e]), fa = fo + 3 * A[e], fb = fo + 3 * B[e];
    for (let i = 0; i < 3; i++) { const mid = (P[a + i] + P[b + i]) / 2; D[a + i] += mid; D[b + i] += mid; R[o + i] = s >= 1 ? mid : mid * s + (1 - s) * (mid / 2 + (R[fa + i] + R[fb + i]) / 4); }
  }
  for (let v = 0; v < nV; v++) {
    const n = l.val[v], ne = l.ne[v], k = l.k[v], w = l.w[v], cs = Math.min(1, l.vs[v]), a = 3 * l.c0[v], b = 3 * l.c1[v];
    for (let i = 0; i < 3; i++) {
      const o = 3 * v + i, p = P[o]; if (!n) { R[o] = p; continue; }
      let r = (Q[o] / n + 2 * D[o] / ne + (n - 3) * p) / n;
      if (k === 2) r += w * ((6 * p + P[a + i] + P[b + i]) / 8 - r); else if (k > 2) r += w * (p - r);
      R[o] = r + cs * (p - r);
    }
  }
  return R;
}
// Render vertices: a point is split where the shading must break across a crease.
function shading(m, l, depth) {
  const nC = l.idx.length, hard = new Uint8Array(l.nE), flag = new Uint8Array(l.nV);
  // A crease is drawn hard if it outlasts the shown levels, so read the sharpness left at the last level.
  for (let e = 0; e < l.nE; e++) if (depth === 0 || l.sh[e] > 0) { hard[e] = 1; flag[l.E0[e]] = flag[l.E1[e]] = 1; }
  const up = new Int32Array(nC).map((_, i) => i), find = i => { while (up[i] !== i) i = up[i] = up[up[i]]; return i; };
  const at = (f, v) => { for (let c = l.off[f]; c < l.off[f + 1]; c++) if (l.idx[c] === v) return c; return -1; };
  for (let e = 0; e < l.nE; e++) if (!hard[e] && l.B[e] >= 0) for (const v of [l.E0[e], l.E1[e]]) if (flag[v]) up[find(at(l.A[e], v))] = find(at(l.B[e], v));
  const src = [], corner = new Int32Array(nC), plain = new Int32Array(l.nV).fill(-1), split = new Map(), first = new Int32Array(l.nV).fill(-1);
  for (let c = 0; c < nC; c++) {
    const v = l.idx[c]; let r;
    if (!flag[v]) { if (plain[v] < 0) { plain[v] = src.length; src.push(v); } r = plain[v]; }
    else { const g = find(c); r = split.get(g); if (r === undefined) { split.set(g, r = src.length); src.push(v); } }
    corner[c] = r; if (first[v] < 0) first[v] = r;
  }
  const tri = [];
  if (depth === 0) m.F.forEach((f, i) => { for (const t of triangulate(m.V, f)) for (const j of t) tri.push(corner[l.off[i] + j]); });
  else for (let c = 0; c < nC; c += 4) tri.push(corner[c], corner[c + 1], corner[c + 2], corner[c], corner[c + 2], corner[c + 3]);
  const iso = new Uint32Array(depth ? 2 * (l.nE && plannedIso(m, depth)) : 0);
  for (let e = 0; e < iso.length / 2; e++) { iso[2 * e] = first[l.E0[e]]; iso[2 * e + 1] = first[l.E1[e]]; }
  return { src: Int32Array.from(src), corner, tri: Uint32Array.from(tri), iso };
}
const plannedIso = (m, depth) => topo(m).E.size << depth;
function evaluate(pl, V) {
  let P = new Float32Array(3 * V.length); V.forEach((p, i) => P.set(p, 3 * i));
  for (let i = 0; i < pl.levels.length - 1; i++) P = step(pl.levels[i], P);
  return P;
}
// Interleaved position + normal for drawing.
function shade(pl, P) {
  const { src, corner } = pl.shading, l = pl.last, N = new Float32Array(3 * src.length), out = new Float32Array(6 * src.length);
  for (let f = 0; f < l.nF; f++) {
    const s = l.off[f], n = l.off[f + 1] - s; let x = 0, y = 0, z = 0;
    for (let i = 0; i < n; i++) { const a = 3 * l.idx[s + i], b = 3 * l.idx[s + (i + 1) % n], c = 3 * l.idx[s];
      const ax = P[a] - P[c], ay = P[a + 1] - P[c + 1], az = P[a + 2] - P[c + 2], bx = P[b] - P[c], by = P[b + 1] - P[c + 1], bz = P[b + 2] - P[c + 2];
      x += ay * bz - az * by; y += az * bx - ax * bz; z += ax * by - ay * bx; }
    for (let i = 0; i < n; i++) { const r = 3 * corner[s + i]; N[r] += x; N[r + 1] += y; N[r + 2] += z; }
  }
  for (let i = 0; i < src.length; i++) {
    const p = 3 * src[i], q = 3 * i, d = Math.hypot(N[q], N[q + 1], N[q + 2]) || 1;
    out.set([P[p], P[p + 1], P[p + 2], N[q] / d, N[q + 1] / d, N[q + 2] / d], 6 * i);
  }
  return out;
}
// ---------- live surface ----------
// surface(m, depth) gives {nF, tri, iso, update(V) -> {data, low}} for drawing, from WebAssembly when it is ready and
// wanted, otherwise from the JavaScript above. The WebAssembly side holds one surface at a time: a new one replaces the last.
let wasm = null;
async function loadWasm(base64) {
  const r = await WebAssembly.instantiate(Uint8Array.from(atob(base64), c => c.charCodeAt(0)), {}); wasm = r.instance.exports;
}
function surface(m, depth, fast = true) {
  if (fast && wasm) try { return wasmSurface(m, depth); } catch (e) { if (!(e instanceof WebAssembly.RuntimeError)) throw e; } // out of memory: use JavaScript
  const pl = plan(m, depth);
  return { engine: 'js', nF: pl.last.nF, tri: pl.shading.tri, iso: pl.shading.iso, update(V) { const P = evaluate(pl, V); let low = Infinity; for (let i = 1; i < P.length; i += 3) low = Math.min(low, P[i]); return { data: shade(pl, P), low: V.length ? low : 0 }; } };
}
function wasmSurface(m, depth) {
  const t = topo(m), nE = t.E.size, nC = m.F.reduce((n, f) => n + f.length, 0), id = new Map(); let i = 0, c = 0;
  wasm.begin(m.V.length, nE, m.F.length, nC);
  const ints = (f, n) => new Int32Array(wasm.memory.buffer, wasm.field(f), n), floats = (f, n) => new Float32Array(wasm.memory.buffer, wasm.field(f), n);
  const off = ints(0, m.F.length + 1), idx = ints(1, nC), fe = ints(2, nC), E0 = ints(3, nE), E1 = ints(4, nE), A = ints(5, nE), B = ints(6, nE), sh = floats(7, nE), vs = floats(8, m.V.length);
  for (const e of t.E.values()) { E0[i] = e.a; E1[i] = e.b; A[i] = e.f[0]; B[i] = e.f.length > 1 ? e.f[1] : -1; sh[i] = e.f.length > 2 ? 1e6 : m.C.get(e.k) || 0; id.set(e.k, i++); }
  m.F.forEach((f, j) => { for (let q = 0; q < f.length; q++) { idx[c] = f[q]; fe[c++] = id.get(ek(f[q], f[(q + 1) % f.length])); } off[j + 1] = c; });
  for (const [v, s] of m.S) vs[v] = s;
  wasm.build(depth, nE); const nF = wasm.count(2), nR = wasm.count(0);
  let tri; if (depth) tri = new Uint32Array(wasm.memory.buffer, wasm.field(11), nF * 6);
  else { tri = []; let o = 0; for (const f of m.F) { for (const x of triangulate(m.V, f)) for (const j of x) tri.push(wasm.cornerAt(o + j)); o += f.length; } tri = Uint32Array.from(tri); }
  const P = floats(9, 4 * m.V.length), data = floats(10, 6 * nR);
  return { engine: 'wasm', nF, tri, iso: new Uint32Array(wasm.memory.buffer, wasm.field(12), 2 * wasm.count(1)), update(V) { for (let v = 0, o = 0; v < V.length; v++, o += 4) { const p = V[v]; P[o] = p[0]; P[o + 1] = p[1]; P[o + 2] = p[2]; } wasm.update(); return { data, low: V.length ? wasm.lowest() : 0 }; } };
}
// The subdivided result as an ordinary mesh.
function subdivided(m, depth) {
  if (!depth) return m;
  const pl = plan(m, depth), P = evaluate(pl, m.V), l = pl.last, V = [], F = [], C = new Map(), S = new Map();
  for (let i = 0; i < l.nV; i++) V.push([P[3 * i], P[3 * i + 1], P[3 * i + 2]]);
  for (let f = 0; f < l.nF; f++) F.push(Array.from(l.idx.subarray(l.off[f], l.off[f + 1])));
  for (let e = 0; e < l.nE; e++) if (l.sh[e] > 0) C.set(ek(l.E0[e], l.E1[e]), Math.min(10, l.sh[e]));
  l.vs.forEach((s, v) => { if (s > 0) S.set(v, s); });
  return mesh(V, F, C, S);
}

// ---------- shapes ----------
function cube(s = 1) { const V = []; for (const y of [-s, s]) for (const [x, z] of [[-s, s], [s, s], [s, -s], [-s, -s]]) V.push([x, y, z]); return mesh(V, [[3, 2, 1, 0], [4, 5, 6, 7], [0, 1, 5, 4], [1, 2, 6, 5], [2, 3, 7, 6], [3, 0, 4, 7]]); }
function ball() { const m = subdivided(cube(), 1); m.V = m.V.map(p => mul(unit(p), 1.1)); return m; }
function plane(n = 2) { const V = [], F = [], w = n + 1; for (let j = 0; j <= n; j++) for (let i = 0; i <= n; i++) V.push([2 * i / n - 1, 0, 1 - 2 * j / n]); for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) { const a = j * w + i; F.push([a, a + 1, a + w + 1, a + w]); } return mesh(V, F); }
function lathe(n, rows, caps) { // rows: [radius, height] from bottom to top; no point sits off the mirror pairing
  const V = [], F = []; for (const [r, y] of rows) for (let i = 0; i < n; i++) { const a = (i + .5) / n * 2 * Math.PI; V.push([r * Math.sin(a), y, r * Math.cos(a)]); }
  for (let j = 0; j + 1 < rows.length; j++) for (let i = 0; i < n; i++) { const a = j * n + i, b = j * n + (i + 1) % n; F.push([a, b, b + n, a + n]); }
  if (caps) { const t = (rows.length - 1) * n; F.push(Array.from({ length: n }, (_, i) => n - 1 - i), Array.from({ length: n }, (_, i) => t + i)); }
  return mesh(V, F);
}
const cylinder = () => lathe(8, [[1, -1], [1, 1]], true);
function torus(n = 10, k = 6) { const V = [], F = []; for (let i = 0; i < n; i++) for (let j = 0; j < k; j++) { const a = (i + .5) / n * 2 * Math.PI, b = j / k * 2 * Math.PI, r = 1 + .42 * Math.cos(b); V.push([r * Math.sin(a), .42 * Math.sin(b), r * Math.cos(a)]); } for (let i = 0; i < n; i++) for (let j = 0; j < k; j++) { const p = i * k + j, q = i * k + (j + 1) % k, r = (i + 1) % n * k; F.push([p, r + j, r + (j + 1) % k, q]); } return mesh(V, F); }
const nearest = (m, p, n) => { let b = 0, s = -Infinity; m.F.forEach((f, i) => { const d = dot(normal(m.V, f), n) - len(sub(centre(m.V, f), p)); if (d > s) { s = d; b = i; } }); return b; };
function mug() {
  // Eight sides with flat faces on +x and -x, so the handle grows from one clean column.
  let m = lathe(8, [[.86, 0], [1, .55], [1, 1.35], [1, 1.9]], true), r;
  r = lift(m, [m.F.length - 1], 0, .14); r = lift(r.m, r.ids, -1.6, .02); m = r.m;
  const lo = nearest(m, [1, .3, 0], [1, 0, 0]), hi = nearest(m, [1, 1.62, 0], [1, 0, 0]);
  r = lift(m, [lo, hi].sort((a, b) => a - b), .34, .12); m = r.m;
  m.V = m.V.slice(); for (const v of vertsOf(m, 'face', r.ids)) { const p = m.V[v]; m.V[v] = [p[0], p[1], p[2] * .72]; }
  r = lift(m, r.ids, .3, 0); m = r.m; m.V = m.V.slice();
  for (const i of r.ids) { const c = centre(m.V, m.F[i]), up = c[1] < .95; for (const v of m.F[i]) { const p = m.V[v], outer = up ? c[1] - p[1] : p[1] - c[1]; m.V[v] = [c[0] - .16 + outer * .9 + .12, c[1] + (up ? 1 : -1) * .2, p[2]]; } }
  r = bridge(m, 'face', r.ids); m = r.m;
  const t = topo(m); // crisp foot
  for (const e of t.E.values()) if (m.V[e.a][1] < .01 && m.V[e.b][1] < .01) m.C.set(e.k, 2.5);
  return m;
}
function jack() { let m = cube(.6), r = lift(m, [0], .7, .12); m = r.m; for (const n of [[0, 1, 0], [1, 0, 0], [-1, 0, 0], [0, 0, 1], [0, 0, -1]]) m = lift(m, [nearest(m, mul(n, .6), n)], .7, .12).m; const ax = []; m.F.forEach((f, i) => { if (len(centre(m.V, f)) > 1.2) ax.push(i); }); return lift(m, ax, .25, -.16).m; }
function rocket() {
  let m = lathe(8, [[.5, 0], [.78, .5], [.86, 1.3], [.62, 2.2], [.12, 3]], true); const fins = [];
  for (const n of [[1, 0, 0], [-1, 0, 0], [0, 0, 1], [0, 0, -1]]) fins.push(nearest(m, mul(n, .7).map((c, i) => i === 1 ? .25 : c), n));
  let r = lift(m, fins, .45, .13); m = r.m; m.V = m.V.slice(); for (const v of vertsOf(m, 'face', r.ids)) m.V[v] = add(m.V[v], [0, -.3, 0]);
  r = lift(m, r.ids, .3, .03); m = r.m; m.V = m.V.slice(); for (const v of vertsOf(m, 'face', r.ids)) m.V[v] = add(m.V[v], [0, -.35, 0]);
  const b = m.F.findIndex(f => f.length === 8 && centre(m.V, f)[1] < .01); r = lift(m, [b], 0, .12); r = lift(r.m, r.ids, -.3, 0); m = r.m;
  const low = Math.min(...m.V.map(p => p[1])); m.V = m.V.map(p => [p[0], p[1] - low, p[2]]); return m;
}

// ---------- files ----------
const pack = m => ({ v: m.V.flat().map(x => +x.toFixed(5)), f: m.F, c: [...m.C].map(([k, s]) => [...ends(k), s]), k: [...m.S] });
function unpack(o) {
  const V = []; for (let i = 0; i + 2 < o.v.length; i += 3) V.push([+o.v[i], +o.v[i + 1], +o.v[i + 2]]);
  if (V.some(p => !p.every(Number.isFinite)) || !Array.isArray(o.f) || o.f.some(f => f.some(v => !(v >= 0 && v < V.length)))) fail('That file is damaged.');
  return finish(V, o.f, new Map((o.c || []).map(([a, b, s]) => [ek(a, b), +s])), new Map(o.k || []), 'vertex').m;
}
function toOBJ(m) { return '# Catmull-Clark modeler\n' + m.V.map(p => 'v ' + p.map(x => +x.toFixed(5)).join(' ')).join('\n') + '\n' + m.F.map(f => 'f ' + f.map(v => v + 1).join(' ')).join('\n') + '\n'; }
function fromOBJ(text) {
  const V = [], F = [];
  for (const line of text.split(/\r?\n/)) {
    const w = line.trim().split(/\s+/);
    if (w[0] === 'v') V.push([+w[1], +w[2], +w[3]]);
    else if (w[0] === 'f') F.push(w.slice(1).map(x => { const i = parseInt(x); return i < 0 ? V.length + i : i - 1; }));
  }
  if (!F.length) fail('No faces were found in that file.');
  return unpack({ v: V.flat(), f: F });
}
function toSTL(m, size) { // binary, millimetres, z up
  const lo = m.V[0].slice(), hi = lo.slice();
  for (const p of m.V) for (let i = 0; i < 3; i++) { lo[i] = Math.min(lo[i], p[i]); hi[i] = Math.max(hi[i], p[i]); }
  const s = size / Math.max(hi[0] - lo[0], hi[1] - lo[1], hi[2] - lo[2]), P = m.V.map(p => [p[0] * s, -p[2] * s, (p[1] - lo[1]) * s]), T = [];
  for (const f of m.F) for (const t of triangulate(m.V, f)) T.push(t.map(i => P[f[i]]));
  const d = new DataView(new ArrayBuffer(84 + 50 * T.length)); d.setUint32(80, T.length, true);
  T.forEach((t, i) => { let o = 84 + 50 * i; for (const p of [unit(cross(sub(t[1], t[0]), sub(t[2], t[0]))), ...t]) for (const x of p) { d.setFloat32(o, x, true); o += 4; } });
  return d.buffer;
}

return { ek, ends, add, sub, mul, dot, cross, len, unit, mix, mean, mesh, topo, normal, centre, lift, extrudeEdges, bevel, ring, loopCut, connect, splitFaces, dissolve, remove, merge, fill, bridge, holes, duplicate, flip, join, relax, flatten, symmetrize, mirrorMap, edgeLoop, vertsOf, convert, islands, triangulate, plan, evaluate, shade, subdivided, loadWasm, surface, hasWasm: () => !!wasm, shapes: { cube, ball, cylinder, plane, torus, mug, jack, rocket }, pack, unpack, toOBJ, fromOBJ, toSTL };
})();
if (typeof module !== 'undefined') module.exports = M3D;
