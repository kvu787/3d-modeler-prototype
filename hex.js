// Hexagon smoothing. Works on the dual: lay a triangle mesh with one point per future cell, refine it with Loop
// subdivision, then swap points and triangles. Loop only ever adds points where six triangles meet, so every new cell is a
// hexagon, exactly three cells meet at every corner, and the count of other cells never grows.
// Each step is a fixed weighted average of points, so connectivity is worked out once and dragging only re-applies weights.
(() => {
const { ek, topo, fan, centre, mesh } = M3D;

// Weighted averages: row r of the output mixes input points at[start[r]..start[r+1]] with weights w.
class Mix {
  constructor() { this.start = [0]; this.at = []; this.w = []; }
  row(list) { for (const [i, w] of list) { this.at.push(i); this.w.push(w); } this.start.push(this.at.length); }
  done() { this.start = Int32Array.from(this.start); this.at = Int32Array.from(this.at); this.w = Float32Array.from(this.w); return this; }
  apply(P) {
    const { start, at, w } = this, n = start.length - 1, R = new Float32Array(3 * n);
    for (let r = 0; r < n; r++) { let x = 0, y = 0, z = 0; for (let i = start[r]; i < start[r + 1]; i++) { const p = 3 * at[i], k = w[i]; x += k * P[p]; y += k * P[p + 1]; z += k * P[p + 2]; } R[3 * r] = x; R[3 * r + 1] = y; R[3 * r + 2] = z; }
    return R;
  }
}
// A row written in terms of a Mix's output, rewritten in terms of its input.
const through = (row, m) => { const s = new Map(); for (const [r, k] of row) for (let i = m.start[r]; i < m.start[r + 1]; i++) s.set(m.at[i], (s.get(m.at[i]) || 0) + k * m.w[i]); return [...s]; };
const run = (steps, V) => { let P = new Float32Array(3 * V.length); V.forEach((p, i) => P.set(p, 3 * i)); for (const s of steps) P = s.apply(P); return P; };
const average = l => l.map(i => [i, 1 / l.length]);

// The starting triangle mesh. from 'faces': a cell for each face of the cage. from 'points': a cell for each point.
function base(m, from) {
  const mix = new Mix(), polys = [], same = new Map(), sharp = new Map(), vs = []; let n = 0;
  if (from === 'points') {
    m.V.forEach((_, i) => { mix.row([[i, 1]]); vs.push(m.S.get(i) || 0); }); n = m.V.length;
    for (const f of m.F) polys.push({ v: f.slice(), e: f.map((v, i) => ek(v, f[(i + 1) % f.length])) });
    for (const [k, s] of m.C) sharp.set(k, s);
  } else {
    const t = topo(m), rim = new Map(); for (const f of m.F) mix.row(average(f)); n = m.F.length;
    // Beyond an open border, stand-in cells continue the pattern: the neighbour's centre reflected through the shared edge.
    // Where two cells meet at the border they share a stand-in, as a honeycomb would.
    const mate = new Map(); m.V.forEach((_, v) => { const l = t.ve[v].filter(k => t.E.get(k).f.length === 1); if (t.vf[v].length === 2 && l.length === 2 && !mate.has(l[0]) && !mate.has(l[1])) { mate.set(l[0], l[1]); mate.set(l[1], l[0]); } });
    for (const e of t.E.values()) if (e.f.length === 1 && !rim.has(e.k)) {
      const pair = [e], o = mate.get(e.k), sum = new Map(); if (o !== undefined) pair.push(t.E.get(o)); const put = (i, w) => sum.set(i, (sum.get(i) || 0) + w / pair.length);
      for (const x of pair) { put(x.a, 1); put(x.b, 1); const f = m.F[x.f[0]]; for (const v of f) put(v, -1 / f.length); rim.set(x.k, n); } mix.row([...sum]); n++;
    }
    m.V.forEach((_, v) => {
      const fn = t.vf[v].length && fan(m, v); if (!fn) return; const l = fn.list, keys = l.map(c => ek(v, c.p));
      if (fn.closed) { if (l.length === 2) same.set(keys[0], keys[1]); else if (l.length > 2) polys.push({ v: l.map(c => c.i), e: keys }); }
      else { const a = ek(v, l[0].n), b = keys.at(-1); if (!rim.has(a) || !rim.has(b)) return; const v2 = l.map(c => c.i); if (rim.get(a) === rim.get(b)) polys.push({ v: [rim.get(a), ...v2], e: [a, ...keys] }); else polys.push({ v: [rim.get(a), ...v2, rim.get(b)], e: [a, ...keys, -v - 1] }); }
    });
    for (let i = 0; i < n; i++) vs.push(0);
  }
  const real = k => { while (same.has(k)) k = same.get(k); return k; };
  for (const p of polys) p.e = p.e.map(real);
  // Five or more sides: a cell of its own in the middle. Four: a diagonal, chosen below.
  const tris = [], quads = []; let extra = -1e9;
  for (const p of polys) {
    const k = p.v.length;
    if (k === 3) tris.push([p.v, p.e]);
    else if (k === 4) quads.push(p);
    else if (k > 4) {
      const c = n++, s = p.v.map(() => extra--); vs.push(0); mix.pending = mix.pending || []; mix.pending.push([c, p.v]);
      p.v.forEach((v, i) => tris.push([[v, p.v[(i + 1) % k], c], [p.e[i], s[(i + 1) % k], s[i]]]));
    }
  }
  if (mix.pending) for (const [, l] of mix.pending) mix.row(through(average(l), mix));
  diagonals(quads, tris, n);
  for (const q of quads) { const d = extra--, { v, e } = q; if (q.d) tris.push([[v[1], v[2], v[3]], [e[1], e[2], d]], [[v[3], v[0], v[1]], [e[3], e[0], d]]); else tris.push([[v[0], v[1], v[2]], [e[0], e[1], d]], [[v[2], v[3], v[0]], [e[2], e[3], d]]); }
  // Number the edges.
  const id = new Map(), E0 = [], E1 = [], T0 = [], T1 = [], sh = [], nT = tris.length, tv = new Int32Array(3 * nT), te = new Int32Array(3 * nT);
  tris.forEach(([v, e], t) => { for (let i = 0; i < 3; i++) {
    tv[3 * t + i] = v[i]; let x = id.get(e[i]);
    if (x === undefined) { id.set(e[i], x = E0.length); E0.push(v[i]); E1.push(v[(i + 1) % 3]); T0.push(t); T1.push(-1); sh.push(sharp.get(e[i]) || 0); }
    else if (T1[x] < 0) T1[x] = t; else sh[x] = 1e6;
    te[3 * t + i] = x;
  } });
  return { mix: mix.done(), l: { nV: n, nE: E0.length, nT, tv, te, E0: Int32Array.from(E0), E1: Int32Array.from(E1), T0: Int32Array.from(T0), T1: Int32Array.from(T1), sh: Float32Array.from(sh), vs: Float32Array.from(vs) } };
}
// Pick each square's diagonal so that as many points as possible end up with six neighbours. Only connectivity is used,
// never positions, so the pattern stays put while points are dragged.
function diagonals(quads, tris, n) {
  if (!quads.length) return; const sides = new Map(), deg = new Int32Array(n), seen = new Map(), rim = new Uint8Array(n);
  const count = (v, e) => v.forEach((a, i) => { const b = v[(i + 1) % v.length], s = seen.get(e[i]); if (s) s[2]++; else { seen.set(e[i], [a, b, 1]); deg[a]++; deg[b]++; } });
  for (const [v, e] of tris) count(v, e); for (const q of quads) count(q.v, q.e);
  for (const [a, b, c] of seen.values()) if (c === 1) rim[a] = rim[b] = 1;
  quads.forEach((q, i) => q.e.forEach((e, s) => sides.has(e) ? sides.get(e).push([i, s]) : sides.set(e, [[i, s]])));
  const cost = (v, d) => rim[v] ? 0 : (d - 6) ** 2;
  const attempt = first => {
    const d = new Int8Array(quads.length).fill(-1), g = deg.slice();
    for (let s = 0; s < quads.length; s++) { // parallel diagonals across each shared side: the honeycomb arrangement on a grid
      if (d[s] >= 0) continue; d[s] = first; const todo = [s];
      for (let h = 0; h < todo.length; h++) { const i = todo[h], q = quads[i]; for (let k = 0; k < 4; k++) {
        const touch = q.v[k % 2 === d[i] ? k : (k + 1) % 4]; // the end of side k that this diagonal meets
        for (const [j, x] of sides.get(q.e[k])) if (d[j] < 0) { const r = quads[j]; d[j] = r.v[x] === touch ? (x + 1) % 2 : x % 2; todo.push(j); }
      } }
    }
    quads.forEach((q, i) => { g[q.v[d[i]]]++; g[q.v[d[i] + 2]]++; });
    for (let pass = 0, moved = true; moved && pass < 30; pass++) { moved = false; quads.forEach((q, i) => {
      const a = q.v[d[i]], b = q.v[d[i] + 2], c = q.v[1 - d[i]], e = q.v[3 - d[i]];
      const gain = cost(a, g[a]) + cost(b, g[b]) + cost(c, g[c]) + cost(e, g[e]) - cost(a, g[a] - 1) - cost(b, g[b] - 1) - cost(c, g[c] + 1) - cost(e, g[e] + 1);
      if (gain > 0) { g[a]--; g[b]--; g[c]++; g[e]++; d[i] = 1 - d[i]; moved = true; }
    }); }
    let sum = 0; for (let v = 0; v < n; v++) sum += cost(v, g[v]); return { d, sum };
  };
  const a = attempt(0), b = attempt(1), best = b.sum < a.sum ? b : a; quads.forEach((q, i) => q.d = best.d[i]);
}

// Loop's rules, with creases and open borders treated as in the Catmull-Clark code.
function rules(l) {
  const { nV, nE, E0, E1, T1, sh } = l, near = Array.from({ length: nV }, () => []), k = new Int32Array(nV), c0 = new Int32Array(nV), c1 = new Int32Array(nV), w = new Float32Array(nV);
  for (let e = 0; e < nE; e++) { const s = T1[e] < 0 ? 1e6 : sh[e]; for (const [v, o] of [[E0[e], E1[e]], [E1[e], E0[e]]]) { near[v].push(o); if (s > 0) { if (!k[v]) c0[v] = o; else if (k[v] === 1) c1[v] = o; k[v]++; w[v] += s; } } }
  l.near = near; l.point = (v, own, side, inner) => { // own: weight kept by the point when smooth; side, inner: neighbour and own weights along a crease
    const n = near[v].length, c = Math.min(1, l.vs[v]); if (!n) return [[v, 1]]; const t = k[v] > 1 ? Math.min(1, w[v] / k[v]) : 0, a = (1 - t) * (1 - c), b = t * (1 - c), r = [];
    let self = c + a * own(n); if (k[v] === 2) { self += b * inner; if (b) r.push([c0[v], b * side], [c1[v], b * side]); } else if (k[v] > 2) self += b;
    if (a) for (const o of near[v]) r.push([o, a * (1 - own(n)) / n]); r.push([v, self]); return r;
  };
  return l;
}
const beta = n => n === 3 ? 3 / 16 : 3 / (8 * n);
const step = l => { const m = new Mix(), opp = (t, e) => { for (let i = 0; i < 3; i++) if (l.te[3 * t + i] === e) return l.tv[3 * t + (i + 2) % 3]; };
  for (let v = 0; v < l.nV; v++) m.row(l.point(v, n => 1 - n * beta(n), 1 / 8, 3 / 4));
  for (let e = 0; e < l.nE; e++) { const s = l.T1[e] < 0 ? 1 : Math.min(1, l.sh[e]), r = [[l.E0[e], s / 2 + (1 - s) * 3 / 8], [l.E1[e], s / 2 + (1 - s) * 3 / 8]]; if (s < 1) r.push([opp(l.T0[e], e), (1 - s) / 8], [opp(l.T1[e], e), (1 - s) / 8]); m.row(r); }
  return m.done();
};
// Where each point ends up after endless refinement, so the shape keeps its size at every smoothness.
const limit = l => { const m = new Mix(); for (let v = 0; v < l.nV; v++) m.row(l.point(v, n => 1 - n / (3 / (8 * beta(n)) + n), 1 / 6, 2 / 3)); return m.done(); };
function refine(l) {
  const { nV, nE, nT, tv, te, E0, E1, sh } = l, r = { nV: nV + nE, nE: 2 * nE + 3 * nT, nT: 4 * nT };
  for (const k of ['E0', 'E1']) r[k] = new Int32Array(r.nE); for (const k of ['T0', 'T1']) r[k] = new Int32Array(r.nE).fill(-1);
  r.tv = new Int32Array(12 * nT); r.te = new Int32Array(12 * nT); r.sh = new Float32Array(r.nE); r.vs = new Float32Array(r.nV);
  for (let v = 0; v < nV; v++) r.vs[v] = Math.max(0, l.vs[v] - 1);
  for (let e = 0; e < nE; e++) { r.E0[2 * e] = E0[e]; r.E1[2 * e] = r.E0[2 * e + 1] = nV + e; r.E1[2 * e + 1] = E1[e]; r.sh[2 * e] = r.sh[2 * e + 1] = Math.max(0, sh[e] - 1); }
  const half = (e, v) => 2 * e + (E0[e] === v ? 0 : 1);
  for (let t = 0; t < nT; t++) {
    const q = 3 * t, v = [tv[q], tv[q + 1], tv[q + 2]], e = [te[q], te[q + 1], te[q + 2]], mid = e.map(x => nV + x), cut = 2 * nE + q; // cut + i trims corner i
    for (let i = 0; i < 3; i++) {
      const p = (i + 2) % 3; r.E0[cut + i] = mid[i]; r.E1[cut + i] = mid[p];
      r.tv.set([v[i], mid[i], mid[p]], 12 * t + 3 * i); r.te.set([half(e[i], v[i]), cut + i, half(e[p], v[i])], 12 * t + 3 * i);
    }
    r.tv.set(mid, 12 * t + 9); r.te.set([cut + 1, cut + 2, cut], 12 * t + 9);
  }
  for (let i = 0; i < 12 * nT; i++) { const e = r.te[i], t = Math.floor(i / 3); if (r.T0[e] < 0) r.T0[e] = t; else if (r.T1[e] < 0) r.T1[e] = t; }
  return r;
}
// Cells: the ring of triangles around each point. Points on an open border have no full ring and give no cell, which
// leaves a natural honeycomb edge.
function cells(l) {
  const { nV, nT, tv, te, T0, T1 } = l, at = new Int32Array(nV).fill(-1), open = new Uint8Array(nV), out = [], deg = new Int32Array(nV);
  for (let i = 0; i < 3 * nT; i++) { at[tv[i]] = i; deg[tv[i]]++; }
  for (let e = 0; e < l.nE; e++) if (T1[e] < 0) open[l.E0[e]] = open[l.E1[e]] = 1;
  for (let v = 0; v < nV; v++) {
    if (at[v] < 0 || open[v]) continue; const ring = []; let c = at[v];
    do { const t = Math.floor(c / 3); ring.push(t); const e = te[3 * t + (c % 3 + 2) % 3], o = T0[e] === t ? T1[e] : T0[e]; c = -1; for (let i = 0; i < 3; i++) if (te[3 * o + i] === e && tv[3 * o + i] === v) c = 3 * o + i; } while (c >= 0 && c !== at[v] && ring.length <= deg[v]);
    if (c === at[v] && ring.length === deg[v] && ring.length > 2) out.push(ring);
  }
  return out;
}

// The pattern before points and triangles are swapped: averages that place it, and its connections at each refinement.
function pattern(m, times, from) {
  const b = base(m, from), steps = [b.mix]; let l = rules(b.l);
  // Cells from faces should sit where the faces are, so push the points out until the smooth surface comes back near them.
  if (from === 'faces') { const lim = limit(l), out = new Mix(); for (let v = 0; v < l.nV; v++) { const once = through([[v, 1]], lim), twice = through(once, lim); out.row([[v, 3], ...once.map(([i, w]) => [i, -3 * w]), ...twice.map(([i, w]) => [i, w])]); } steps.push(out.done()); }
  const at = [l]; for (let i = 0; i < times; i++) { steps.push(step(l)); at.push(l = rules(refine(l))); }
  return { steps, l, at };
}
function build(m, times, from) {
  const { steps, l } = pattern(m, times, from);
  const lim = limit(l), fine = times < 2 && l.nT ? { s: step(l), l: limit(rules(refine(l))) } : (steps.push(lim), null), rings = cells(l), to = new Int32Array(l.nT).fill(-1), corner = new Mix(); let n = 0;
  for (const r of rings) for (let i = 0; i < r.length; i++) { const t = r[i]; if (to[t] < 0) { to[t] = n++; const tri = [0, 1, 2].map(j => l.tv[3 * t + j]), flat = average(tri);
    // A triangle's middle lies under a curved surface. With big cells that shows, so estimate the surface itself from two step sizes.
    if (fine) corner.row([...through(through([0, 1, 2].map(j => [l.nV + l.te[3 * t + j], 4 / 9]), fine.l), fine.s), ...through(flat.map(([i, w]) => [i, -w / 3]), lim)]); else corner.row(flat); } r[i] = to[t]; }
  steps.push(corner.done());
  return { rings, n, run: V => run(steps, V) };
}
// Sides of the pattern where the surface folds by more than about 45 degrees, leaving out short scraps.
function ridges(l, P) {
  const N = new Float64Array(3 * l.nT), up = Int32Array.from({ length: l.nV }, (_, i) => i), root = v => { while (up[v] !== v) v = up[v] = up[up[v]]; return v; }, size = new Map(), found = [];
  for (let t = 0; t < l.nT; t++) { const [a, b, c] = [0, 1, 2].map(i => [0, 1, 2].map(j => P[3 * l.tv[3 * t + i] + j])); N.set(M3D.unit(M3D.cross(M3D.sub(b, a), M3D.sub(c, a))), 3 * t); }
  for (let e = 0; e < l.nE; e++) if (l.T1[e] >= 0) { const s = 3 * l.T0[e], t = 3 * l.T1[e]; if (N[s] * N[t] + N[s + 1] * N[t + 1] + N[s + 2] * N[t + 2] < .7) { found.push(e); up[root(l.E0[e])] = root(l.E1[e]); } }
  for (const e of found) { const k = root(l.E0[e]); size.set(k, (size.get(k) || 0) + 1); }
  return new Set(found.filter(e => size.get(root(l.E0[e])) >= 6));
}
// The evened-out version of build(): a generator that yields while it works (see even.js).
// Corners end up as fixed weights on the smooth surface, so they still follow a drag directly.
// Tries the gentlest change first: sliding alone adds no odd cells, and each later try allows more points to come and go.
const TRIES = [{ long: 9, short: 0, rounds: 0, spring: .5 }, { long: 1.5, short: .62, spring: .5 }, { long: 1.34, short: .75, spring: .5, slack: .05 }];
M3D.evenBuild = function* (m, times, from, only) {
  let deep = Math.max(2, times + 1); const F = topo(m).E.size; while (deep > times && F * 4 ** deep > 90000) deep--;
  const p = pattern(m, deep, from), fine = p.l, l = p.at[times]; if (!l.nT) return build(m, times, from); p.steps.push(limit(fine)); yield;
  const goal = cells(l).length; if (goal < 4) return build(m, times, from);
  const line = l => e => l.T1[e] < 0 || l.sh[e] > 0, hard = times - deep; // a crease counts while it is still sharp on the finest surface
  // Thin edges such as a cup's rim turn a corner within one cell. Points are held to that line, or the rim would come out jagged.
  const Q = run(p.steps, m.V), rims = ridges(l, Q), kids = new Uint8Array(fine.nE); for (const e of rims) for (let i = 0, k = 2 ** (deep - times); i < k; i++) kids[e * k + i] = 1;
  const surface = { P: Q, nV0: l.nV, tv: fine.tv, te: fine.te, E0: fine.E0, E1: fine.E1, T0: fine.T0, T1: fine.T1, line: e => line(fine)(e) || kids[e] > 0 };
  const start = { nV: l.nV, nE: l.nE, nT: l.nT, tv: l.tv, te: l.te, E0: l.E0, E1: l.E1, line: e => l.T1[e] < 0 || l.sh[e] + hard > 0 || rims.has(e), pin: v => l.vs[v] + hard > 0 };
  const attempt = function* (o) {
    const r = yield* EVEN.remesh(surface, start, goal, o); if (!r || !r.rings.length) return null;
    const corner = new Mix(); for (const [t, a, b, c] of r.corners) corner.row([[fine.tv[3 * t], a], [fine.tv[3 * t + 1], b], [fine.tv[3 * t + 2], c]]); corner.done();
    const q = EVEN.measure(corner.apply(surface.P), r.rings); return { score: q.skinny + Math.max(0, q.ratio - 2) * .15 + 100 * q.folded, folded: q.folded, good: q.worst >= .57 && q.ratio <= 2.2, rings: r.rings, n: r.corners.length, corner };
  };
  let best = null; for (const o of only ? [only] : TRIES) { const a = yield* attempt(o); if (a && (a.good || !best || a.score < best.score)) best = a; if (a && a.good) break; yield; } // keep the best one if none is good enough
  if (!only && best && best.folded > .001) for (const tight of [.8, .6, .4]) { const a = yield* attempt({ ...TRIES[2], tight }); if (a && a.score < best.score) best = a; if (best.folded <= .001) break; } // cells wrapped around a thin part: use smaller ones there
  if (!only && (!best || best.folded > .01)) return { ...build(m, times, from), thin: true }; // still wrapped: even cells this big would spoil the shape
  if (!best) return build(m, times, from); const steps = [...p.steps, best.corner];
  return { rings: best.rings, n: best.n, even: true, run: V => run(steps, V) };
};
M3D.hexBuild = build;
const tally = rings => { let less = 0, more = 0; for (const r of rings) if (r.length < 6) less++; else if (r.length > 6) more++; return { cells: rings.length, less, more, odd: less + more }; };

// Same shape of answer as surface() in mesh.js, plus: tally, and triangles of the cells with too few and too many sides.
const drain = g => { let r; do r = g.next(); while (!r.done); return r.value; };
M3D.hexSurface = (m, level, from, b = build(m, level - 1, from)) => {
  const { rings, n } = b, tri = [], less = [], more = [], iso = [], drawn = new Set();
  rings.forEach((r, c) => { r.forEach((a, i) => {
    const z = r[(i + 1) % r.length], t = [n + c, a, z], k = ek(a, z); tri.push(...t); if (r.length < 6) less.push(...t); else if (r.length > 6) more.push(...t);
    if (!drawn.has(k)) { drawn.add(k); iso.push(a, z); }
  }); });
  const T = Uint32Array.from(tri), count = n + rings.length;
  return { engine: 'js', build: b, nF: rings.length, tri: T, iso: Uint32Array.from(iso), odd: Uint32Array.from(less.concat(more)), nLess: less.length, tally: tally(rings), update(V) {
    const P = b.run(V), Q = new Float32Array(3 * count), N = new Float32Array(3 * count), data = new Float32Array(6 * count); let low = count ? Infinity : 0; Q.set(P);
    rings.forEach((r, c) => { let x = 0, y = 0, z = 0; for (const i of r) { x += P[3 * i]; y += P[3 * i + 1]; z += P[3 * i + 2]; } const o = 3 * (n + c), k = r.length; Q[o] = x / k; Q[o + 1] = y / k; Q[o + 2] = z / k; });
    for (let i = 0; i < T.length; i += 3) {
      const a = 3 * T[i], p = 3 * T[i + 1], q = 3 * T[i + 2], ax = Q[p] - Q[a], ay = Q[p + 1] - Q[a + 1], az = Q[p + 2] - Q[a + 2], bx = Q[q] - Q[a], by = Q[q + 1] - Q[a + 1], bz = Q[q + 2] - Q[a + 2], x = ay * bz - az * by, y = az * bx - ax * bz, z = ax * by - ay * bx;
      N[a] += x; N[a + 1] += y; N[a + 2] += z; N[p] += x; N[p + 1] += y; N[p + 2] += z; N[q] += x; N[q + 1] += y; N[q + 2] += z;
    }
    for (let i = 0; i < count; i++) { const q = 3 * i, o = 6 * i, d = Math.hypot(N[q], N[q + 1], N[q + 2]) || 1; for (let j = 0; j < 3; j++) { data[o + j] = Q[q + j]; data[o + 3 + j] = N[q + j] / d; } if (Q[q + 1] < low) low = Q[q + 1]; }
    return { data, low };
  } };
};
// The result as an ordinary mesh whose faces are the cells.
M3D.hexMesh = (m, level, from, even, b = even ? drain(M3D.evenBuild(m, level - 1, from)) : build(m, level - 1, from)) => { const P = b.run(m.V), V = []; for (let i = 0; i < b.n; i++) V.push([P[3 * i], P[3 * i + 1], P[3 * i + 2]]); return mesh(V, b.rings.map(r => r.slice())); };
M3D.hexTally = (m, from) => tally(build(m, 0, from).rings);
// How far each source is from all hexagons, counted in missing or extra sides. Ties go to faces, unless there are creases, which only points can keep.
M3D.hexBest = m => {
  const off = f => { const { rings } = build(m, 0, f); return rings.length ? rings.reduce((s, r) => s + Math.abs(r.length - 6), 0) : Infinity; }, a = off('faces'), b = off('points');
  return a < b || a === b && !m.C.size ? 'faces' : 'points';
};

// ---------- starting shapes made of hexagons ----------
function weld(polys) { const V = [], F = [], at = new Map(); for (const p of polys) F.push(p.map(q => { const k = q.map(x => Math.round(x * 1e4)).join(); if (!at.has(k)) { at.set(k, V.length); V.push(q); } return at.get(k); })); return mesh(V, F); }
M3D.shapes.soccer = () => {
  const g = (1 + Math.sqrt(5)) / 2, P = []; for (const a of [-1, 1]) for (const b of [-g, g]) P.push([0, a, b], [a, b, 0], [b, 0, a]);
  const { sub, dot, cross, len, mix, unit, mul } = M3D, near = P.map(p => P.map((q, i) => i).filter(i => Math.abs(len(sub(P[i], p)) - 2) < .01)), out = [], cut = (i, j) => mul(unit(mix(P[i], P[j], 1 / 3)), 1.15), polys = [];
  P.forEach((p, i) => { const x = unit(sub(P[near[i][0]], p)), n = unit(p), y = cross(n, x), a = j => { const d = sub(P[j], p); return Math.atan2(dot(d, y), dot(d, x)); }, l = near[i].slice().sort((s, t) => a(s) - a(t)); polys.push(l.map(j => cut(i, j)));
    l.forEach((j, q) => { const k = l[(q + 1) % 5]; if (i < j && i < k) polys.push([cut(i, j), cut(j, i), cut(j, k), cut(k, j), cut(k, i), cut(i, k)]); }); });
  return weld(polys);
};
M3D.shapes.hexring = (n = 12, k = 6) => {
  const at = (x, y) => { const a = x / n * 2 * Math.PI, b = y / k * 2 * Math.PI, r = 1 + .45 * Math.cos(b); return [r * Math.sin(a), .45 * Math.sin(b), r * Math.cos(a)]; }, polys = [];
  for (let j = 0; j < k; j++) for (let i = 0; i < n; i++) { const x = i + (j % 2) / 2; polys.push([[0, -2 / 3], [.5, -1 / 3], [.5, 1 / 3], [0, 2 / 3], [-.5, 1 / 3], [-.5, -1 / 3]].map(([a, b]) => at(x + a, j + b))); }
  return weld(polys);
};
M3D.shapes.honeycomb = (r = 2) => {
  const s = .32, polys = []; for (let q = -r; q <= r; q++) for (let p = -r; p <= r; p++) { if (Math.abs(p + q) > r) continue; const x = s * Math.sqrt(3) * (q + p / 2), z = s * 1.5 * p; polys.push([0, 1, 2, 3, 4, 5].map(i => { const a = i * Math.PI / 3; return [x + s * Math.sin(a), 0, z + s * Math.cos(a)]; })); }
  return weld(polys);
};
})();
