// Touch interface, WebGL drawing, selection, handles, history and saved models. Geometry lives in mesh.js.
{
const M = M3D, { ek, ends, add, sub, mul, dot, cross, len, unit, mix, mean } = M;
const $ = id => document.getElementById(id), stage = $('stage'), glc = $('gl'), over = $('over'), g2 = over.getContext('2d');
const TAU = 2 * Math.PI, SEL = [1, .36, .16], CREASE = [.72, .05, .42];

// ---------- state ----------
// A scene is a list of objects. Each has its own mesh in local space, placed by pos and rot (a 3x3 matrix, row by row).
// Scaling is written into the mesh, so placement is always rigid and edit mode can simply look from the object's own space.
let objs = [], picks = [], editing = false; // picks: selected object ids in object mode, the active one last
let cur = null; // the active object; the one being edited in edit mode
let mode = 'face', sel = new Set(), gizmo = 'move', parked = null;
let docId = null, docName = 'Mug', saved = false;
const opt = { finish: 0, cage: true, iso: true, xray: false, snap: false, grid: true, odd: true, wasm: true, sym: false, multi: false, box: false };
const cam = { yaw: .62, pitch: .42, dist: 6.6, target: [.3, .95, 0] };
let hist = [], hi = -1, op = null, side = 1;

const I3 = [1, 0, 0, 0, 1, 0, 0, 0, 1];
const mv = (m, v) => [m[0] * v[0] + m[1] * v[1] + m[2] * v[2], m[3] * v[0] + m[4] * v[1] + m[5] * v[2], m[6] * v[0] + m[7] * v[1] + m[8] * v[2]];
const flipM = m => [m[0], m[3], m[6], m[1], m[4], m[7], m[2], m[5], m[8]], tmv = (m, v) => mv(flipM(m), v);
const mm = (a, b) => { const o = []; for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) o.push(a[3 * i] * b[j] + a[3 * i + 1] * b[3 + j] + a[3 * i + 2] * b[6 + j]); return o; };
const tidy = m => { const x = unit([m[0], m[1], m[2]]), z = unit(cross(x, [m[3], m[4], m[5]])); return [...x, ...cross(z, x), ...z]; }; // remove rounding drift
const toWorld = (o, p) => add(o.pos, mv(o.rot, p)), toLocal = (o, p) => tmv(o.rot, sub(p, o.pos));
const newId = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
const byId = id => objs.find(o => o.id === id), chosen = () => picks.map(byId).filter(Boolean);
const uniq = n => { const base = n.replace(/ \d+$/, ''), has = new Set(objs.map(o => o.name)); if (!has.has(n)) return n; let i = 2; while (has.has(base + ' ' + i)) i++; return base + ' ' + i; };
const make = (mesh, name, pos = [0, 0, 0], rot = I3, level = 3) => ({ id: newId(), name, mesh, pos, rot, level, hidden: false, kind: 'quad', from: 'faces', even: true }); // kind: 'quad' or 'hex' smoothing; from: what each hexagon grows from; even: adjust hexagons to similar size and shape
const like = (o, x) => Object.assign(x, { kind: o.kind, from: o.from, even: o.even });
const surfaceOf = o => o.kind === 'hex' && o.shown ? M.hexSurface(o.mesh, o.shown, o.from, evened(o) || undefined) : M.surface(o.mesh, o.shown, opt.wasm);
const bounds = ps => { const lo = [Infinity, Infinity, Infinity], up = [-Infinity, -Infinity, -Infinity]; for (const p of ps) for (let i = 0; i < 3; i++) { lo[i] = Math.min(lo[i], p[i]); up[i] = Math.max(up[i], p[i]); } return { lo, up, mid: mix(lo, up, .5), size: len(sub(up, lo)) }; };
function recentre(o) { if (!o.mesh.V.length) return o; const c = bounds(o.mesh.V).mid; o.pos = toWorld(o, c); o.mesh = { ...o.mesh, V: o.mesh.V.map(p => sub(p, c)) }; return o; }

// Meshes, positions and rotations are replaced, never changed in place, so history can share them.
const state = () => ({ objs: objs.map(o => ({ ...o })), picks: [...picks], in: editing ? cur.id : null, mode, sel: [...sel] });
function commit() { hist.length = hi + 1; hist.push(state()); if (hist.length > 100) hist.shift(); hi = hist.length - 1; saved = false; draft(); bar(); }
const markSel = () => { if (hist[hi]) Object.assign(hist[hi], { picks: [...picks], in: editing ? cur.id : null, mode, sel: [...sel] }); }; // undo returns to what was selected just before the change
// Undo keeps you in the mode you are in. Smoothness and visibility are view settings, so they are left alone.
function restore(s) {
  const now = new Map(objs.map(o => [o.id, o])), was = editing ? cur.id : null;
  objs = s.objs.map(o => ({ ...o, level: now.get(o.id)?.level ?? o.level, hidden: now.get(o.id)?.hidden ?? o.hidden })); parked = null;
  editing = !!was && !!byId(was); picks = editing ? [was] : s.picks.length ? s.picks.filter(byId) : picks.filter(byId); cur = byId(picks.at(-1)) || null;
  if (editing && s.in === was) { mode = s.mode; sel = new Set(s.sel); } else sel = new Set();
  rebuild(); ui();
}
function travel(d) { if (op) { const c = op.pre; endOp(); if (d < 0) { hi = c; restore(hist[hi]); bar(); draft(); return; } } if (!hist[hi + d]) return; hi += d; saved = false; restore(hist[hi]); bar(); draft(); }

// ---------- object and edit mode ----------
function enter(o = cur || (objs.length === 1 ? objs[0] : null)) {
  if (!o) { toast(objs.length ? 'Tap an object first, then Edit.' : 'Add a shape first.'); return false; }
  if (editing && o === cur) return true; if (editing) leave(); endOp();
  if (o.hidden) o.hidden = false; editing = true; cur = o; picks = [o.id]; mir = null;
  if (parked?.id === o.id && parked.F === o.mesh.F) { mode = parked.mode; sel = new Set(parked.sel); } else sel = new Set();
  rebuild(); ui(); view(); return true;
}
function leave() { if (!editing) return; endOp(); parked = { id: cur.id, F: cur.mesh.F, mode, sel: [...sel] }; editing = false; surf = null; sel = new Set(); picks = [cur.id]; rebuild(); ui(); view(); }
function choose(ids) { endOp(); picks = ids; cur = byId(picks.at(-1)) || null; ui(); stats(); paint(); }
// Run a change to the scene as one undo step.
function act(fn) { endOp(); markSel(); if (attempt(fn) === null) return; cur = byId(picks.at(-1)) || null; rebuild(); commit(); ui(); }

// ---------- messages ----------
let tt; const toast = (s, ms = 2600) => { $('toast').textContent = s; $('toast').hidden = false; clearTimeout(tt); tt = setTimeout(() => $('toast').hidden = true, ms); };
const attempt = f => { try { return f(); } catch (e) { if (!e.user) console.error(e); toast(e.user ? e.message : 'That did not work on this shape. Nothing was changed.'); return null; } };

// ---------- mirror ----------
let mir = null, mirF = null;
function mirrors() {
  if (!mir) { mir = M.mirrorMap(cur.mesh); mirF = new Map(cur.mesh.F.map((f, i) => [f.slice().sort((a, b) => a - b).join(), i])); }
  return mir;
}
function twin(id, md = mode) {
  const r = mirrors();
  if (md === 'vertex') return r[id];
  if (md === 'edge') { const [a, b] = ends(id); if (r[a] < 0 || r[b] < 0) return -1; const k = ek(r[a], r[b]); return M.topo(cur.mesh).E.has(k) ? k : -1; }
  const t = cur.mesh.F[id].map(v => r[v]); return t.includes(-1) ? -1 : mirF.get(t.sort((a, b) => a - b).join()) ?? -1;
}
const withTwins = ids => { if (!opt.sym) return ids; const s = new Set(ids); for (const i of ids) { const t = twin(i); if (t >= 0) s.add(t); } return [...s]; };
// Points split into the half being edited and the half that follows.
function halves() {
  const vs = M.vertsOf(cur.mesh, mode, sel);
  if (!opt.sym) return { lead: vs, follow: [], mid: new Set() };
  const r = mirrors(), s = new Set(vs), lead = [], follow = [], mid = new Set();
  for (const v of vs) { if (r[v] === v) { lead.push(v); mid.add(v); } else if (r[v] >= 0 && s.has(r[v])) { if (cur.mesh.V[v][0] * side > 0) { lead.push(v); follow.push([v, r[v]]); } } else lead.push(v); }
  return { lead, follow, mid };
}
const spansMid = () => editing && opt.sym && [...sel].some(i => twin(i) === i);
function pivot() {
  if (!editing) { const l = chosen().filter(o => !o.hidden && o.mesh.V.length); return l.length ? mean(l.map(o => toWorld(o, bounds(o.mesh.V).mid))) : null; }
  const h = halves(); if (!h.lead.length) return null; const c = mean(h.lead.map(v => cur.mesh.V[v])); if (h.mid.size || spansMid()) c[0] = 0; return c; }
function bySide(vs) { // groups for merge, fill and flatten when mirroring
  if (!opt.sym) return [vs]; const p = vs.filter(v => cur.mesh.V[v][0] > 2e-4), n = vs.filter(v => cur.mesh.V[v][0] < -2e-4);
  return p.length + n.length < vs.length || !p.length || !n.length ? [vs] : [p, n];
}

// ---------- drawing ----------
const gl = glc.getContext('webgl2', { antialias: true, stencil: true, alpha: true, premultipliedAlpha: true });
if (!gl) toast('This device cannot show 3D graphics (WebGL 2 is missing).', 1e9);
const prog = (vs, fs) => { const p = gl.createProgram(); for (const [t, s] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) { const h = gl.createShader(t); gl.shaderSource(h, '#version 300 es\nprecision highp float;\n' + s); gl.compileShader(h); if (!gl.getShaderParameter(h, gl.COMPILE_STATUS)) console.error(gl.getShaderInfoLog(h)); gl.attachShader(p, h); } gl.linkProgram(p); const u = {}; for (let i = 0; i < gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS); i++) { const n = gl.getActiveUniform(p, i).name; u[n] = gl.getUniformLocation(p, n); } return { p, u }; };
const views = new Map(); let newView = () => ({ key: [] }); // what is on the graphics chip for each object
let P = {}, B = {}, A = {}, count = { cage: 0, sel: 0, line: 0, pt: 0, grid: 0 };
function setup() {
  P.surf = prog(`layout(location=0) in vec3 p; layout(location=1) in vec3 n; uniform mat4 m,mv; uniform mat3 nm; out vec3 N,D; void main(){ gl_Position=m*vec4(p,1.); N=nm*n; D=-(mv*vec4(p,1.)).xyz; }`,
  `in vec3 N,D; uniform int finish; uniform vec4 fade; out vec4 o;
   void main(){ vec3 n=normalize(N), d=normalize(D); bool back=!gl_FrontFacing; if(back) n=-n;
     vec3 L=normalize(vec3(-.45,.75,.6)); float k=max(dot(n,L),0.), sky=.5+.5*n.y, rim=pow(1.-max(dot(n,d),0.),3.);
     vec3 base=back?vec3(.86,.43,.33):vec3(.95,.925,.88);
     vec3 c=base*(mix(vec3(.34,.43,.45),vec3(.52,.57,.58),sky)+vec3(.50,.45,.38)*k)+rim*vec3(.10,.16,.16);
     vec3 h=normalize(L+d); float s=pow(max(dot(n,h),0.),finish==1?90.:14.); c+=s*(finish==1?.6:.05);
     if(finish==1){ vec3 r=reflect(-d,n); c=mix(c,vec3(.80,.90,.90),.35*smoothstep(.15,.45,r.y)); }
     if(finish==2&&!back){ vec3 r=reflect(-d,n); float a=r.y*9.+r.x*2., w=fwidth(a)+.001, z=smoothstep(-w,w,abs(fract(a)-.5)-.25); c=mix(vec3(.05,.13,.14),vec3(.97),z)*(.72+.28*k); }
     o=vec4(mix(c,fade.rgb,fade.a),1.); }`);
  P.flat = prog(`layout(location=0) in vec3 p; uniform mat4 m; uniform float bias; void main(){ gl_Position=m*vec4(p,1.); gl_Position.z-=bias*gl_Position.w; }`, `uniform vec4 c; out vec4 o; void main(){ o=vec4(c.rgb*c.a,c.a); }`);
  P.line = prog(`layout(location=0) in vec2 q; layout(location=1) in vec3 a; layout(location=2) in vec3 b; layout(location=3) in vec3 c; layout(location=4) in float w;
   uniform mat4 m; uniform vec2 view; uniform float px,bias; out vec3 C;
   void main(){ vec4 s=m*vec4(a,1.), e=m*vec4(b,1.); float n=.01; if(s.w<n) s=mix(s,e,(n-s.w)/(e.w-s.w)); if(e.w<n) e=mix(e,s,(n-e.w)/(s.w-e.w));
     vec2 d=(e.xy/e.w-s.xy/s.w)*view; d=length(d)>1e-4?normalize(d):vec2(1,0); vec4 r=q.x<.5?s:e; r.xy+=vec2(-d.y,d.x)*q.y*w*px/view*r.w; r.z-=bias*r.w; gl_Position=r; C=c; }`,
   `in vec3 C; uniform float alpha; out vec4 o; void main(){ o=vec4(C*alpha,alpha); }`);
  P.pt = prog(`layout(location=0) in vec3 p; layout(location=1) in vec3 c; layout(location=2) in float s; uniform mat4 m; uniform float px,bias; out vec3 C; void main(){ gl_Position=m*vec4(p,1.); gl_Position.z-=bias*gl_Position.w; gl_PointSize=s*px; C=c; }`,
   `in vec3 C; uniform float alpha; out vec4 o; void main(){ float d=length(gl_PointCoord-.5)*2., w=fwidth(d); float a=1.-smoothstep(1.-w,1.,d); if(a<=0.) discard; vec3 k=mix(C,vec3(1.),1.-smoothstep(.55-w,.55+w,d)); a*=alpha; o=vec4(k*a,a); }`);
  B = {}; for (const k of ['cage', 'sel', 'line', 'pt', 'grid', 'quad']) B[k] = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER, B.quad); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([0, -1, 1, -1, 0, 1, 1, 1]), gl.STATIC_DRAW);
  const vao = (f) => { const a = gl.createVertexArray(); gl.bindVertexArray(a); f(); gl.bindVertexArray(null); return a; };
  const at = (b, l, n, stride, off, div) => { gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.enableVertexAttribArray(l); gl.vertexAttribPointer(l, n, gl.FLOAT, false, stride, off); if (div) gl.vertexAttribDivisor(l, 1); };
  views.clear(); newView = () => {
    const v = { surf: gl.createBuffer(), tri: gl.createBuffer(), iso: gl.createBuffer(), odd: gl.createBuffer(), nTri: 0, nIso: 0, key: [] };
    v.A = vao(() => { at(v.surf, 0, 3, 24, 0); at(v.surf, 1, 3, 24, 12); gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, v.tri); });
    v.I = vao(() => { at(v.surf, 0, 3, 24, 0); gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, v.iso); }); v.O = vao(() => { at(v.surf, 0, 3, 24, 0); gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, v.odd); }); return v;
  };
  A.cage = vao(() => at(B.cage, 0, 3, 0, 0)); A.sel = vao(() => at(B.sel, 0, 3, 0, 0));
  for (const k of ['line', 'grid']) A[k] = vao(() => { at(B.quad, 0, 2, 0, 0); at(B[k], 1, 3, 40, 0, 1); at(B[k], 2, 3, 40, 12, 1); at(B[k], 3, 3, 40, 24, 1); at(B[k], 4, 1, 40, 36, 1); });
  A.pt = vao(() => { at(B.pt, 0, 3, 28, 0); at(B.pt, 1, 3, 28, 12); at(B.pt, 2, 1, 28, 24); });
  gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
}
const up = (b, d, t = gl.ARRAY_BUFFER) => { gl.bindVertexArray(null); gl.bindBuffer(t, b); gl.bufferData(t, d, gl.DYNAMIC_DRAW); };

let surf = null, live = null, ready = false, cageTri = [], floorY = 0, dark = false, INK = [.03, .13, .14];
function theme() { dark = getComputedStyle(document.body).color.match(/[\d.]+/)[0] > 128; INK = dark ? [.01, .07, .08] : [.03, .15, .17]; if (gl && ready) { grid(); overlay(); } }
const fast = () => opt.wasm && M.hasWasm();
// Work and triangles, counted in squares. A hexagon costs several times as much, as that smoothing runs in JavaScript.
const facesAt = (o, l) => o.kind === 'hex' && l ? (o.from === 'faces' ? o.mesh.F.length : o.mesh.V.length) * (fast() ? 10 : 5) * 4 ** (l - 1) : l ? M.topo(o.mesh).E.size * 2 * 4 ** (l - 1) : o.mesh.F.length;
function setLevels() { // too much for one screen: hold back the heaviest object first
  const l = objs.filter(o => !o.hidden); for (const o of objs) o.shown = o.level;
  for (;;) { let sum = 0, big = null; for (const o of l) { const n = facesAt(o, o.shown); sum += n; if (o.shown && (!big || n > facesAt(big, big.shown))) big = o; } if (sum <= (fast() ? 320000 : 160000) || !big) return; big.shown--; }
}
const keyOf = o => [o.mesh.V, o.mesh.F, o.mesh.C, o.mesh.S, o.shown, o.kind, o.from, o.even, fast()];
// ---- evening out hexagons
// The work takes a moment, so it runs in short slices once things are still, and the finished cells then follow every drag.
// Results are remembered per shape, so undo brings them straight back. Until a changed shape is evened again it keeps the last
// cells if its connections are the same, and otherwise shows the plain pattern.
const wantsEven = o => o.kind === 'hex' && o.even && o.shown > 0, evenKey = o => [o.mesh.F, o.mesh.C, o.mesh.S, o.shown, o.from], eq = (a, b) => a.every((x, i) => x === b[i]);
const evenDone = new WeakMap(); // point list -> [{ key, build }]
const evenHit = o => evenDone.get(o.mesh.V)?.find(x => eq(x.key, evenKey(o)))?.build;
const alike = (a, b) => a === b || a.length === b.length && a.every((f, i) => f.length === b[i].length && f.every((v, j) => v === b[i][j]));
const alikeMap = (a, b) => a === b || a.size === b.size && [...a].every(([k, s]) => b.get(k) === s);
function evened(o) {
  if (!wantsEven(o)) return null; const hit = evenHit(o); if (hit) return hit; const l = views.get(o.id)?.last; polish();
  return l && l.n === o.mesh.V.length && l.key[3] === o.shown && l.key[4] === o.from && alike(l.key[0], o.mesh.F) && alikeMap(l.key[1], o.mesh.C) && alikeMap(l.key[2], o.mesh.S) ? l.build : null;
}
let polishT, job = null;
function polish(wait = 140) { clearTimeout(polishT); polishT = setTimeout(evenSome, wait); }
function evenSome() {
  if (drag || rect) return polish();
  if (!job || !byId(job.o.id) || byId(job.o.id) !== job.o || job.V !== job.o.mesh.V || !eq(job.key, evenKey(job.o)) || !wantsEven(job.o)) {
    const o = [cur, ...objs].find(o => o && byId(o.id) === o && !o.hidden && wantsEven(o) && !evenHit(o)); job = null; if (!o) return stats();
    job = { o, V: o.mesh.V, key: evenKey(o), go: M.evenBuild(o.mesh, o.shown - 1, o.from) }; stats();
  }
  const t = performance.now(); let r; try { do r = job.go.next(); while (!r.done && performance.now() - t < 9); } catch (e) { console.error(e); r = { done: true, value: M.hexBuild(job.o.mesh, job.o.shown - 1, job.o.from) }; }
  if (r.done) {
    const { o, V, key } = job; job = null; const l = evenDone.get(V) || []; l.push({ key, build: r.value }); if (l.length > 6) l.shift(); evenDone.set(V, l);
    const v = views.get(o.id); if (v) v.last = { key, n: V.length, build: r.value };
    const s = upload(o, true); if (editing && o === cur) surf = s; else if (editing && !surf.build && opt.wasm) surf = upload(cur, true); // an object done by WebAssembly must be the last one it worked on
    settle(); if ($('dkind').open) kindSheet();
  }
  polish(0);
}
const evening = l => l.some(o => !o.hidden && wantsEven(o) && !evenHit(o));
function upload(o, force) {
  let v = views.get(o.id); if (!v) views.set(o.id, v = newView()); const k = keyOf(o); if (!force && k.every((x, i) => x === v.key[i])) return null;
  const s = surfaceOf(o), r = s.update(o.mesh.V); v.key = k; v.build = s.build; v.tally = s.tally; v.nOdd = s.odd?.length || 0; v.nLess = s.nLess || 0; v.nF = s.nF; v.nTri = s.tri.length; v.nIso = s.iso.length;
  v.data = r.data.slice(); v.idx = s.tri.slice(); // WebAssembly reuses its memory for the next object, so keep copies for picking
  if (gl) { up(v.surf, r.data); up(v.tri, s.tri, gl.ELEMENT_ARRAY_BUFFER); up(v.iso, s.iso, gl.ELEMENT_ARRAY_BUFFER); if (s.odd) up(v.odd, s.odd, gl.ELEMENT_ARRAY_BUFFER); }
  return s;
}
// rebuild: something other than point positions changed. moved: only positions changed, in the object being edited.
function rebuild() {
  mir = null; setLevels();
  for (const [id, v] of views) if (!byId(id)) { if (gl) { [v.surf, v.tri, v.iso, v.odd].forEach(b => gl.deleteBuffer(b)); gl.deleteVertexArray(v.O); gl.deleteVertexArray(v.A); gl.deleteVertexArray(v.I); } views.delete(id); }
  for (const o of objs) if (!(editing && o === cur)) upload(o);
  if (editing) { // last, so its surface stays live for dragging
    const T = M.topo(cur.mesh); for (const i of [...sel]) if (mode === 'edge' ? !T.E.has(i) : i >= (mode === 'face' ? cur.mesh.F : cur.mesh.V).length) sel.delete(i);
    surf = upload(cur, true); cageTri = cur.mesh.F.flatMap((f, i) => M.triangulate(cur.mesh.V, f).map(t => [i, ...t.map(j => f[j])]));
  } else surf = null;
  live = null; ready = true; overlay(); settle();
}
function moved() { live = surf.update(cur.mesh.V).data; const v = views.get(cur.id); v.key = keyOf(cur); if (gl) up(v.surf, live); overlay(); }
function settle() {
  if (editing && wantsEven(cur) && !evenHit(cur)) polish();
  if (live) { views.get(cur.id).data = live.slice(); live = null; }
  let y = Infinity; for (const o of objs) { if (o.hidden) continue; const d = views.get(o.id).data, r = o.rot; for (let i = 0; i < d.length; i += 6) { const h = r[3] * d[i] + r[4] * d[i + 1] + r[5] * d[i + 2] + o.pos[1]; if (h < y) y = h; } }
  floorY = Number.isFinite(y) ? y : 0; grid(); stats(); paint();
}
const hexText = l => { const t = l.map(o => !o.hidden && views.get(o.id)?.tally).filter(Boolean); if (!t.length) return ''; const c = t.reduce((a, x) => a + x.cells, 0), odd = t.reduce((a, x) => a + x.odd, 0); return `${(c - odd).toLocaleString()} hexagons, ${odd ? odd + ' odd' : 'none odd'}` + (evening(l) ? '. Evening out…' : ''); };
function stats() {
  const n = l => l.reduce((a, o) => a + (o.hidden ? 0 : views.get(o.id)?.nF || 0), 0).toLocaleString(), l = chosen();
  if (editing) $('stats').textContent = `${cur.mesh.V.length} points, ${cur.mesh.F.length} faces` + (hexText([cur]) ? '. ' + hexText([cur]) : cur.shown ? `, ${n([cur])} smooth` : '') + (cur.shown < cur.level ? ` (held at ${cur.shown})` : '');
  else $('stats').textContent = !objs.length ? 'Nothing here yet. Tap Add.' : `${l.length ? l.length + ' of ' : ''}${objs.length} object${objs.length > 1 ? 's' : ''}, ${n(objs)} faces` + (hexText(l.length ? l : objs) ? '. ' + hexText(l.length ? l : objs) : '') + (objs.some(o => o.shown < o.level) ? ' (smoothing held back)' : '');
}
function grid() {
  if (!gl) return; const d = [], c = dark ? [.10, .27, .29] : [.36, .58, .57], n = 6;
  for (let i = -n; i <= n; i++) { const w = i ? .5 : 1; d.push(i, floorY, -n, i, floorY, n, ...c, w, -n, floorY, i, n, floorY, i, ...c, w); }
  up(B.grid, new Float32Array(d)); count.grid = d.length / 10;
}
function overlay() {
  if (!gl) return; if (!editing) return paint(); const V = cur.mesh.V, T = M.topo(cur.mesh), tri = [], fs = [], ls = [], ps = [], selV = mode === 'vertex' ? sel : null;
  const hotE = new Set(mode === 'edge' ? sel : mode === 'face' ? M.convert(cur.mesh, 'face', sel, 'edge') : []);
  for (const t of cageTri) { for (let i = 1; i < 4; i++) tri.push(...V[t[i]]); if (mode === 'face' && sel.has(t[0])) for (let i = 1; i < 4; i++) fs.push(...V[t[i]]); }
  for (const e of T.E.values()) { const s = cur.mesh.C.get(e.k) || 0, h = hotE.has(e.k); ls.push(...V[e.a], ...V[e.b], ...(h ? SEL : s ? CREASE : INK), h ? 2.1 : s ? 1.2 + s * .17 : .8); if (h && s) ls.push(...V[e.a], ...V[e.b], ...CREASE, 1); }
  if (mode === 'vertex') V.forEach((p, i) => ps.push(...p, ...(selV.has(i) ? SEL : cur.mesh.S.get(i) ? CREASE : INK), selV.has(i) ? 15 : 10));
  else for (const [i] of cur.mesh.S) ps.push(...V[i], ...CREASE, 9);
  if (mode === 'face') cur.mesh.F.forEach((f, i) => { if (!sel.has(i)) ps.push(...M.centre(V, f), ...INK, 5); });
  up(B.cage, new Float32Array(tri)); up(B.sel, new Float32Array(fs)); up(B.line, new Float32Array(ls)); up(B.pt, new Float32Array(ps));
  count.cage = tri.length / 3; count.sel = fs.length / 3; count.line = ls.length / 10; count.pt = ps.length / 7; paint();
}

// Camera. R, U, Z and eye are in the space being worked in: the world, or the edited object's own space.
let W = 1, H = 1, dpr = 1, R, U, Z, eye, mvp, world, vp; const FOV = Math.tan(.31);
const shift = () => $('op').hidden ? 0 : .5 * $('op').offsetHeight / H; // keep the model clear of the slider panel
const m4 = (a, b) => a.map(r => [0, 1, 2, 3].map(c => r[0] * b[0][c] + r[1] * b[1][c] + r[2] * b[2][c] + r[3] * b[3][c]));
const columns = rows => { const o = new Float32Array(16); for (let r = 0; r < 4; r++) for (let c = 0; c < 4; c++) o[c * 4 + r] = rows[r][c]; return o; };
const linear = o => o.lin ? mm(o.lin, o.rot) : o.rot; // lin: a scale still being dragged
const model = o => { const l = linear(o); return [[l[0], l[1], l[2], o.pos[0]], [l[3], l[4], l[5], o.pos[1]], [l[6], l[7], l[8], o.pos[2]], [0, 0, 0, 1]]; };
function camera() {
  const cp = Math.cos(cam.pitch), sp = Math.sin(cam.pitch), sy = Math.sin(cam.yaw), cy = Math.cos(cam.yaw);
  Z = [sy * cp, sp, cy * cp]; R = [cy, 0, -sy]; U = cross(Z, R); eye = add(cam.target, mul(Z, cam.dist));
  const f = Math.min(1, W / H) / FOV, n = cam.dist * .02, far = cam.dist * 4 + 40, a = -(far + n) / (far - n), b = -2 * far * n / (far - n), s = shift() * 2, x = f * H / W;
  vp = [[...mul(R, x), -dot(R, eye) * x], [...mul(U, f), -dot(U, eye) * f], [...mul(Z, a), -dot(Z, eye) * a + b], [...mul(Z, -1), dot(Z, eye)]];
  for (let i = 0; i < 4; i++) vp[1][i] += s * vp[3][i];
  world = { R, U, Z, eye };
  if (editing) { mvp = columns(m4(vp, model(cur))); [R, U, Z] = [R, U, Z].map(v => tmv(cur.rot, v)); eye = toLocal(cur, eye); } else mvp = columns(vp);
}
function project(p) { const d = sub(p, eye), w = -dot(d, Z), f = Math.min(W, H) / FOV / 2; return [W / 2 + dot(d, R) * f / w, H / 2 - dot(d, U) * f / w - shift() * H, w]; }
function ray(x, y) { const f = Math.min(W, H) / FOV / 2; return unit(add(add(mul(Z, -1), mul(R, (x - W / 2) / f)), mul(U, (H / 2 - y - shift() * H) / f))); }

let queued = false; const paint = () => { if (!queued) { queued = true; requestAnimationFrame(() => { queued = false; draw(); }); } };
function draw(clean = false) {
  if (!ready) return; camera(); if (gl && !gl.isContextLost()) scene(clean); g2.setTransform(dpr, 0, 0, dpr, 0, 0); g2.clearRect(0, 0, W, H); if (!clean) { handles(); compass(); }
}
function scene(clean) {
  const use = (q, m = mvp) => { gl.useProgram(q.p); gl.uniformMatrix4fv(q.u.m, false, m); return q.u; };
  const list = objs.filter(o => !o.hidden && views.get(o.id).nTri).map(o => ({ o, v: views.get(o.id), rows: model(o) })), flatVP = columns(vp), solid = v => { gl.bindVertexArray(v.A); gl.drawElements(gl.TRIANGLES, v.nTri, gl.UNSIGNED_INT, 0); };
  gl.viewport(0, 0, glc.width, glc.height); gl.clearColor(0, 0, 0, 0); gl.depthMask(true); gl.colorMask(true, true, true, true); gl.stencilMask(255); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT | gl.STENCIL_BUFFER_BIT);
  gl.enable(gl.DEPTH_TEST); gl.depthFunc(gl.LEQUAL); let u;
  const lines = (n, vao, alpha, bias, m) => { u = use(P.line, m); gl.uniform2f(u.view, glc.width, glc.height); gl.uniform1f(u.px, dpr * 2); gl.uniform1f(u.alpha, alpha); gl.uniform1f(u.bias, bias); gl.bindVertexArray(vao); gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 4, n); };
  const points = (alpha, bias) => { if (!count.pt) return; u = use(P.pt); gl.uniform1f(u.px, dpr); gl.uniform1f(u.alpha, alpha); gl.uniform1f(u.bias, bias); gl.bindVertexArray(A.pt); gl.drawArrays(gl.POINTS, 0, count.pt); };
  if (opt.grid) {
    gl.depthMask(false); if (!clean) lines(count.grid, A.grid, .8, 0, flatVP);
    if (world.eye[1] > floorY && list.length) { // cast shadows, flattened on to the floor along the light, never doubled where they overlap
      const lx = -.35, lz = .3, y = floorY, drop = m4(vp, [[1, -lx, 0, lx * y], [0, 0, 0, y], [0, -lz, 1, lz * y], [0, 0, 0, 1]]);
      gl.useProgram(P.flat.p); gl.uniform1f(P.flat.u.bias, 0); gl.uniform4f(P.flat.u.c, 0, .16, .18, dark ? .42 : .3);
      gl.disable(gl.DEPTH_TEST); gl.enable(gl.STENCIL_TEST); gl.stencilFunc(gl.EQUAL, 0, 255); gl.stencilOp(gl.KEEP, gl.KEEP, gl.INCR);
      for (const { v, rows } of list) { gl.uniformMatrix4fv(P.flat.u.m, false, columns(m4(drop, rows))); solid(v); }
      gl.disable(gl.STENCIL_TEST); gl.enable(gl.DEPTH_TEST);
    }
    gl.depthMask(true);
  }
  const { R, U, Z, eye } = world, look = [[...R, -dot(R, eye)], [...U, -dot(U, eye)], [...Z, -dot(Z, eye)], [0, 0, 0, 1]];
  gl.enable(gl.POLYGON_OFFSET_FILL); gl.polygonOffset(1, 1);
  for (const { o, v, rows } of list) {
    const l = linear(o), c = [cross([l[1], l[4], l[7]], [l[2], l[5], l[8]]), cross([l[2], l[5], l[8]], [l[0], l[3], l[6]]), cross([l[0], l[3], l[6]], [l[1], l[4], l[7]])]; // normals under a stretch
    u = use(P.surf, columns(m4(vp, rows))); gl.uniformMatrix4fv(u.mv, false, columns(m4(look, rows))); gl.uniformMatrix3fv(u.nm, false, new Float32Array(c.flatMap(k => [dot(R, k), dot(U, k), dot(Z, k)])));
    gl.uniform1i(u.finish, opt.finish); gl.uniform4f(u.fade, ...(dark ? [.23, .44, .455] : [.51, .725, .71]), editing && o !== cur && !clean ? .55 : 0); solid(v);
  }
  if (opt.odd) for (const { v, rows } of list) if (v.nOdd) { // blue: fewer than six sides, gold: more
    u = use(P.flat, columns(m4(vp, rows))); gl.uniform1f(u.bias, .0001); gl.bindVertexArray(v.O);
    if (v.nLess) { gl.uniform4f(u.c, .13, .36, .85, .62); gl.drawElements(gl.TRIANGLES, v.nLess, gl.UNSIGNED_INT, 0); }
    if (v.nOdd > v.nLess) { gl.uniform4f(u.c, .95, .68, .05, .7); gl.drawElements(gl.TRIANGLES, v.nOdd - v.nLess, gl.UNSIGNED_INT, v.nLess * 4); }
  }
  for (const { o, v, rows } of list) if (v.nIso && (v.tally || opt.iso && !clean) && !(editing && o !== cur && !clean)) { u = use(P.flat, columns(m4(vp, rows))); gl.uniform1f(u.bias, .0002); gl.uniform4f(u.c, .05, .25, .27, v.tally ? .9 : editing ? .55 : .3); gl.bindVertexArray(v.I); gl.drawElements(gl.LINES, v.nIso, gl.UNSIGNED_INT, 0); }
  if (!editing && !clean) { // outline: mark the selected shapes, then draw them nudged in eight directions around the mark
    const l = list.filter(x => picks.includes(x.o.id)); if (l.length) {
      gl.clear(gl.STENCIL_BUFFER_BIT); gl.disable(gl.DEPTH_TEST); gl.enable(gl.STENCIL_TEST); gl.stencilOp(gl.KEEP, gl.KEEP, gl.REPLACE); gl.useProgram(P.flat.p); gl.uniform1f(P.flat.u.bias, 0);
      gl.stencilFunc(gl.ALWAYS, 1, 255); gl.colorMask(false, false, false, false); for (const { v, rows } of l) { gl.uniformMatrix4fv(P.flat.u.m, false, columns(m4(vp, rows))); solid(v); }
      gl.colorMask(true, true, true, true); gl.stencilFunc(gl.EQUAL, 0, 255); gl.stencilOp(gl.KEEP, gl.KEEP, gl.KEEP); gl.uniform4f(P.flat.u.c, ...SEL, 1);
      for (const { v, rows } of l) { const b = m4(vp, rows); for (let i = 0; i < 8; i++) { const x = Math.cos(i * TAU / 8) * 5 / W, y = Math.sin(i * TAU / 8) * 5 / H; gl.uniformMatrix4fv(P.flat.u.m, false, columns([b[0].map((q, j) => q + x * b[3][j]), b[1].map((q, j) => q + y * b[3][j]), b[2], b[3]])); solid(v); } }
      gl.disable(gl.STENCIL_TEST); gl.enable(gl.DEPTH_TEST);
    }
  }
  if (editing && opt.cage && !clean) {
    // Hidden parts are faint. Visible parts are tested against the cage itself, so what looks reachable is what a tap can reach.
    gl.disable(gl.DEPTH_TEST); lines(count.line, A.line, opt.xray ? .5 : .13, 0); points(opt.xray ? .6 : .13, 0);
    gl.enable(gl.DEPTH_TEST); gl.clear(gl.DEPTH_BUFFER_BIT); gl.colorMask(false, false, false, false); u = use(P.flat); gl.uniform1f(u.bias, 0); gl.uniform4f(u.c, 0, 0, 0, 1); gl.bindVertexArray(A.cage); gl.drawArrays(gl.TRIANGLES, 0, count.cage); gl.colorMask(true, true, true, true);
    if (count.sel) { u = use(P.flat); gl.uniform1f(u.bias, .0004); gl.uniform4f(u.c, ...SEL, .38); gl.bindVertexArray(A.sel); gl.drawArrays(gl.TRIANGLES, 0, count.sel); }
    lines(count.line, A.line, 1, .0008); points(1, .0014);
  }
  gl.disable(gl.POLYGON_OFFSET_FILL); gl.bindVertexArray(null);
}

// ---------- handles ----------
const AXV = [[1, 0, 0], [0, 1, 0], [0, 0, 1]], AX = { x: [1, 0, 0], y: [0, 1, 0], z: [0, 0, 1] }, COL = { x: '#c81e3a', y: '#1f7a34', z: '#1c4fc4', n: '#ff5c29', v: '#fff' };
// One object stretches along its own axes. Everything else in object mode follows the world.
const axes = () => { const o = !editing && gizmo === 'scale' && picks.length === 1 && byId(picks[0]); return Object.entries(o ? { x: [o.rot[0], o.rot[3], o.rot[6]], y: [o.rot[1], o.rot[4], o.rot[7]], z: [o.rot[2], o.rot[5], o.rot[8]] } : AX); };
let hits = [], drag = null, readout = '', rect = null;
function faceNormal() { if (!editing || mode !== 'face' || !sel.size) return null; let fs = [...sel]; if (opt.sym && !spansMid()) fs = fs.filter(i => M.centre(cur.mesh.V, cur.mesh.F[i])[0] * side > 0); if (!fs.length) return null; const n = unit(fs.map(i => M.normal(cur.mesh.V, cur.mesh.F[i])).reduce(add)); if (spansMid()) n[0] = 0; return len(n) > .5 ? unit(n) : null; }
function handles() {
  hits = []; if (editing && !opt.cage) return;
  if (rect) { g2.strokeStyle = '#fff'; g2.fillStyle = '#ffffff2e'; g2.lineWidth = 2; g2.setLineDash([6, 5]); g2.fillRect(...rect); g2.strokeRect(...rect); g2.setLineDash([]); }
  const c = drag?.pivot || pivot(); if (!c) return; const q = project(c); if (q[2] < .01) return;
  const px = 78, unitLen = px * q[2] * 2 * FOV / Math.min(W, H); g2.lineCap = 'round';
  const stroke = (path, col, w) => { g2.beginPath(); path(); g2.strokeStyle = '#ffffffd9'; g2.lineWidth = w + 3; g2.stroke(); g2.strokeStyle = col; g2.lineWidth = w; g2.stroke(); };
  const disc = (x, y, r, col) => { g2.beginPath(); g2.arc(x, y, r, 0, TAU); g2.fillStyle = col; g2.fill(); g2.lineWidth = 2; g2.strokeStyle = '#fff'; g2.stroke(); };
  if (gizmo === 'rotate') {
    for (const [k, a] of [...axes(), ['v', Z]]) {
      const s = unit(cross(a, Math.abs(a[1]) < .9 ? [0, 1, 0] : [1, 0, 0])), t = cross(a, s), pts = [], r = k === 'v' ? 1.22 : 1;
      for (let i = 0; i <= 48; i++) { const h = i / 48 * TAU, o = add(mul(s, Math.cos(h) * unitLen * r), mul(t, Math.sin(h) * unitLen * r)); if (k === 'v' || dot(o, Z) > -.05 * unitLen) pts.push(project(add(c, o))); else pts.push(null); }
      stroke(() => { let pen = false; for (const p of pts) { if (!p) { pen = false; continue; } pen ? g2.lineTo(p[0], p[1]) : g2.moveTo(p[0], p[1]); pen = true; } }, k === 'v' ? '#0c2a2d' : COL[k], 3);
      hits.push({ k, a, pts: pts.filter(Boolean) });
    }
  } else {
    const list = axes(), n = gizmo === 'move' && faceNormal();
    if (n && Math.max(...n.map(Math.abs)) < .98) list.push(['n', n]);
    for (const [k, a] of list.map(([k, a]) => [k, a, project(add(c, mul(a, unitLen)))]).sort((a, b) => b[2][2] - a[2][2])) {
      const e = project(add(c, mul(a, unitLen * (k === 'n' ? 1.25 : 1)))), dx = e[0] - q[0], dy = e[1] - q[1], l = Math.hypot(dx, dy); if (l < 16) continue;
      stroke(() => { g2.moveTo(q[0], q[1]); g2.lineTo(e[0], e[1]); }, COL[k], 3.5);
      if (gizmo === 'move') { const ux = dx / l, uy = dy / l; g2.beginPath(); g2.moveTo(e[0] + ux * 15, e[1] + uy * 15); g2.lineTo(e[0] - uy * 9, e[1] + ux * 9); g2.lineTo(e[0] + uy * 9, e[1] - ux * 9); g2.closePath(); g2.fillStyle = COL[k]; g2.lineWidth = 2; g2.strokeStyle = '#fff'; g2.fill(); g2.stroke(); }
      else { g2.fillStyle = COL[k]; g2.strokeStyle = '#fff'; g2.lineWidth = 2; g2.fillRect(e[0] - 8, e[1] - 8, 16, 16); g2.strokeRect(e[0] - 8, e[1] - 8, 16, 16); }
      hits.push({ k, a, seg: [q, e], tip: [e[0] + dx / l * 6, e[1] + dy / l * 6] });
    }
    disc(q[0], q[1], 10, '#0c2a2d'); hits.push({ k: 'c', at: q });
  }
  if (readout) { g2.font = '600 15px Figtree,system-ui,sans-serif'; const w = g2.measureText(readout).width + 20, x = Math.max(6, Math.min(W - w - 6, q[0] - w / 2)), y = Math.max(8, q[1] - px - 66); g2.fillStyle = '#0c2a2d'; g2.beginPath(); g2.roundRect(x, y, w, 30, 9); g2.fill(); g2.fillStyle = '#fff'; g2.textBaseline = 'middle'; g2.textAlign = 'left'; g2.fillText(readout, x + 10, y + 16); }
}
let dots = [];
function compass() {
  const cx = W - 44, cy = 46, { R, U, Z } = world; dots = [];
  for (const [k, a] of Object.entries(AX)) for (const s of [1, -1]) { const v = mul(a, s); dots.push({ k, s, v, x: cx + dot(v, R) * 30, y: cy - dot(v, U) * 30, d: dot(v, Z) }); }
  dots.sort((a, b) => a.d - b.d);
  for (const o of dots) { if (o.s > 0) { g2.beginPath(); g2.moveTo(cx, cy); g2.lineTo(o.x, o.y); g2.lineWidth = 3; g2.strokeStyle = COL[o.k]; g2.stroke(); } g2.beginPath(); g2.arc(o.x, o.y, o.s > 0 ? 10 : 6, 0, TAU); g2.fillStyle = o.s > 0 ? COL[o.k] : '#ffffffa0'; g2.fill(); if (o.s < 0) { g2.lineWidth = 2; g2.strokeStyle = COL[o.k]; g2.stroke(); } else { g2.fillStyle = '#fff'; g2.font = '700 13px Figtree,system-ui,sans-serif'; g2.textAlign = 'center'; g2.textBaseline = 'middle'; g2.fillText(o.k.toUpperCase(), o.x, o.y + .5); } }
}
const segDist = (x, y, a, b) => { const dx = b[0] - a[0], dy = b[1] - a[1], t = Math.max(0, Math.min(1, ((x - a[0]) * dx + (y - a[1]) * dy) / (dx * dx + dy * dy || 1))); return [Math.hypot(x - a[0] - t * dx, y - a[1] - t * dy), t]; };
function hitHandle(x, y) {
  let best = null, bd = 24;
  for (const h of hits) {
    let d = 99;
    if (h.at) d = Math.hypot(x - h.at[0], y - h.at[1]) - 2;
    else if (h.pts) for (let i = 1; i < h.pts.length; i++) d = Math.min(d, segDist(x, y, h.pts[i - 1], h.pts[i])[0] + 3);
    else { d = Math.min(Math.hypot(x - h.tip[0], y - h.tip[1]) - 4, segDist(x, y, ...h.seg)[1] > .3 ? segDist(x, y, ...h.seg)[0] + 5 : 99); }
    if (d < bd) { bd = d; best = h; }
  }
  return best;
}
const onAxis = (x, y, c, a) => { const d = ray(x, y), w = sub(eye, c), b = dot(d, a), k = 1 - b * b; return k < 1e-5 ? 0 : (dot(w, a) - b * dot(w, d)) / k; };
const onPlane = (x, y, c) => { const d = ray(x, y); return add(eye, mul(d, dot(sub(c, eye), Z) / dot(d, Z))); };
function startDrag(h, x, y) {
  endOp(); markSel(); const c = pivot(); if (!c) return; const q = project(c);
  drag = { h, x, y, pivot: c, c0: c, q, V: editing ? cur.mesh.V : null, from: editing ? null : chosen().map(o => ({ o, pos: o.pos, rot: o.rot })), ...(editing ? halves() : { mid: new Set() }), kind: gizmo, ang: Math.atan2(q[1] - y, x - q[0]), turn: 0, moved: false };
  if (h.k !== 'c' && gizmo !== 'rotate') drag.t0 = onAxis(x, y, c, h.a);
  if (h.k === 'c') drag.p0 = onPlane(x, y, c);
}
function moveDrag(x, y) {
  const d = drag, { h, c0: c } = d, snap = opt.snap, r = v => Math.round(v * 10) / 10, fx = v => (v >= 0 ? '+' : '−') + Math.abs(v).toFixed(2); let f;
  if (d.kind === 'move') {
    let o;
    if (h.k === 'c') { o = sub(onPlane(x, y, c), d.p0); if (snap) o = o.map(r); readout = ''; }
    else { let t = onAxis(x, y, c, h.a) - d.t0; if (snap) t = r(t); o = mul(h.a, t); readout = (h.k === 'n' ? 'Out ' : h.k.toUpperCase() + ' ') + fx(t); }
    if (d.mid.size || spansMid()) o = [0, o[1], o[2]];
    f = p => add(p, o); d.pivot = add(c, o);
  } else if (d.kind === 'rotate') {
    const face = dot(h.a, unit(sub(eye, c)));
    if (Math.abs(face) < .25) { const t = unit(cross(h.a, Z)), e = project(add(c, mul(t, .01 * d.q[2]))), l = Math.hypot(e[0] - d.q[0], e[1] - d.q[1]) || 1; d.turn = ((x - d.x) * (e[0] - d.q[0]) + (y - d.y) * (e[1] - d.q[1])) / l / 78; }
    else { const a = Math.atan2(d.q[1] - y, x - d.q[0]); let k = a - d.ang; if (k > Math.PI) k -= TAU; if (k < -Math.PI) k += TAU; d.turn += k * Math.sign(face); d.ang = a; }
    let a = d.turn; if (snap) a = Math.round(a / (TAU / 24)) * TAU / 24;
    const C = Math.cos(a), S = Math.sin(a); readout = Math.round(a * 360 / TAU) + '°';
    f = p => { const v = sub(p, c); return add(c, add(add(mul(v, C), mul(cross(h.a, v), S)), mul(h.a, dot(h.a, v) * (1 - C)))); };
  } else {
    let s = h.k === 'c' ? Math.exp((x - d.x + d.y - y) / 130) : (onAxis(x, y, c, h.a)) / d.t0; if (snap) s = r(s); if (!Number.isFinite(s)) s = 1; if (!editing) s = Math.max(.02, s);
    readout = Math.round(s * 100) + '%';
    f = p => { const v = sub(p, c); return add(c, h.k === 'c' ? mul(v, s) : add(v, mul(h.a, dot(v, h.a) * (s - 1)))); };
  }
  if (d.from) { // whole objects: f is the same movement for every point, so read its matrix off three directions
    const o = f(c), k = AXV.map(a => sub(f(add(c, a)), o)), A = [k[0][0], k[1][0], k[2][0], k[0][1], k[1][1], k[2][1], k[0][2], k[1][2], k[2][2]];
    for (const b of d.from) { b.o.pos = f(b.pos); if (d.kind === 'rotate') b.o.rot = tidy(mm(A, b.rot)); else if (d.kind === 'scale') b.o.lin = A; }
    d.moved = true; return paint();
  }
  const V = d.V.slice(); for (const v of d.lead) { const p = f(d.V[v]); if (d.mid.has(v)) p[0] = 0; V[v] = p; } for (const [a, b] of d.follow) V[b] = [-V[a][0], V[a][1], V[a][2]];
  cur.mesh = { ...cur.mesh, V }; d.moved = true; moved();
}
function endDrag(cancel) { const d = drag; drag = null; readout = ''; if (!d) return;
  if (d.from) {
    for (const b of d.from) {
      const A = b.o.lin; delete b.o.lin; if (cancel) { b.o.pos = b.pos; b.o.rot = b.rot; }
      else if (A) { const k = mm(flipM(b.rot), mm(A, b.rot)); b.o.mesh = { ...b.o.mesh, V: b.o.mesh.V.map(p => mv(k, p)) }; } // subdivision follows any stretch exactly, so writing it in changes nothing on screen
    }
    if (!cancel && d.moved) { if (d.kind === 'scale') rebuild(); commit(); } return settle();
  }
  if (cancel) { cur.mesh = { ...cur.mesh, V: d.V }; moved(); } else if (d.moved) { mir = null; commit(); } settle(); }

// ---------- picking ----------
function cast(o, d) { // nearest cage face along a ray
  let best = null, bt = Infinity; const V = cur.mesh.V;
  for (const [f, a, b, c] of cageTri) { const e1 = sub(V[b], V[a]), e2 = sub(V[c], V[a]), p = cross(d, e2), k = dot(e1, p); if (Math.abs(k) < 1e-12) continue; const s = sub(o, V[a]), u = dot(s, p) / k; if (u < -1e-6 || u > 1 + 1e-6) continue; const q = cross(s, e1), v = dot(d, q) / k; if (v < -1e-6 || u + v > 1 + 1e-6) continue; const t = dot(e2, q) / k; if (t > 1e-4 && t < bt) { bt = t; best = f; } }
  return { f: best, t: bt };
}
const seen = p => { if (opt.xray) return true; const d = sub(p, eye), l = len(d); return cast(eye, mul(d, 1 / l)).t > l * (1 - 2e-3) - .004; };
function pick(x, y) {
  if (mode === 'face') { const h = cast(eye, ray(x, y)); return h.f ?? -1; }
  const c = [];
  if (mode === 'vertex') cur.mesh.V.forEach((p, i) => { const q = project(p), d = Math.hypot(q[0] - x, q[1] - y); if (q[2] > 0 && d < 30) c.push([d, i, p, q[2]]); });
  else for (const e of M.topo(cur.mesh).E.values()) { const a = project(cur.mesh.V[e.a]), b = project(cur.mesh.V[e.b]); if (a[2] < 0 || b[2] < 0) continue; const [d, t] = segDist(x, y, a, b); if (d < 26) c.push([d, e.k, mix(cur.mesh.V[e.a], cur.mesh.V[e.b], Math.max(.03, Math.min(.97, t))), a[2]]); }
  c.sort((a, b) => a[0] - b[0] || a[3] - b[3]);
  for (const o of c.slice(0, 40)) if (seen(o[2])) return o[1];
  return -1;
}
// The object under a point on screen. Looks a little around it too, since a fingertip is wide.
function pickObject(x, y) {
  for (const [dx, dy] of [[0, 0], [12, 0], [-12, 0], [0, 12], [0, -12]]) {
    let d = ray(x + dx, y + dy); if (editing) d = mv(cur.rot, d); let best = null, bt = Infinity;
    for (const o of objs) {
      if (o.hidden) continue; const { data: D, idx: T } = views.get(o.id), e = toLocal(o, world.eye), q = tmv(o.rot, d);
      for (let i = 0; i < T.length; i += 3) {
        const a = 6 * T[i], b = 6 * T[i + 1], c = 6 * T[i + 2], ax = D[b] - D[a], ay = D[b + 1] - D[a + 1], az = D[b + 2] - D[a + 2], bx = D[c] - D[a], by = D[c + 1] - D[a + 1], bz = D[c + 2] - D[a + 2];
        const px = q[1] * bz - q[2] * by, py = q[2] * bx - q[0] * bz, pz = q[0] * by - q[1] * bx, k = ax * px + ay * py + az * pz; if (k > -1e-14 && k < 1e-14) continue;
        const sx = e[0] - D[a], sy = e[1] - D[a + 1], sz = e[2] - D[a + 2], u = (sx * px + sy * py + sz * pz) / k; if (u < 0 || u > 1) continue;
        const rx = sy * az - sz * ay, ry = sz * ax - sx * az, rz = sx * ay - sy * ax, v = (q[0] * rx + q[1] * ry + q[2] * rz) / k; if (v < 0 || u + v > 1) continue;
        const t = (bx * rx + by * ry + bz * rz) / k; if (t > 1e-4 && t < bt) { bt = t; best = o; }
      }
    }
    if (best) return best;
  }
  return null;
}
function tapObject(x, y) {
  const o = pickObject(x, y), now = performance.now(), twice = now - last.t < 340 && last.id === (o?.id ?? null); last = { t: twice ? 0 : now, id: o?.id ?? null };
  if (!o) { if (twice) frame(); else if (!opt.multi) choose([]); return; }
  if (twice) { enter(o); return toast(`Editing ${o.name}.`); }
  if (opt.multi) choose(picks.includes(o.id) ? picks.filter(i => i !== o.id) : [...picks, o.id]); else choose([o.id]);
}
function place(id) { const v = M.vertsOf(cur.mesh, mode, [id]), x = mean(v.map(i => cur.mesh.V[i]))[0]; if (Math.abs(x) > 1e-4) side = Math.sign(x); }
let last = { t: 0, id: null };
function tap(x, y) {
  for (const o of dots.slice().reverse()) if (Math.hypot(x - o.x, y - o.y) < 15) return snapView(o);
  if (!editing) return tapObject(x, y);
  if (!opt.cage) return toast('The cage is hidden. Turn it on in View to edit.');
  const id = pick(x, y), now = performance.now(), twice = now - last.t < 340 && last.id === id; last = { t: twice ? 0 : now, id };
  endOp();
  if (id === -1) { const o = twice && pickObject(x, y); if (o && o !== cur) { enter(o); return toast(`Editing ${o.name}.`); } if (twice) frame(); else if (!opt.multi) sel.clear(); return picked(); }
  place(id);
  if (twice && mode === 'edge') { const l = withTwins(M.edgeLoop(cur.mesh, id)); if (!opt.multi) sel.clear(); l.forEach(i => sel.add(i)); return picked(); }
  if (twice && mode === 'face') { const s = withTwins([id]); if (!opt.multi) sel.clear(); s.forEach(i => sel.add(i)); return picked(); }
  const s = withTwins([id]), had = sel.has(id);
  if (opt.multi) s.forEach(i => had ? sel.delete(i) : sel.add(i)); else { const only = had && sel.size === s.length; sel = new Set(only ? [] : s); }
  picked();
}
function picked() { overlay(); tools(); }
function boxPick([x, y, w, h]) {
  const x0 = Math.min(x, x + w), x1 = Math.max(x, x + w), y0 = Math.min(y, y + h), y1 = Math.max(y, y + h), inside = p => { const q = project(p); return q[2] > 0 && q[0] >= x0 && q[0] <= x1 && q[1] >= y0 && q[1] <= y1; }; let out = [];
  if (!editing) { const l = objs.filter(o => !o.hidden && o.mesh.V.length && inside(toWorld(o, bounds(o.mesh.V).mid))).map(o => o.id); return choose(opt.multi ? [...new Set([...picks, ...l])] : l); }
  if (mode === 'vertex') out = cur.mesh.V.flatMap((p, i) => inside(p) && seen(p) ? [i] : []);
  else if (mode === 'edge') out = [...M.topo(cur.mesh).E.values()].filter(e => inside(cur.mesh.V[e.a]) && inside(cur.mesh.V[e.b]) && seen(mix(cur.mesh.V[e.a], cur.mesh.V[e.b], .5))).map(e => e.k);
  else out = cur.mesh.F.flatMap((f, i) => { const c = M.centre(cur.mesh.V, f); return inside(c) && (opt.xray || dot(M.normal(cur.mesh.V, f), sub(eye, c)) > 0 && seen(c)) ? [i] : []; });
  endOp(); if (!opt.multi) sel.clear(); withTwins(out).forEach(i => sel.add(i)); if (out.length) place(out[0]); picked();
}
function setMode(m) { if (m === mode) return; endOp(); const s = M.convert(cur.mesh, mode, sel, m); mode = m; sel = new Set(s); ui(); overlay(); }
function snapView(o) { const v = o.v; let yaw = cam.yaw, pitch; if (o.k === 'y') { pitch = o.s * (Math.PI / 2 - .001); yaw = Math.round(yaw / (Math.PI / 2)) * Math.PI / 2; } else { pitch = 0; yaw = Math.atan2(v[0], v[2]); } glide({ yaw, pitch }); }
let gliding = 0;
function glide(to) {
  if (to.yaw !== undefined) { while (to.yaw - cam.yaw > Math.PI) to.yaw -= TAU; while (to.yaw - cam.yaw < -Math.PI) to.yaw += TAU; }
  const from = { ...cam }, t0 = performance.now(), me = ++gliding, ms = matchMedia('(prefers-reduced-motion:reduce)').matches ? 1 : 260;
  const go = () => { if (me !== gliding) return; const t = Math.min(1, (performance.now() - t0) / ms), k = t * t * (3 - 2 * t); for (const i in to) cam[i] = i === 'target' ? mix(from.target, to.target, k) : from[i] + (to[i] - from[i]) * k; paint(); if (t < 1) requestAnimationFrame(go); }; go();
}
function frame() {
  const ps = editing ? (sel.size ? M.vertsOf(cur.mesh, mode, sel).map(v => cur.mesh.V[v]) : cur.mesh.V).map(p => toWorld(cur, p)) : (picks.length ? chosen() : objs.filter(o => !o.hidden)).flatMap(o => o.mesh.V.map(p => toWorld(o, p)));
  if (!ps.length) return; const b = bounds(ps); glide({ target: b.mid, dist: Math.max(.35, b.size / 2) / FOV * 1.15 });
}

// ---------- fingers ----------
const ptr = new Map(); let one = null, two = null;
const at = e => { const b = over.getBoundingClientRect(); return [e.clientX - b.left, e.clientY - b.top]; };
over.addEventListener('pointerdown', e => {
  e.preventDefault(); try { over.setPointerCapture(e.pointerId); } catch {} const p = at(e); ptr.set(e.pointerId, p); gliding++;
  if (ptr.size === 1) { const h = e.button ? null : hitHandle(...p); one = { id: e.pointerId, s: p, p, go: false, pan: e.button > 0 || e.shiftKey }; if (h) startDrag(h, ...p); }
  else if (ptr.size === 2) { if (drag?.moved) return; endDrag(true); rect = null; one = null; two = null; pinch(); }
});
function pinch() { const [a, b] = [...ptr.values()], m = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2], d = Math.hypot(a[0] - b[0], a[1] - b[1]); if (two) { zoom(two.d / d); pan(m[0] - two.m[0], m[1] - two.m[1]); } two = { m, d }; }
const zoom = k => { cam.dist = Math.max(.4, Math.min(80, cam.dist * k)); };
const pan = (dx, dy) => { const s = cam.dist * 2 * FOV / Math.min(W, H); cam.target = add(cam.target, add(mul(world.R, -dx * s), mul(world.U, dy * s))); };
over.addEventListener('pointermove', e => {
  if (!ptr.has(e.pointerId)) return; const p = at(e); ptr.set(e.pointerId, p);
  if (ptr.size >= 2 && !drag) { pinch(); return paint(); }
  if (!one || one.id !== e.pointerId) return;
  if (!one.go) { if (Math.hypot(p[0] - one.s[0], p[1] - one.s[1]) < 7) return; one.go = true; one.p = drag ? one.s : p; }
  if (drag) return moveDrag(...p);
  if (opt.box && !one.pan) { rect = [one.s[0], one.s[1], p[0] - one.s[0], p[1] - one.s[1]]; return paint(); }
  const dx = p[0] - one.p[0], dy = p[1] - one.p[1]; one.p = p;
  if (one.pan) pan(dx, dy); else { cam.yaw -= dx * .009; cam.pitch = Math.max(-1.5698, Math.min(1.5698, cam.pitch + dy * .009)); }
  paint();
});
function lift(e, cancel) {
  if (!ptr.delete(e.pointerId)) return; if (ptr.size < 2) two = null;
  if (one?.id === e.pointerId) { const o = one; one = null; if (drag) { const still = !drag.moved; endDrag(cancel); if (still && !cancel) tap(...o.s); } else if (rect) { const r = rect; rect = null; if (!cancel) boxPick(r); paint(); } else if (!o.go && !cancel) tap(...o.s); }
  view();
}
over.addEventListener('pointerup', e => lift(e, false)); over.addEventListener('pointercancel', e => lift(e, true));
over.addEventListener('contextmenu', e => e.preventDefault());
over.addEventListener('wheel', e => { e.preventDefault(); zoom(Math.exp(e.deltaY * .0012)); paint(); view(); }, { passive: false });

// ---------- operations ----------
// A tool with sliders reruns from the same starting mesh, so the result stays adjustable until something else is done.
function run(name, params, fn) {
  endOp(); markSel(); const base = cur.mesh, bmode = mode, ids = withTwins([...sel]), pre = hi, vals = params.map(p => p.v);
  const go = () => fn(base, ids, ...vals, bmode);
  const r = attempt(go); if (!r) return; accept(r); commit();
  if (!params.length) return;
  op = { pre }; $('opname').textContent = name; $('opsliders').replaceChildren(...params.map((p, i) => {
    const l = document.createElement('label'), s = document.createElement('span'), n = document.createElement('input'), o = document.createElement('output');
    s.textContent = p.n; Object.assign(n, { type: 'range', min: p.min, max: p.max, step: p.step || (p.max - p.min) / 200, value: p.v, id: 'op-' + i }); const show = () => o.textContent = (+n.value).toFixed(2).replace(/^-(0\.00)$/, '$1').replace('-', '−'); show();
    n.addEventListener('input', () => { vals[i] = +n.value; show(); const r = attempt(go); if (r) { accept(r); hist[hi] = state(); saved = false; draft(); } });
    l.append(s, n, o); return l;
  })); $('op').hidden = false; $('aids').hidden = $('stats').hidden = true; paint();
}
function accept(r) { cur.mesh = r.m; mode = r.mode; sel = new Set(r.ids); rebuild(); ui(); }
function endOp() { if (!op) return; op = null; $('op').hidden = true; $('aids').hidden = $('stats').hidden = false; paint(); }
$('opdone').onclick = endOp; $('opcancel').onclick = () => travel(-1);
const scaleOf = () => { const es = M.convert(cur.mesh, mode, sel, 'edge'); if (!es.length) return 1; return es.reduce((s, k) => { const [a, b] = ends(k); return s + len(sub(cur.mesh.V[a], cur.mesh.V[b])); }, 0) / es.length; };
const V_ = (m, md, ids) => M.vertsOf(m, md, ids);
const edit = (name, fn) => run(name, [], (m, ids) => fn(m, ids));
// ---------- object list ----------
function listObjects() {
  $('objlist').replaceChildren(...objs.map(o => {
    const w = document.createElement('div'), n = document.createElement('input'), s = document.createElement('button'), h = document.createElement('button'); w.className = 'row';
    Object.assign(n, { className: 'field', value: o.name, maxLength: 40, id: 'name-' + o.id }); n.setAttribute('aria-label', 'Name'); n.onchange = () => { const v = n.value.trim(); if (!v) return n.value = o.name; markSel(); o.name = v; commit(); ui(); };
    s.className = 'wide'; s.style.flex = '0 0 76px'; s.textContent = picks.includes(o.id) ? 'Selected' : 'Select'; press(s, picks.includes(o.id)); s.style.padding = '0'; s.onclick = () => { if (o.hidden) { o.hidden = false; rebuild(); } choose(opt.multi ? picks.includes(o.id) ? picks.filter(i => i !== o.id) : [...picks, o.id] : [o.id]); listObjects(); };
    h.innerHTML = icon(o.hidden ? 'M3 12s4-6 9-6 9 6 9 6-4 6-9 6-9-6-9-6zM4 20 20 4' : 'M3 12s4-6 9-6 9 6 9 6-4 6-9 6-9-6-9-6zM12 10a2 2 0 1 0 0 4 2 2 0 0 0 0-4z'); h.setAttribute('aria-label', (o.hidden ? 'Show ' : 'Hide ') + o.name); h.onclick = () => { o.hidden = !o.hidden; if (o.hidden) choose(picks.filter(i => i !== o.id)); rebuild(); ui(); draft(); listObjects(); };
    w.append(n, s, h); return w;
  }));
  $('objnone').hidden = objs.length > 0;
}
const icon = d => `<svg viewBox="0 0 24 24"><path d="${d}"/></svg>`;
const T = {
  extrude: ['Extrude', 'M5 20h14v-7H5zM12 10V3M9 6l3-3 3 3', () => { const s = scaleOf(); if (mode === 'face') run('Extrude', [{ n: 'Distance', min: -2 * s, max: 2 * s, v: .5 * s }, { n: 'Taper', min: -.5 * s, max: .5 * s, v: 0 }], (m, i, d, t) => M.lift(m, i, d, t, true)); else run('Extrude edge', [{ n: 'Distance', min: 0, max: 2 * s, v: .5 * s }], M.extrudeEdges); }],
  inset: ['Inset', 'M4 4h16v16H4zM8.500 8.500h7v7h-7zM4 4l4.500 4.500M20 4l-4.500 4.500M4 20l4.500-4.500M20 20l-4.500-4.500', () => { const s = scaleOf(); run('Inset', [{ n: 'Width', min: 0, max: .5 * s, v: .2 * s }, { n: 'Depth', min: -s, max: s, v: 0 }], (m, i, w, d) => M.lift(m, i, d, w, false)); }],
  bevel: ['Bevel', 'M4 20V10l6-6h10v16zM4 10h10l6-6M14 10v10', () => run('Bevel', [{ n: 'Width', min: .02, max: .98, v: .4 }], M.bevel)],
  cut: ['Loop cut', 'M4 4h16v16H4zM12 2v20', () => run('Loop cut', [{ n: 'Position', min: .05, max: .95, v: .5 }], (m, i, p) => M.loopCut(m, i, p))],
  crease: ['Crease', 'M3 18 12 6l9 12M12 6v12', () => {
    const was = mode === 'vertex' ? Math.max(0, ...[...sel].map(v => cur.mesh.S.get(v) || 0)) : Math.max(0, ...rim(cur.mesh, mode, [...sel]).map(k => cur.mesh.C.get(k) || 0));
    run('Crease', [{ n: 'Sharpness', min: 0, max: 10, step: .25, v: was || 3 }], (m, ids, s, md) => { const C = new Map(m.C), S = new Map(m.S); if (md === 'vertex') for (const v of ids) s ? S.set(v, s) : S.delete(v); else for (const k of rim(m, md, ids)) s ? C.set(k, s) : C.delete(k); return { m: { ...m, C, S }, mode: md, ids }; });
  }],
  bridge: ['Bridge', 'M3 5h5v14H3zM16 5h5v14h-5zM8 8h8M8 16h8', () => edit('Bridge', (m, i) => M.bridge(m, mode, i))],
  split: ['Split', 'M4 4h16v16H4zM12 4v16M4 12h16', () => edit('Split', M.splitFaces)],
  connect: ['Connect', 'M4 4h16v16H4zM4 20 20 4', () => edit('Connect', M.connect)],
  fill: ['Fill', 'M4 8l8-4 8 4v8l-8 4-8-4zM9 12h6M12 9v6', () => edit('Fill', (m, i) => M.fill(m, mode, i, mode === 'vertex' ? bySide(i) : null))],
  merge: ['Merge', 'M4 4l5 5M20 4l-5 5M4 20l5-5M20 20l-5-5M12 10.500v3M10.500 12h3', () => edit('Merge', (m, ids) => M.merge(m, mode === 'vertex' ? bySide(ids) : M.islands(m, V_(m, mode, ids), M.convert(m, mode, ids, 'edge')), mode))],
  dissolve: ['Dissolve', 'M4 4h16v16H4zM12 7v2M12 11v2M12 15v2', () => edit('Dissolve', (m, i) => M.dissolve(m, mode === 'vertex' ? i.flatMap(v => M.topo(m).ve[v]) : i, mode))],
  duplicate: ['Duplicate', 'M8 8h12v12H8zM16 8V4H4v12h4', () => edit('Duplicate', (m, i) => { const s = scaleOf() * .5; return M.duplicate(m, i, opt.sym ? [0, s, 0] : [s, s, 0]); })],
  smooth: ['Relax', 'M3 15c4-9 6 3 9-3s5-6 9-3', () => edit('Relax', (m, i) => keepIds(M.relax(m, V_(m, mode, i)), i))],
  flatten: ['Flatten', 'M3 19h18M7 5v8M12 4v9M17 5v8M5 11l2 2 2-2M15 11l2 2 2-2', () => edit('Flatten', (m, i) => keepIds(M.flatten(m, bySide(V_(m, mode, i))), i))],
  flip: ['Flip sides', 'M4 12h16M8 8V3M6 5l2-2 2 2M16 16v5M14 19l2 2 2-2', () => { const ids = [...sel]; run('Flip', [], m => ({ m: M.flip(m), mode, ids })); }],
  refine: ['Refine all', 'M3 3h18v18H3zM9 3v18M15 3v18M3 9h18M3 15h18', () => { if (cur.mesh.F.length > 3000) return toast('The cage is already very dense.'); const hex = cur.kind === 'hex', from = cur.from; if (hex) cur.from = 'faces'; run('Refine', [], m => { const r = hex ? M.hexMesh(m, from === 'faces' ? 2 : 1, from, cur.even) : M.subdivided(m, 1); return { m: r, mode, ids: [] }; }); toast('The smooth shape is now the cage.'); }],
  del: ['Delete', 'M5 7h14M10 4h4M7 7l1 13h8l1-13M10.500 11v5M13.500 11v5', () => edit('Delete', (m, i) => M.remove(m, mode, i))],
  separate: ['Separate', 'M4 8h8v12H4zM14 4h6v6h-6zM10 6l3-3', () => {
    const ids = withTwins([...sel]); if (ids.length === cur.mesh.F.length) return toast('That is the whole object already.'); const from = cur, name = uniq(cur.name), rest = new Set(ids);
    act(() => { const part = M.remove(from.mesh, 'face', [...from.mesh.F.keys()].filter(i => !rest.has(i))).m, o = like(from, recentre(make(part, name, from.pos, from.rot, from.level))); from.mesh = M.remove(from.mesh, 'face', ids).m; objs.push(o); sel = new Set(); });
    toast(`${name} is now its own object.`);
  }],
  oedit: ['Edit', 'M4 20l4-1L19 8l-3-3L5 16zM14 7l3 3', () => enter()],
  odup: ['Duplicate', 'M8 8h12v12H8zM16 8V4H4v12h4', () => act(() => { const l = chosen(), dx = bounds(l.flatMap(o => o.mesh.V.map(p => toWorld(o, p)))), w = (dx.up[0] - dx.lo[0]) * 1.1 || 1, out = []; for (const o of l) { const c = { ...o, id: newId(), name: uniq(o.name), pos: add(o.pos, [w, 0, 0]), hidden: false }; objs.push(c); out.push(c.id); } picks = out; })],
  ojoin: ['Join', 'M3 8h9v9H3zM12 6h9v9h-9M12 8v7', () => { const n = picks.length, a = cur; act(() => { for (const o of chosen()) if (o !== a) { a.mesh = M.join(a.mesh, { ...o.mesh, V: o.mesh.V.map(p => toLocal(a, toWorld(o, p))) }).m; a.level = Math.max(a.level, o.level); } objs = objs.filter(o => o === a || !picks.includes(o.id)); picks = [a.id]; }); toast(`Joined ${n} objects into ${a.name}.`); }],
  osplit: ['Split parts', 'M3 6h7v12H3zM14 6h7v12h-7', () => {
    const jobs = chosen().map(o => [o, M.islands(o.mesh, [...o.mesh.V.keys()], M.topo(o.mesh).E.keys())]).filter(j => j[1].length > 1); if (!jobs.length) return toast('This is already one connected part.'); let n = 0;
    act(() => { const out = []; for (const [o, g] of jobs) { const base = o.name; objs = objs.filter(x => x !== o); for (const l of g) { const s = new Set(l), p = like(o, recentre(make(M.remove(o.mesh, 'vertex', o.mesh.V.flatMap((_, i) => s.has(i) ? [] : [i])).m, uniq(base), o.pos, o.rot, o.level))); objs.push(p); out.push(p.id); n++; } } picks = out; });
    toast(`Split into ${n} objects.`);
  }],
  ofloor: ['To floor', 'M3 20h18M12 4v11M8 11l4 4 4-4', () => { const rest = objs.filter(o => !picks.includes(o.id) && !o.hidden), low = o => { const d = views.get(o.id).data, r = o.rot; let y = Infinity; for (let i = 0; i < d.length; i += 6) y = Math.min(y, r[3] * d[i] + r[4] * d[i + 1] + r[5] * d[i + 2] + o.pos[1]); return y; }, y = rest.length ? Math.min(...rest.map(low)) : 0; act(() => { for (const o of chosen()) { const l = low(o); if (Number.isFinite(l) && Number.isFinite(y)) o.pos = add(o.pos, [0, y - l, 0]); } }); }],
  oreset: ['Straighten', 'M12 3v18M5 21h14M8 7l4-4 4 4', () => act(() => { for (const o of chosen()) { const c = bounds(o.mesh.V).mid, p = toWorld(o, c); o.rot = I3; o.pos = sub(p, c); } })],
  ohide: ['Hide', 'M3 12s4-6 9-6 9 6 9 6-4 6-9 6-9-6-9-6zM4 20 20 4', () => { for (const o of chosen()) o.hidden = true; choose([]); rebuild(); draft(); toast('Hidden. Tap the object list to bring it back.'); }],
  obake: ['Make real', 'M12 3l8 4.500v9L12 21l-8-4.500v-9zM8.500 12l2.500 2.500 4.500-5', () => {
    const l = chosen(), total = l.reduce((a, o) => a + (views.get(o.id)?.nF || 0), 0); if (l.every(o => !o.shown)) return toast('Smoothing is at 0, so there is nothing to make real.');
    if (total > 8000) return toast('That would be too many faces to edit. Lower the smoothness first.');
    act(() => { for (const o of l) { if (!o.shown) continue; o.mesh = o.kind === 'hex' ? M.hexMesh(o.mesh, o.shown, o.from, o.even, evenHit(o)) : M.subdivided(o.mesh, o.shown); o.level = o.kind === 'hex' ? 1 : 0; o.from = 'faces'; } }); toast('Every face you see is now a real face you can edit.');
  }],
  odel: ['Delete', 'M5 7h14M10 4h4M7 7l1 13h8l1-13M10.500 11v5M13.500 11v5', () => act(() => { objs = objs.filter(o => !picks.includes(o.id)); picks = []; })],
  oall: ['All', 'M4 4h16v16H4zM8 12l3 3 5-6', () => choose(objs.filter(o => !o.hidden).map(o => o.id))],
  add: ['Add', 'M12 5v14M5 12h14', () => { endOp(); $('addnote').textContent = editing ? `It becomes part of ${cur.name}, already selected so you can place it.` : 'It arrives as its own object, already selected so you can place it.'; $('dadd').showModal(); }],
  all: ['All', 'M4 4h16v16H4zM8 12l3 3 5-6', () => pickIds([...(mode === 'vertex' ? cur.mesh.V.keys() : mode === 'face' ? cur.mesh.F.keys() : M.topo(cur.mesh).E.keys())])],
  invert: ['Invert', 'M4 4h16v16H4zM4 20 20 4M14 16h4', () => { const all = mode === 'vertex' ? [...mesh.V.keys()] : mode === 'face' ? [...mesh.F.keys()] : [...M.topo(cur.mesh).E.keys()]; pickIds(all.filter(i => !sel.has(i))); }],
  loop: ['Loop', 'M12 5c5 0 9 3 9 7s-4 7-9 7-9-3-9-7 4-7 9-7z', () => pickIds([...sel].flatMap(k => M.edgeLoop(cur.mesh, k)))],
  ring: ['Ring', 'M5 5v14M10 7v10M15 7v10M20 5v14', () => pickIds([...sel].flatMap(k => [...M.ring(cur.mesh, k).edges.keys()]))],
  grow: ['Grow', 'M9 9h6v6H9zM12 6V2M12 22v-4M6 12H2M22 12h-4', () => { const s = new Set(V_(cur.mesh, mode, sel)), t = M.topo(cur.mesh); if (mode === 'face') pickIds(cur.mesh.F.flatMap((f, i) => f.some(v => s.has(v)) ? [i] : [])); else { const es = [...t.E.values()].filter(e => s.has(e.a) || s.has(e.b)); pickIds(mode === 'edge' ? es.map(e => e.k) : es.flatMap(e => [e.a, e.b])); } }],
  linked: ['Whole part', 'M9 15l6-6M10 6l2-2a4 4 0 0 1 6 6l-2 2M14 18l-2 2a4 4 0 0 1-6-6l2-2', () => { const g = M.islands(cur.mesh, [...mesh.V.keys()], M.topo(cur.mesh).E.keys()), s = new Set(V_(cur.mesh, mode, sel)), v = new Set(g.filter(l => l.some(x => s.has(x))).flat()); pickIds(mode === 'vertex' ? [...v] : mode === 'face' ? cur.mesh.F.flatMap((f, i) => v.has(f[0]) ? [i] : []) : [...M.topo(cur.mesh).E.values()].filter(e => v.has(e.a)).map(e => e.k)); }]
};
function keepIds(m, ids) { return { m, mode, ids }; }
function rim(m, md, ids) { if (md === 'edge') return ids; const s = new Set(ids), t = M.topo(m); return M.convert(m, 'face', ids, 'edge').filter(k => t.E.get(k).f.filter(f => s.has(f)).length === 1); }
function pickIds(l) { endOp(); sel = new Set(withTwins(l)); picked(); }
const SETS = {
  scene: ['add', 'oall'],
  one: ['oedit', 'add', 'odup', 'odel', 'obake', 'osplit', 'ofloor', 'oreset', 'ohide', 'oall'],
  many: ['ojoin', 'add', 'odup', 'odel', 'obake', 'ofloor', 'oreset', 'ohide', 'oedit', 'oall'],
  none: ['add', 'all', 'refine', 'flip'],
  vertex: ['connect', 'merge', 'crease', 'fill', 'smooth', 'flatten', 'dissolve', 'del', 'grow', 'linked', 'invert', 'add'],
  edge: ['bevel', 'cut', 'crease', 'loop', 'ring', 'extrude', 'bridge', 'fill', 'dissolve', 'merge', 'smooth', 'del', 'grow', 'linked', 'invert', 'add'],
  face: ['extrude', 'inset', 'split', 'bridge', 'crease', 'duplicate', 'separate', 'flatten', 'smooth', 'merge', 'del', 'grow', 'linked', 'invert', 'add']
};
let shownSet = '';
function tools() {
  const k = editing ? (sel.size ? mode : 'none') : picks.length > 1 ? 'many' : picks.length ? 'one' : 'scene'; if (k === shownSet) return; shownSet = k;
  $('tools').innerHTML = SETS[k].map(t => `<button data-t="${t}">${icon(T[t][1])}${T[t][0]}</button>`).join(''); $('tools').scrollLeft = 0;
}
$('tools').onclick = e => { const b = e.target.closest('button'); if (b) T[b.dataset.t][2](); };

// ---------- interface ----------
const press = (b, on) => { b.classList.toggle('on', on); b.setAttribute('aria-pressed', on); };
const levelled = () => editing ? [cur] : picks.length ? chosen() : objs, levelOf = () => { const l = new Set(levelled().map(o => o.level)); return l.size === 1 ? [...l][0] : -1; };
const kindOf = () => { const l = new Set(levelled().map(o => o.kind)); return l.size === 1 ? [...l][0] : ''; };
function ui() {
  $('kind').textContent = { quad: 'Squares', hex: 'Hex' }[kindOf()] || 'Mixed';
  $('modes').hidden = $('sym').hidden = !editing; $('who').hidden = editing; const l = chosen(); $('whoname').textContent = l.length === 1 ? l[0].name : l.length ? l.length + ' selected' : objs.length + (objs.length === 1 ? ' object' : ' objects');
  document.querySelectorAll('#stagemode button').forEach(b => press(b, (b.dataset.s === 'edit') === editing));
  document.querySelectorAll('#modes button').forEach(b => press(b, b.dataset.m === mode)); document.querySelectorAll('#gizmos button').forEach(b => press(b, b.dataset.g === gizmo));
  document.querySelectorAll('#levels button').forEach(b => press(b, levelOf() === +b.dataset.l)); document.querySelectorAll('#finish button').forEach(b => press(b, +b.dataset.f === opt.finish));
  document.querySelectorAll('.switch[data-o]').forEach(b => b.setAttribute('aria-pressed', opt[b.dataset.o])); for (const k of ['sym', 'multi', 'box']) press($(k), opt[k]); bar(); tools();
}
function bar() { $('undo').disabled = hi < 1; $('redo').disabled = hi >= hist.length - 1; $('name').textContent = docName; }
$('levels').insertAdjacentHTML('beforeend', [0, 1, 2, 3, 4].map(l => `<button data-l="${l}" aria-label="Smoothness ${l}">${l}</button>`).join(''));
$('levels').onclick = e => { const l = e.target.dataset.l; if (l === undefined) return; for (const o of levelled()) o.level = +l; rebuild(); ui(); view(); if (levelled().some(o => o.shown < o.level)) toast('There is a lot on screen, so smoothing is held back.'); };
// ---------- squares or hexagons ----------
function setKind(kind, from) {
  const l = levelled(); if (!l.length) return; const pickFrom = o => from || (o.kind === 'hex' ? o.from : M.hexBest(o.mesh)); endOp(); markSel();
  for (const o of l) { if (kind === 'hex') o.from = pickFrom(o); o.kind = kind; if (kind === 'hex' && !o.level) o.level = 2; } rebuild(); commit(); ui(); kindSheet();
}
function kindSheet() {
  const l = levelled(), k = kindOf(), hex = k === 'hex', f = new Set(l.map(o => o.from)), say = from => { const t = l.map(o => M.hexTally(o.mesh, from)), odd = t.reduce((a, x) => a + x.odd, 0), c = t.reduce((a, x) => a + x.cells, 0); return !c ? 'No cells fit' : odd ? `starts with ${odd} odd` : 'starts all hexagons'; };
  document.querySelectorAll('#kinds button').forEach(b => press(b, b.dataset.k === k)); $('hexopts').hidden = !hex; if (!hex) return; const even = l.every(o => o.even); $('even').setAttribute('aria-pressed', even);
  const q = l.filter(o => !o.hidden && views.get(o.id)?.build?.rings.length).map(o => { const v = views.get(o.id); return EVEN.measure(v.build.run(o.mesh.V), v.build.rings); }), top = k => Math.max(...q.map(x => x[k]));
  $('evenness').textContent = even && evening(l) ? 'Working…' : q.length ? `The big cells are about ${top('ratio').toFixed(1)} times the area of the small ones, and ${Math.round(top('skinny') * 100)}% of cells are skinny.` + (even && l.some(o => views.get(o.id)?.build?.thin) ? ' Some parts are thinner than one even cell here, so the plain pattern is kept. A higher smoothness fixes that.' : '') : '';
  document.querySelectorAll('#froms button').forEach(b => { press(b, f.size === 1 && f.has(b.dataset.f)); b.querySelector('small').textContent = say(b.dataset.f); });
}
$('kind').onclick = () => { if (!levelled().length) return toast('Add a shape first.'); kindSheet(); $('dkind').showModal(); };
$('kinds').onclick = e => { const k = e.target.closest('button')?.dataset.k; if (k && k !== kindOf()) setKind(k); };
$('even').onclick = () => { const l = levelled(), on = !l.every(o => o.even); endOp(); markSel(); for (const o of l) o.even = on; rebuild(); commit(); ui(); kindSheet(); };
$('froms').onclick = e => { const f = e.target.closest('button')?.dataset.f; if (f) setKind('hex', f); };
$('stagemode').onclick = e => { const m = e.target.closest('button')?.dataset.s; if (m === 'edit') enter(); else if (m) leave(); };
$('who').onclick = () => { listObjects(); $('dobjs').showModal(); };
$('modes').onclick = e => { const m = e.target.closest('button')?.dataset.m; if (m) setMode(m); };
$('gizmos').onclick = e => { const g = e.target.closest('button')?.dataset.g; if (g) { gizmo = g; ui(); paint(); } };
$('finish').onclick = e => { const f = e.target.dataset.f; if (f) { opt.finish = +f; ui(); paint(); view(); } };
document.querySelectorAll('.switch[data-o]').forEach(b => b.onclick = () => { opt[b.dataset.o] = !opt[b.dataset.o]; if (b.dataset.o === 'wasm') { rebuild(); engine(); } ui(); paint(); view(); });
$('undo').onclick = () => travel(-1); $('redo').onclick = () => travel(1); $('frame').onclick = frame;
$('multi').onclick = () => { opt.multi = !opt.multi; ui(); if (opt.multi) toast('Taps now add to the selection.'); };
$('box').onclick = () => { opt.box = !opt.box; ui(); if (opt.box) toast('Drag a box to select. Two fingers still move the view.'); };
$('sym').onclick = () => {
  endOp(); opt.sym = !opt.sym; ui(); view(); if (!opt.sym) { toast('Mirror is off.'); return overlay(); }
  const miss = mirrors().filter(x => x < 0).length; sel = new Set(withTwins([...sel])); picked();
  toast(miss ? `Mirror is on, but ${miss} points have no match. Copy one side across in View.` : 'Mirror is on. Edits repeat on the other side.', miss ? 4200 : 2600);
};
for (const [b, s] of [['symr', 1], ['syml', -1]]) $(b).onclick = () => { if (!enter()) return $('dview').close(); run('Mirror', [], m => ({ ...M.symmetrize(m, s), mode, ids: [] })); opt.sym = true; ui(); $('dview').close(); };
$('view').onclick = () => { engine(); $('dview').showModal(); };
const engine = () => $('speed').textContent = !M.hasWasm() ? 'WebAssembly is not available here, so JavaScript is doing the smoothing.' : opt.wasm ? 'WebAssembly is doing the smoothing.' : 'JavaScript is doing the smoothing.';
// Average time to re-smooth this model after moving a point, and to rebuild it after a change like Extrude.
$('compare').onclick = () => {
  if (!M.hasWasm()) return engine(); if (!objs.length) return $('speed').textContent = 'Add a shape to measure.'; const b = $('compare'); b.disabled = true; $('speed').textContent = 'Measuring…';
  setTimeout(() => {
    const time = f => { f(); const t = performance.now(); let n = 0, e; do { f(); n++; } while ((e = performance.now() - t) < 250); return e / n; }, o = cur || objs[0], L = o.shown; if (o.kind === 'hex') { b.disabled = false; return $('speed').textContent = `Hexagon smoothing always runs in JavaScript. Select an object smoothed as squares to compare.`; }
    try {
      const [js, wa] = [false, true].map(w => { let s; const build = time(() => s = M.surface(o.mesh, L, w)), move = time(() => s.update(o.mesh.V)); return { build, move }; }), f = x => x < 10 ? x.toFixed(2) : x.toFixed(0);
      $('speed').textContent = `On ${o.name}, at ${views.get(o.id).nF.toLocaleString()} smooth faces, dragging takes ${f(js.move)} ms in JavaScript and ${f(wa.move)} ms in WebAssembly (${(js.move / wa.move).toFixed(1)}× as fast). Rebuilding takes ${f(js.build)} ms and ${f(wa.build)} ms (${(js.build / wa.build).toFixed(1)}×).`;
    } finally { rebuild(); b.disabled = false; } // measuring replaced the live surface
  }, 60);
};
document.querySelectorAll('dialog').forEach(d => d.addEventListener('click', e => { if (e.target === d || e.target.closest('[data-close]')) d.close(); }));
addEventListener('keydown', e => {
  if (e.target.matches('input') || document.querySelector('dialog[open]')) return; const k = e.key.toLowerCase();
  if ((e.ctrlKey || e.metaKey) && k === 'z') { e.preventDefault(); return travel(e.shiftKey ? 1 : -1); } if (e.ctrlKey || e.metaKey) return;
  if (k === 'tab') { e.preventDefault(); return editing ? leave() : enter(); }
  if (!editing) { if ('123es'.includes(k) && k !== 's' || 'ib'.includes(k)) return; if (k === 'a') return T.oall[2](); if (k === 'd' && picks.length) return T.odup[2](); if ((k === 'delete' || k === 'x') && picks.length) return T.odel[2](); if (k === 'escape') return choose([]); }
  if ('123'.includes(k)) setMode(['vertex', 'edge', 'face'][k - 1]);
  else if ('gwr'.includes(k)) { gizmo = { g: 'move', w: 'move', r: 'rotate' }[k]; ui(); paint(); } else if (k === 's') { gizmo = 'scale'; ui(); paint(); }
  else if (k === 'e' && sel.size && mode !== 'vertex') T.extrude[2](); else if (k === 'i' && sel.size && mode === 'face') T.inset[2](); else if (k === 'b' && sel.size && mode === 'edge') T.bevel[2]();
  else if ((k === 'delete' || k === 'x') && sel.size) T.del[2](); else if (k === 'a') T.all[2](); else if (k === 'f') frame(); else if (k === 'escape') { if (op) endOp(); else pickIds([]); }
});

// ---------- models ----------
const HEX = new Set(['soccer', 'hexring', 'honeycomb']), STARTS = { soccer: 'Soccer ball', hexring: 'Hex ring', honeycomb: 'Honeycomb', cube: 'Cube', ball: 'Ball', cylinder: 'Cylinder', plane: 'Sheet', torus: 'Ring', mug: 'Mug', jack: 'Jack', rocket: 'Rocket' };
const store = { get(k) { try { return JSON.parse(localStorage.getItem(k)); } catch { return null; } }, set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); return true; } catch { return false; } } };
let dt, vt; const packScene = () => ({ objects: objs.map(o => ({ n: o.name, p: o.pos, r: o.rot, l: o.level, h: o.hidden, t: o.kind, s: o.from, e: o.even, ...M.pack(o.mesh) })) });
// Models saved before objects existed hold one bare mesh.
function readScene(d, name, level = 3) {
  const nums = (a, n) => Array.isArray(a) && a.length === n && a.every(Number.isFinite);
  if (!d.objects) return [make(M.unpack(d), name, [0, 0, 0], I3, level)];
  return d.objects.map(o => ({ ...make(M.unpack(o), String(o.n || 'Object'), nums(o.p, 3) ? o.p : [0, 0, 0], nums(o.r, 9) ? tidy(o.r) : I3, [0, 1, 2, 3, 4].includes(o.l) ? o.l : 3), hidden: !!o.h, kind: o.t === 'hex' ? 'hex' : 'quad', from: o.s === 'points' ? 'points' : 'faces', even: o.e !== false }));
}
const snapshot = () => ({ m: packScene(), edit: editing ? objs.indexOf(cur) : -1, at: picks.map(i => objs.indexOf(byId(i))), id: docId, name: docName, saved, cam, opt: { ...opt, multi: false, box: false } });
function draft() { clearTimeout(dt); dt = setTimeout(() => store.set('subd-draft', snapshot()), 400); }
function view() { clearTimeout(vt); vt = setTimeout(() => store.set('subd-draft', snapshot()), 900); }
addEventListener('pagehide', () => store.set('subd-draft', snapshot())); document.addEventListener('visibilitychange', () => { if (document.hidden) store.set('subd-draft', snapshot()); });
function open(list, name, id = null, isSaved = false) { endOp(); editing = false; parked = null; objs = list; picks = objs.length === 1 ? [objs[0].id] : []; cur = byId(picks[0]) || null; sel = new Set(); docId = id; docName = name; hist = []; hi = -1; rebuild(); commit(); saved = isSaved; ui(); frame(); }
// Replacing unsaved work asks once, inside the page.
let sure = null; function careful(b, go) { if (saved || hist.length < 2 || sure === b) { sure = null; $('dmodels').close(); go(); } else { sure = b; toast2('Unsaved changes will be lost. Tap again to continue, or save first.'); } }
const toast2 = s => $('where').textContent = s;
let db = null; const uid = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
const whereText = () => db ? 'Saved models are kept with this page, so they open on any device you use.' : 'Saved models stay on this device.';
if (self.claude?.use) claude.use('db').then(d => { db = d; if ($('dmodels').open) list(); }).catch(() => {});
async function all() {
  const out = Object.entries(store.get('subd-models') || {}).map(([id, d]) => ({ id, ...d, local: true }));
  if (db) { const s = await Promise.race([db.collection('models').get(), new Promise((_, n) => setTimeout(() => n(new Error('slow')), 10000))]); for (const d of s.docs) { const x = d.data(), i = out.findIndex(o => o.id === d.id); if (i >= 0) out.splice(i, 1); out.push({ id: d.id, ...x }); } }
  return out.sort((a, b) => b.updated - a.updated);
}
async function list() {
  toast2(whereText()); let items; try { items = await all(); } catch { toast2('Your saved models could not be loaded. Close this and try again.'); items = Object.entries(store.get('subd-models') || {}).map(([id, d]) => ({ id, ...d, local: true })); }
  $('saved').replaceChildren(...items.map(o => {
    const w = document.createElement('div'), b = document.createElement('button'), x = document.createElement('button'), i = document.createElement('img'); w.className = 'item'; i.alt = '';
    if (typeof o.thumb === 'string' && o.thumb.startsWith('data:image/')) i.src = o.thumb; b.append(i, String(o.name)); if (o.id === docId) b.setAttribute('aria-current', 'true');
    b.onclick = () => careful(o.id, () => { const m = attempt(() => readScene(JSON.parse(o.data), String(o.name))); if (m) open(m, String(o.name), o.id, true); });
    x.className = 'del'; x.setAttribute('aria-label', 'Delete ' + o.name); x.innerHTML = icon('M6 6l12 12M18 6 6 18');
    x.onclick = async () => { if (sure !== x) { sure = x; return toast2(`Tap the cross again to delete “${o.name}” for good.`); } sure = null; try { if (!o.local) await db.doc('models/' + o.id).delete(); const l = store.get('subd-models') || {}; delete l[o.id]; store.set('subd-models', l); if (docId === o.id) { docId = null; saved = false; } list(); } catch { toast2('That model could not be deleted.'); } };
    w.append(b, x); return w;
  }));
}
function thumb() { draw(true); const s = Math.min(glc.width, glc.height), c = document.createElement('canvas'); c.width = c.height = 144; const x = c.getContext('2d'); x.fillStyle = '#83b9b6'; x.fillRect(0, 0, 144, 144); x.drawImage(glc, (glc.width - s) / 2, (glc.height - s) / 2, s, s, 0, 0, 144, 144); draw(); return c.toDataURL('image/jpeg', .8); }
let busy = false;
async function save(copy) {
  if (busy) return; busy = true; const id = copy || !docId ? uid() : docId, name = $('fname').value.trim() || 'Untitled', at = hist[hi], d = { name, data: JSON.stringify(packScene()), thumb: thumb(), updated: Date.now() };
  toast2('Saving…'); let ok = false, note = '';
  if (db) try { await db.doc('models/' + id).set(d); ok = true; } catch { note = ' It is on this device only, because the online save failed.'; }
  if (!ok) { const l = store.get('subd-models') || {}; l[id] = d; ok = store.set('subd-models', l); }
  busy = false; if (ok) { docId = id; docName = name; if (hist[hi] === at) saved = true; draft(); bar(); await list(); toast2(`Saved “${name}”.` + note); } else toast2('This could not be saved. Your work is still open, so keep this page open and try again.');
}
$('menu').onclick = () => { endOp(); sure = null; $('fname').value = docName; $('dmodels').showModal(); list(); };
$('save').onclick = () => save(false); $('savecopy').onclick = () => save(true);
const born = (k, o) => HEX.has(k) ? Object.assign(o, { kind: 'hex' }) : o;
const shapes = f => Object.entries(STARTS).map(([k, n]) => { const b = document.createElement('button'); b.textContent = n; b.onclick = () => f(k, n); return b; });
$('starts').append(...shapes((k, n) => careful(k, () => open([born(k, make(M.shapes[k](), n))], n))));
$('adds').append(...shapes((k, n) => {
  $('dadd').close(); const s = M.shapes[k](), b = bounds(s.V), size = .5;
  if (editing) { sel.clear(); const t = toLocal(cur, cam.target); if (opt.sym) t[0] = 0; run('Add', [], m => { s.V = s.V.map(p => add(mul(sub(p, [0, b.mid[1], 0]), size), t)); return M.join(m, s); }); }
  else { const first = !objs.length; act(() => { const o = born(k, make({ ...s, V: s.V.map(p => mul(sub(p, [0, b.mid[1], 0]), size)) }, uniq(n), [cam.target[0], 0, cam.target[2]])), l = o.kind === 'hex' ? M.hexMesh(o.mesh, 3, 'faces') : M.subdivided(o.mesh, 3); o.pos[1] = (first ? 0 : floorY) - bounds(l.V).lo[1];
    const box = q => bounds(q.mesh.V.map(p => toWorld(q, p))), others = objs.filter(q => !q.hidden && q.mesh.V.length).map(box), me = box(o), hits = others.filter(q => [0, 1, 2].every(i => q.lo[i] < me.up[i] && q.up[i] > me.lo[i])); // not inside something else
    if (hits.length) o.pos[0] += Math.max(...others.map(q => q.up[0])) + .15 - me.lo[0];
    objs.push(o); picks = [o.id]; }); const p = project(cur.pos); if (first || p[0] < 70 || p[0] > W - 70 || p[1] < 60 || p[1] > H - 60) { picks = []; frame(); picks = [cur.id]; } }
  toast('Drag the arrows to place it.');
}));

document.querySelectorAll('#dmodels .wide').forEach(b => b.addEventListener('click', () => sure = null));
['save', 'savecopy'].forEach(i => $(i).addEventListener('click', () => $('where').scrollIntoView({ block: 'nearest' })));

// ---------- start ----------
const ro = new ResizeObserver(() => { W = stage.clientWidth || 1; H = stage.clientHeight || 1; dpr = Math.min(3, devicePixelRatio || 1); for (const c of [glc, over]) { c.width = Math.round(W * dpr); c.height = Math.round(H * dpr); } draw(); });
function start(kept) {
  if (gl) setup(); const d = kept?.m ? kept : store.get('subd-draft'); let fresh = true;
  if (d?.m) try {
    objs = readScene(d.m, String(d.name), d.opt?.level); docId = d.id; docName = d.name; for (const k in opt) if (d.opt && k in d.opt) opt[k] = d.opt[k]; Object.assign(cam, d.cam); fresh = false;
    const old = !d.m.objects, e = old ? 0 : d.edit; picks = (old ? [0] : d.at || []).map(i => objs[i]?.id).filter(Boolean); if (objs[e]) { editing = true; picks = [objs[e].id]; } // an older draft was being edited, so carry on there
  } catch { fresh = true; }
  if (fresh) { objs = [make(M.shapes.mug(), 'Mug')]; picks = [objs[0].id]; docId = null; docName = 'Mug'; editing = false; }
  cur = byId(picks.at(-1)) || null; theme(); rebuild(); commit(); saved = !fresh && !!d.saved;
  ui(); ro.observe(stage);
  M.loadWasm(SUBD_WASM).then(() => { if (opt.wasm) rebuild(); }, () => {}); // JavaScript carries on if this browser refuses it
}
new MutationObserver(theme).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] }); matchMedia('(prefers-color-scheme:dark)').addEventListener('change', theme);
glc.addEventListener('webglcontextlost', e => e.preventDefault()); glc.addEventListener('webglcontextrestored', () => { setup(); ready = false; rebuild(); });
const hot = self.claude?.hot; hot?.snapshot?.(snapshot); hot?.ready ? hot.ready(start) : start(hot?.data);
self.subdTest = { get s() { return { mesh: cur?.mesh, objs, picks, editing, mode, sel: [...sel], opt, cam, hits, hi, n: hist.length, engine: fast() ? 'wasm' : 'js', busy: evening(objs), views, surf }; }, project: p => { camera(); return project(p); } };
}
