// Evens out hexagon cells. The plain pattern from hex.js follows the cage, so stretched cage faces give stretched cells.
// This takes its triangle mesh and slides the points along the smooth surface towards equal, round spacing, adding or
// removing a point only where the surface is too big or too small for the ones it has. Swapping points and triangles then
// gives cells of similar size. Each point added or removed costs a few odd cells, so the limits below are deliberately loose.
const EVEN = (() => {
const nx = h => h % 3 === 2 ? h - 2 : h + 1, pv = h => h % 3 === 0 ? h + 2 : h - 1;

// ref: the smooth surface as fine triangles {P, tv, te, E0, E1, T0, T1, line(e), pin(v)}. start: the pattern, whose points are
// the first points of ref. A generator, so the page can spread the work over several frames. Returns cells with every
// corner written as a triangle of ref and three weights.
function* remesh(ref, start, goal, opts = {}) {
  const { long = 1.5, short = .62, rounds = 10, finish = 30, spring = 0, rest = 1.1, slack = .25, tight: least = 1 } = opts, R = ref.P, RT = ref.tv, nRT = RT.length / 3;
  // ---- the surface being walked on
  const RN = new Float64Array(3 * nRT); let area = 0;
  for (let t = 0; t < nRT; t++) {
    const a = 3 * RT[3 * t], b = 3 * RT[3 * t + 1], c = 3 * RT[3 * t + 2], ax = R[b] - R[a], ay = R[b + 1] - R[a + 1], az = R[b + 2] - R[a + 2], bx = R[c] - R[a], by = R[c + 1] - R[a + 1], bz = R[c + 2] - R[a + 2];
    const x = ay * bz - az * by, y = az * bx - ax * bz, z = ax * by - ay * bx, l = Math.hypot(x, y, z); area += l / 2; const k = l || 1; RN[3 * t] = x / k; RN[3 * t + 1] = y / k; RN[3 * t + 2] = z / k;
  }
  const L = Math.sqrt(area / goal * 2 / Math.sqrt(3)), hi = (long * L) ** 2, lo = (short * L) ** 2;
  // Wanted cell width at each surface triangle, as a share of L. Normally 1 everywhere. With least below 1 it shrinks where
  // the surface curves within a cell's width, such as a thin handle, and grows back gradually around it.
  const S = new Float64Array(nRT).fill(1); if (least < 1) {
    const mid = (t, j) => (R[3 * RT[3 * t] + j] + R[3 * RT[3 * t + 1] + j] + R[3 * RT[3 * t + 2] + j]) / 3, gap = new Float64Array(ref.E0.length);
    for (let e = 0; e < gap.length; e++) { const s = ref.T0[e], t = ref.T1[e]; if (t < 0) continue; const d = gap[e] = Math.hypot(mid(s, 0) - mid(t, 0), mid(s, 1) - mid(t, 1), mid(s, 2) - mid(t, 2)) || 1e-9, bend = Math.acos(Math.max(-1, Math.min(1, RN[3 * s] * RN[3 * t] + RN[3 * s + 1] * RN[3 * t + 1] + RN[3 * s + 2] * RN[3 * t + 2]))); const k = Math.max(least, Math.min(1, .8 * d / (bend || 1e-9) / L)); if (!ref.line(e)) { S[s] = Math.min(S[s], k); S[t] = Math.min(S[t], k); } }
    for (let n = 0, moved = true; moved && n < 40; n++) { moved = false; for (let e = 0; e < gap.length; e++) { const s = ref.T0[e], t = ref.T1[e]; if (t < 0) continue; const g = .25 * gap[e] / L; if (S[s] > S[t] + g) { S[s] = S[t] + g; moved = true; } else if (S[t] > S[s] + g) { S[t] = S[s] + g; moved = true; } } }
  }
  const size2 = (a, b) => least < 1 ? ((S[at[a]] + S[at[b]]) / 2) ** 2 : 1;
  const other = (e, t) => ref.T0[e] === t ? ref.T1[e] : ref.T0[e];
  const w = [0, 0, 0], best = [0, 0, 0]; let bestT = 0;
  function dist(t, x, y, z) { // squared distance to a surface triangle; leaves the weights of the nearest point in w
    const a = 3 * RT[3 * t], b = 3 * RT[3 * t + 1], c = 3 * RT[3 * t + 2];
    const abx = R[b] - R[a], aby = R[b + 1] - R[a + 1], abz = R[b + 2] - R[a + 2], acx = R[c] - R[a], acy = R[c + 1] - R[a + 1], acz = R[c + 2] - R[a + 2], px = x - R[a], py = y - R[a + 1], pz = z - R[a + 2];
    const d1 = abx * px + aby * py + abz * pz, d2 = acx * px + acy * py + acz * pz, aa = abx * abx + aby * aby + abz * abz, ab = abx * acx + aby * acy + abz * acz, cc = acx * acx + acy * acy + acz * acz, det = aa * cc - ab * ab || 1e-30;
    let v = (cc * d1 - ab * d2) / det, u = (aa * d2 - ab * d1) / det;
    if (v < 0 || u < 0 || v + u > 1) { // nearest point is on a side
      let m = Infinity, bv = 0, bu = 0; const tryIt = (v, u) => { const dx = px - v * abx - u * acx, dy = py - v * aby - u * acy, dz = pz - v * abz - u * acz, d = dx * dx + dy * dy + dz * dz; if (d < m) { m = d; bv = v; bu = u; } }, clamp = k => k < 0 ? 0 : k > 1 ? 1 : k;
      tryIt(clamp(d1 / (aa || 1)), 0); tryIt(0, clamp(d2 / (cc || 1))); const s = clamp((d2 - d1 + aa - ab) / (aa - 2 * ab + cc || 1)); tryIt(1 - s, s); v = bv; u = bu;
    }
    w[0] = 1 - v - u; w[1] = v; w[2] = u; const dx = px - v * abx - u * acx, dy = py - v * aby - u * acy, dz = pz - v * abz - u * acz; return dx * dx + dy * dy + dz * dz;
  }
  // Walk downhill from a nearby triangle. Staying on connected triangles keeps the two sides of a thin wall apart.
  function settle(t, x, y, z) {
    let d = dist(t, x, y, z); best[0] = w[0]; best[1] = w[1]; best[2] = w[2]; bestT = t;
    for (let n = 0; n < 60; n++) {
      let go = -1; const from = bestT;
      for (let i = 0; i < 3; i++) { const e = ref.te[3 * from + i], o = other(e, from); if (o < 0) continue;
        const q = dist(o, x, y, z); if (q < d - 1e-15) { d = q; go = o; best[0] = w[0]; best[1] = w[1]; best[2] = w[2]; }
        if (best[(i + 2) % 3] < .02 || go >= 0) for (let j = 0; j < 3; j++) { const f = ref.te[3 * o + j]; if (f === e) continue; const p = other(f, o); if (p < 0 || p === from) continue; const q2 = dist(p, x, y, z); if (q2 < d - 1e-15) { d = q2; go = p; best[0] = w[0]; best[1] = w[1]; best[2] = w[2]; } } }
      if (go < 0) break; bestT = go;
    }
  }
  // ---- the moving mesh: a corner table. Side h of triangle t runs from tv[h] to tv[next h]; tw[h] is the same side next door.
  const cap = Math.max(start.nT * 3, goal * 6) + 200, capV = Math.max(start.nV * 3, goal * 3) + 200;
  const tv = new Int32Array(3 * cap).fill(-1), tw = new Int32Array(3 * cap).fill(-1), line = new Uint8Array(3 * cap), P = new Float64Array(3 * capV), at = new Int32Array(capV).fill(-1), on = new Int32Array(capV).fill(-1), vh = new Int32Array(capV).fill(-1), val = new Int32Array(capV), kind = new Uint8Array(capV); // kind 0 free, 1 on a crease or border, 2 fixed
  let nT = start.nT, nV = start.nV; tv.set(start.tv);
  { const seen = new Int32Array(start.nE).fill(-1), rough = new Uint8Array(start.nE);
    for (let h = 0; h < 3 * nT; h++) { const e = start.te[h]; if (seen[e] < 0) seen[e] = h; else if (tw[seen[e]] < 0) { tw[h] = seen[e]; tw[seen[e]] = h; } else return null; vh[tv[h]] = h; }
    const n = new Int32Array(nV); for (let e = 0; e < start.nE; e++) { val[start.E0[e]]++; val[start.E1[e]]++; if (start.line(e)) { n[start.E0[e]]++; n[start.E1[e]]++; rough[e] = 1; } }
    for (let h = 0; h < 3 * nT; h++) line[h] = rough[start.te[h]];
    for (let v = 0; v < nV; v++) kind[v] = start.pin(v) || n[v] === 1 || n[v] > 2 ? 2 : n[v] ? 1 : 0;
    for (let i = 0; i < 3 * nV; i++) P[i] = R[i];
    for (let h = 0; h < RT.length; h++) if (RT[h] < nV) at[RT[h]] = Math.floor(h / 3);
  }
  const lineAt = new Map(); for (let e = 0; e < ref.E0.length; e++) if (ref.line(e)) for (const v of [ref.E0[e], ref.E1[e]]) lineAt.has(v) ? lineAt.get(v).push(e) : lineAt.set(v, [e]);
  for (let v = 0; v < nV; v++) if (kind[v] === 1) on[v] = lineAt.get(v)?.[0] ?? -1;
  function snapLine(v, x, y, z) { // the same walk, along a crease
    let e = on[v], d = Infinity, bx = 0, by = 0, bz = 0; const look = e => { const a = 3 * ref.E0[e], b = 3 * ref.E1[e], ux = R[b] - R[a], uy = R[b + 1] - R[a + 1], uz = R[b + 2] - R[a + 2]; let t = ((x - R[a]) * ux + (y - R[a + 1]) * uy + (z - R[a + 2]) * uz) / (ux * ux + uy * uy + uz * uz || 1); t = t < 0 ? 0 : t > 1 ? 1 : t; const qx = R[a] + t * ux, qy = R[a + 1] + t * uy, qz = R[a + 2] + t * uz, q = (x - qx) ** 2 + (y - qy) ** 2 + (z - qz) ** 2; if (q < d - 1e-15) { d = q; bx = qx; by = qy; bz = qz; return true; } return false; };
    look(e); for (let n = 0, moved = true; moved && n < 60; n++) { moved = false; for (const u of [ref.E0[e], ref.E1[e]]) { const l = lineAt.get(u); if (l.length !== 2) continue; const o = l[0] === e ? l[1] : l[0]; if (look(o)) { e = o; moved = true; break; } } }
    on[v] = e; at[v] = ref.T0[e]; P[3 * v] = bx; P[3 * v + 1] = by; P[3 * v + 2] = bz;
  }
  function put(v, x, y, z) {
    if (kind[v] === 2) return; if (kind[v] === 1) return on[v] >= 0 ? snapLine(v, x, y, z) : undefined;
    settle(at[v], x, y, z); const a = 3 * RT[3 * bestT], b = 3 * RT[3 * bestT + 1], c = 3 * RT[3 * bestT + 2]; at[v] = bestT;
    for (let i = 0; i < 3; i++) P[3 * v + i] = best[0] * R[a + i] + best[1] * R[b + i] + best[2] * R[c + i];
  }
  const d2 = (a, b) => (P[3 * a] - P[3 * b]) ** 2 + (P[3 * a + 1] - P[3 * b + 1]) ** 2 + (P[3 * a + 2] - P[3 * b + 2]) ** 2;
  const out = new Int32Array(256); let nOut = 0, last = -1; // sides leaving a vertex; last: the extra neighbour on an open border
  function around(v) { nOut = 0; last = -1; const h0 = vh[v]; let h = h0; do { out[nOut++] = h; const p = pv(h); h = tw[p]; if (h < 0) { last = tv[p]; break; } } while (h !== h0 && nOut < 250); if (h < 0) { h = h0; while (tw[h] >= 0) { h = nx(tw[h]); if (nOut >= 250) break; out[nOut++] = h; } } }
  const pair = (a, b) => { if (a >= 0) tw[a] = b; if (b >= 0) tw[b] = a; };
  function split(h) {
    if (nT + 2 >= cap || nV + 1 >= capV) return; const a = tv[h], b = tv[nx(h)], c = tv[pv(h)], g = tw[h], m = nV++, hn = nx(h), n = 3 * nT++, f = line[h];
    kind[m] = f ? 1 : 0; at[m] = at[a]; on[m] = f ? (kind[a] === 1 ? on[a] : kind[b] === 1 ? on[b] : lineBetween(a, b)) : -1; if (f && on[m] < 0) kind[m] = 2;
    const x = (P[3 * a] + P[3 * b]) / 2, y = (P[3 * a + 1] + P[3 * b + 1]) / 2, z = (P[3 * a + 2] + P[3 * b + 2]) / 2; P[3 * m] = x; P[3 * m + 1] = y; P[3 * m + 2] = z;
    tv[n] = m; tv[n + 1] = b; tv[n + 2] = c; line[n + 1] = line[hn]; line[n] = f; line[n + 2] = 0; pair(n + 1, tw[hn]); tv[hn] = m; line[hn] = 0; pair(hn, n + 2);
    val[m] = 3; val[c]++; vh[m] = n; vh[b] = n + 1; vh[a] = h; vh[c] = pv(h);
    if (g >= 0) { const d = tv[pv(g)], gn = nx(g), k = 3 * nT++; tv[k] = m; tv[k + 1] = a; tv[k + 2] = d; line[k] = f; line[k + 1] = line[gn]; line[k + 2] = 0; pair(k + 1, tw[gn]); tv[gn] = m; line[gn] = 0; pair(gn, k + 2); pair(h, k); pair(n, g); val[m]++; val[d]++; vh[d] = pv(g); }
    else { tw[h] = -1; tw[n] = -1; }
    put(m, x, y, z);
  }
  // Between two fixed corners there is no moving point to copy from, so search the crease lines leaving one of them.
  function lineBetween(a, b) { let r = -1, d = Infinity; const x = (P[3 * a] + P[3 * b]) / 2, y = (P[3 * a + 1] + P[3 * b + 1]) / 2, z = (P[3 * a + 2] + P[3 * b + 2]) / 2; for (const v of [a, b]) if (v < ref.nV0) for (const e of lineAt.get(v) || []) { const p = 3 * ref.E0[e], q = 3 * ref.E1[e], k = ((R[p] + R[q]) / 2 - x) ** 2 + ((R[p + 1] + R[q + 1]) / 2 - y) ** 2 + ((R[p + 2] + R[q + 2]) / 2 - z) ** 2; if (k < d) { d = k; r = e; } } return r; }
  const N = [0, 0, 0], face = (a, b, c) => { const ax = P[3 * b] - P[3 * a], ay = P[3 * b + 1] - P[3 * a + 1], az = P[3 * b + 2] - P[3 * a + 2], bx = P[3 * c] - P[3 * a], by = P[3 * c + 1] - P[3 * a + 1], bz = P[3 * c + 2] - P[3 * a + 2]; N[0] = ay * bz - az * by; N[1] = az * bx - ax * bz; N[2] = ax * by - ay * bx; return Math.hypot(N[0], N[1], N[2]); };
  const faces = (a, b, c, t) => { const l = face(a, b, c); return l > 1e-12 && (N[0] * RN[3 * t] + N[1] * RN[3 * t + 1] + N[2] * RN[3 * t + 2]) / l > .3; }; // still facing the way the surface does
  const mark = new Int32Array(capV).fill(-1);
  function collapse(h) { // merge tv[h] into the far end
    const a = tv[h], b = tv[nx(h)], g = tw[h]; if (kind[a] === 2 || kind[a] === 1 && !line[h]) return false;
    const c = tv[pv(h)], d = g >= 0 ? tv[pv(g)] : -1; if (val[c] < 5 || d >= 0 && val[d] < 5 || val[a] + val[b] - (d >= 0 ? 4 : 3) > 8 || c === d) return false;
    around(b); for (let i = 0; i < nOut; i++) mark[tv[nx(out[i])]] = a; if (last >= 0) mark[last] = a;
    around(a); let shared = last >= 0 && mark[last] === a ? 1 : 0; for (let i = 0; i < nOut; i++) if (mark[tv[nx(out[i])]] === a) shared++; around(b); for (let i = 0; i < nOut; i++) mark[tv[nx(out[i])]] = -1; if (last >= 0) mark[last] = -1;
    if (shared !== (d >= 0 ? 2 : 1)) return false;
    around(a); const t = Math.floor(h / 3), u = g >= 0 ? Math.floor(g / 3) : -1;
    for (let i = 0; i < nOut; i++) { const q = Math.floor(out[i] / 3), x = tv[nx(out[i])], y = tv[pv(out[i])]; if (x !== b && d2(b, x) > hi * size2(b, x)) return false; if (q !== t && q !== u && !faces(b, x, y, at[a])) return false; }
    const p = tw[nx(h)], q = tw[pv(h)], f1 = line[nx(h)] | line[pv(h)]; let r = -1, s = -1, f2 = 0; if (g >= 0) { r = tw[nx(g)]; s = tw[pv(g)]; f2 = line[nx(g)] | line[pv(g)]; }
    if (p < 0 && q < 0 || g >= 0 && r < 0 && s < 0) return false;
    for (let i = 0; i < nOut; i++) tv[out[i]] = b;
    pair(p, q); if (p < 0) tw[q] = -1; if (q < 0) tw[p] = -1; for (const k of [p, q]) if (k >= 0) line[k] = f1; vh[c] = p >= 0 ? p : nx(q); vh[b] = q >= 0 ? q : nx(p); val[c]--;
    if (g >= 0) { pair(r, s); if (r < 0) tw[s] = -1; if (s < 0) tw[r] = -1; for (const k of [r, s]) if (k >= 0) line[k] = f2; vh[d] = r >= 0 ? r : nx(s); val[d]--; for (let i = 0; i < 3; i++) tv[3 * u + i] = -1; }
    for (let i = 0; i < 3; i++) tv[3 * t + i] = -1; val[b] += val[a] - (g >= 0 ? 4 : 3); vh[a] = -1; val[a] = 0; return true;
  }
  const off = v => (val[v] - (tight[v] ? 4 : 6)) ** 2, offBy = (v, k) => (val[v] + k - (tight[v] ? 4 : 6)) ** 2; let tight = new Uint8Array(capV); // tight: on an open border
  function flip(h, free) {
    const g = tw[h]; if (g < 0 || line[h]) return false; const a = tv[h], b = tv[nx(h)], c = tv[pv(h)], d = tv[pv(g)]; if (c === d || val[a] < 4 || val[b] < 4) return false;
    const gain = off(a) + off(b) + off(c) + off(d) - offBy(a, -1) - offBy(b, -1) - offBy(c, 1) - offBy(d, 1); if (gain < 0) return false;
    if (gain === 0) { // no better or worse for the count: flip only if the triangles become clearly rounder
      if (!free) return false; const cos = (o, x, y) => { const p = d2(o, x), q = d2(o, y); return (p + q - d2(x, y)) / (2 * Math.sqrt(p * q) || 1); }; if (Math.acos(Math.max(-1, Math.min(1, cos(c, a, b)))) + Math.acos(Math.max(-1, Math.min(1, cos(d, a, b)))) < Math.PI + slack) return false;
    }
    if (d2(c, d) > hi * 1.7 * size2(c, d) || !faces(c, a, d, at[a]) || !faces(d, b, c, at[b])) return false; around(c); for (let i = 0; i < nOut; i++) if (tv[nx(out[i])] === d) return false; if (last === d) return false;
    const t = 3 * Math.floor(h / 3), u = 3 * Math.floor(g / 3), bc = tw[nx(h)], ca = tw[pv(h)], ad = tw[nx(g)], db = tw[pv(g)], l1 = line[nx(h)], l2 = line[pv(h)], l3 = line[nx(g)], l4 = line[pv(g)];
    tv[t] = c; tv[t + 1] = a; tv[t + 2] = d; tv[u] = d; tv[u + 1] = b; tv[u + 2] = c; line[t] = l2; line[t + 1] = l3; line[t + 2] = 0; line[u] = l4; line[u + 1] = l1; line[u + 2] = 0;
    tw[t] = ca; if (ca >= 0) tw[ca] = t; tw[t + 1] = ad; if (ad >= 0) tw[ad] = t + 1; tw[u] = db; if (db >= 0) tw[db] = u; tw[u + 1] = bc; if (bc >= 0) tw[bc] = u + 1; pair(t + 2, u + 2);
    vh[a] = t + 1; vh[b] = u + 1; vh[c] = t; vh[d] = u; val[a]--; val[b]--; val[c]++; val[d]++; return true;
  }
  const A = new Float64Array(capV);
  function relax(k) {
    A.fill(0, 0, nV); for (let t = 0; t < nT; t++) { const a = tv[3 * t]; if (a < 0) continue; const b = tv[3 * t + 1], c = tv[3 * t + 2], s = face(a, b, c); A[a] += s; A[b] += s; A[c] += s; } if (least < 1) for (let v = 0; v < nV; v++) if (vh[v] >= 0) A[v] /= S[at[v]] ** 4;
    for (let v = 0; v < nV; v++) {
      if (vh[v] < 0 || kind[v] === 2) continue; around(v); let x = 0, y = 0, z = 0, s = 0;
      for (let i = 0; i <= nOut; i++) { const o = i < nOut ? tv[nx(out[i])] : last; if (o < 0) continue; if (kind[v] === 1 && !(i < nOut ? line[out[i]] : 1)) continue; const g = kind[v] === 1 ? 1 : A[o]; x += g * P[3 * o]; y += g * P[3 * o + 1]; z += g * P[3 * o + 2]; s += g; }
      if (!s) continue; let dx = x / s - P[3 * v], dy = y / s - P[3 * v + 1], dz = z / s - P[3 * v + 2];
      if (spring && kind[v] === 0) { // push neighbours towards one common distance, so cells come out round as well as equal
        let fx = 0, fy = 0, fz = 0; for (let i = 0; i <= nOut; i++) { const o = i < nOut ? tv[nx(out[i])] : last; if (o < 0) continue; const ex = P[3 * o] - P[3 * v], ey = P[3 * o + 1] - P[3 * v + 1], ez = P[3 * o + 2] - P[3 * v + 2], l = Math.hypot(ex, ey, ez) || 1, f = 1 - rest * L * (least < 1 ? (S[at[v]] + S[at[o]]) / 2 : 1) / l, g = f < -2 ? -2 : f; fx += g * ex; fy += g * ey; fz += g * ez; }
        const c = nOut + (last >= 0 ? 1 : 0); dx = dx * (1 - spring) + spring * fx * 2.4 / c; dy = dy * (1 - spring) + spring * fy * 2.4 / c; dz = dz * (1 - spring) + spring * fz * 2.4 / c;
      }
      if (kind[v] === 0) { const q = 3 * at[v], n = dx * RN[q] + dy * RN[q + 1] + dz * RN[q + 2]; dx -= n * RN[q]; dy -= n * RN[q + 1]; dz -= n * RN[q + 2]; }
      put(v, P[3 * v] + k * dx, P[3 * v + 1] + k * dy, P[3 * v + 2] + k * dz);
    }
  }
  const rims = () => { tight.fill(0); for (let h = 0; h < 3 * nT; h++) if (tv[h] >= 0 && tw[h] < 0) tight[tv[h]] = tight[tv[nx(h)]] = 1; };
  rims(); for (let i = 0; i < 4; i++) { relax(.6); yield; }
  for (let i = 0; i < rounds; i++) {
    for (let h = 0, n = 3 * nT; h < n; h++) if (tv[h] >= 0 && (tw[h] < h) && d2(tv[h], tv[nx(h)]) > hi * size2(tv[h], tv[nx(h)])) split(h);
    for (let h = 0; h < 3 * nT; h++) if (tv[h] >= 0 && d2(tv[h], tv[nx(h)]) < lo * size2(tv[h], tv[nx(h)])) collapse(h);
    rims(); for (let h = 0; h < 3 * nT; h++) if (tv[h] >= 0 && tw[h] < h) flip(h, true); yield;
    relax(.7); relax(.7); yield;
  }
  for (let i = 0; i < finish; i++) { if (i < finish - 5) for (let h = 0; h < 3 * nT; h++) if (tv[h] >= 0 && tw[h] < h) flip(h, true); relax(.7); if (i % 2) yield; }
  // ---- swap points and triangles, putting each corner back on the surface
  rims(); const corner = new Int32Array(nT).fill(-1), corners = [], rings = [];
  for (let v = 0; v < nV; v++) {
    if (vh[v] < 0 || tight[v]) continue; around(v); if (nOut < 3) continue; const r = [];
    for (let i = 0; i < nOut; i++) { const t = Math.floor(out[i] / 3); if (corner[t] < 0) { const a = tv[3 * t], b = tv[3 * t + 1], c = tv[3 * t + 2]; settle(at[a], ...[0, 1, 2].map(j => (P[3 * a + j] + P[3 * b + j] + P[3 * c + j]) / 3)); corner[t] = corners.length; corners.push([bestT, best[0], best[1], best[2]]); } r.push(corner[t]); }
    rings.push(r);
  }
  return { rings, corners };
}

// How even the cells are. folded: share of cells bent double across a thin part. size: spread of areas (0 is identical). round: narrow width over wide width (1 is regular).
function measure(P, rings) {
  const area = [], round = []; let folded = 0;
  for (const r of rings) {
    const c = [0, 1, 2].map(j => r.reduce((s, i) => s + P[3 * i + j], 0) / r.length), n = [0, 0, 0]; let q = r.map(i => [P[3 * i] - c[0], P[3 * i + 1] - c[1], P[3 * i + 2] - c[2]]);
    q.forEach((a, i) => { const b = q[(i + 1) % q.length]; n[0] += a[1] * b[2] - a[2] * b[1]; n[1] += a[2] * b[0] - a[0] * b[2]; n[2] += a[0] * b[1] - a[1] * b[0]; });
    const l = Math.hypot(...n); area.push(l / 2); let flat = 0; q.forEach((a, i) => { const b = q[(i + 1) % q.length]; flat += Math.hypot(a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]); }); if (l < .7 * flat) folded++; let u = q[0]; const m = n.map(x => x / (l || 1)), d = u[0] * m[0] + u[1] * m[1] + u[2] * m[2]; u = u.map((x, i) => x - d * m[i]); const k = Math.hypot(...u) || 1; u = u.map(x => x / k); const v = [m[1] * u[2] - m[2] * u[1], m[2] * u[0] - m[0] * u[2], m[0] * u[1] - m[1] * u[0]];
    let a = 0, b = 0, e = 0; q.forEach((p, i) => { const o = q[(i + 1) % q.length]; for (let s = 0; s < 4; s++) { const w = s / 4, x = p.map((t, j) => t + (o[j] - t) * w), f = x[0] * u[0] + x[1] * u[1] + x[2] * u[2], g = x[0] * v[0] + x[1] * v[1] + x[2] * v[2]; a += f * f; b += g * g; e += f * g; } });
    const h = Math.sqrt((a - b) ** 2 + 4 * e * e); round.push(Math.sqrt(Math.max(0, (a + b - h) / (a + b + h || 1))));
  }
  const mean = area.reduce((s, x) => s + x, 0) / area.length, sd = Math.sqrt(area.reduce((s, x) => s + (x - mean) ** 2, 0) / area.length), sorted = l => l.slice().sort((x, y) => x - y), ar = sorted(area), ro = sorted(round), pick = (l, p) => l[Math.min(l.length - 1, Math.floor(p * l.length))];
  return { folded: folded / rings.length, size: sd / mean, ratio: pick(ar, .95) / pick(ar, .05), round: round.reduce((s, x) => s + x, 0) / round.length, worst: pick(ro, .05), skinny: round.filter(x => x < .6).length / round.length };
}
return { remesh, measure };
})();
if (typeof module !== 'undefined') module.exports = EVEN;
