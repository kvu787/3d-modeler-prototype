// Catmull-Clark subdivision for the modeler, compiled to WebAssembly (see build.sh).
// Same rules as plan/evaluate/shade in mesh.js: build() works out connectivity, update() only moves points.
typedef float v4 __attribute__((vector_size(16)));
typedef unsigned char u8;
#define EXPORT(n) __attribute__((export_name(#n)))
extern u8 __heap_base;
static u8 *top;
static void *take(int bytes, int fill) {
  u8 *p = top; top += (bytes + 15) & ~15;
  long need = ((long)top + 65535) / 65536 - __builtin_wasm_memory_size(0);
  if (need > 0 && __builtin_wasm_memory_grow(0, need) == (unsigned long)-1) __builtin_trap();
  __builtin_memset(p, fill, bytes); return p;
}
#define INTS(n) take(4 * (n), 0)
#define NONE(n) take(4 * (n), 255)
typedef struct { int nV, nE, nF, nC; int *off, *idx, *fe, *E0, *E1, *A, *B; float *sh, *vs; int *val, *ne, *k, *c0, *c1; float *w; v4 *P, *Q, *D; } Level;
static Level lv[8]; static int depth, nR, nIso; static int *src, *corner, *tri, *iso; static v4 *N; static float *out; static float low;

// JavaScript fills the first level (the cage) through these pointers.
EXPORT(begin) void begin(int nV, int nE, int nF, int nC) {
  top = (u8 *)(((long)&__heap_base + 15) & ~15L); Level *l = lv; l->nV = nV; l->nE = nE; l->nF = nF; l->nC = nC;
  l->off = INTS(nF + 1); l->idx = INTS(nC); l->fe = INTS(nC); l->E0 = INTS(nE); l->E1 = INTS(nE); l->A = INTS(nE); l->B = INTS(nE); l->sh = INTS(nE); l->vs = INTS(nV); l->P = take(16 * nV, 0);
}
EXPORT(field) void *field(int i) { Level *l = lv; void *f[] = { l->off, l->idx, l->fe, l->E0, l->E1, l->A, l->B, l->sh, l->vs, l->P, out, tri, iso }; return f[i]; }
EXPORT(count) int count(int i) { int c[] = { nR, nIso, lv[depth].nF }; return c[i]; }
EXPORT(lowest) float lowest(void) { return low; }

static void rules(Level *l) {
  int n = l->nV; l->val = INTS(n); l->ne = INTS(n); l->k = INTS(n); l->c0 = NONE(n); l->c1 = NONE(n); l->w = INTS(n);
  for (int c = 0; c < l->nC; c++) l->val[l->idx[c]]++;
  for (int e = 0; e < l->nE; e++) {
    float s = l->B[e] < 0 ? 1e6f : l->sh[e];
    for (int q = 0; q < 2; q++) {
      int v = q ? l->E1[e] : l->E0[e], o = q ? l->E0[e] : l->E1[e]; l->ne[v]++;
      if (s > 0) { if (l->k[v] == 0) l->c0[v] = o; else if (l->k[v] == 1) l->c1[v] = o; l->k[v]++; l->w[v] += s; }
    }
  }
  for (int v = 0; v < n; v++) if (l->k[v]) { float w = l->w[v] / l->k[v]; l->w[v] = w < 1 ? w : 1; }
}
static float less(float s) { return s > 1 ? s - 1 : 0; }
static void refine(const Level *l, Level *r) {
  int nV = l->nV, nE = l->nE, nF = l->nF, nC = l->nC; r->nV = nV + nE + nF; r->nE = 2 * nE + nC; r->nF = nC; r->nC = 4 * nC; r->off = 0;
  r->idx = INTS(4 * nC); r->fe = INTS(4 * nC); r->E0 = INTS(r->nE); r->E1 = INTS(r->nE); r->A = NONE(r->nE); r->B = NONE(r->nE); r->sh = INTS(r->nE); r->vs = INTS(r->nV);
  for (int v = 0; v < nV; v++) r->vs[v] = less(l->vs[v]);
  for (int e = 0; e < nE; e++) { r->E0[2 * e] = l->E0[e]; r->E1[2 * e] = r->E0[2 * e + 1] = nV + e; r->E1[2 * e + 1] = l->E1[e]; r->sh[2 * e] = r->sh[2 * e + 1] = less(l->sh[e]); }
  for (int f = 0; f < nF; f++) {
    int a = l->off ? l->off[f] : 4 * f, b = l->off ? l->off[f + 1] : a + 4;
    for (int c = a; c < b; c++) {
      int p = c == a ? b - 1 : c - 1, v = l->idx[c], e = l->fe[c], g = l->fe[p], *i = r->idx + 4 * c, *x = r->fe + 4 * c;
      i[0] = v; i[1] = nV + e; i[2] = nV + nE + f; i[3] = nV + g;
      x[0] = 2 * e + (l->E0[e] != v); x[1] = 2 * nE + c; x[2] = 2 * nE + p; x[3] = 2 * g + (l->E0[g] != v);
      r->E0[2 * nE + c] = nV + e; r->E1[2 * nE + c] = nV + nE + f;
      for (int q = 0; q < 4; q++) { if (r->A[x[q]] < 0) r->A[x[q]] = c; else if (r->B[x[q]] < 0) r->B[x[q]] = c; }
    }
  }
}
static int *up; static int root(int i) { while (up[i] != i) i = up[i] = up[up[i]]; return i; }
static int at(const Level *l, int f, int v) { int c = l->off ? l->off[f] : 4 * f; while (l->idx[c] != v) c++; return c; }
EXPORT(build) void build(int d, int isoEdges) {
  depth = d; rules(lv); for (int i = 0; i < d; i++) { refine(&lv[i], &lv[i + 1]); rules(&lv[i + 1]); }
  for (int i = 0; i <= d; i++) { Level *l = &lv[i]; if (i) l->P = take(16 * l->nV, 0); if (i < d) { l->Q = take(16 * l->nV, 0); l->D = take(16 * l->nV, 0); } }
  Level *l = &lv[d]; int nC = l->nC; u8 *flag = take(l->nV, 0); int *plain = NONE(l->nV), *first = NONE(l->nV), *split = NONE(nC);
  corner = INTS(nC); src = INTS(nC); up = INTS(nC); for (int i = 0; i < nC; i++) up[i] = i;
  #define HARD(e) (d == 0 || l->sh[e] > 0)
  for (int e = 0; e < l->nE; e++) if (HARD(e)) flag[l->E0[e]] = flag[l->E1[e]] = 1;
  for (int e = 0; e < l->nE; e++) if (!HARD(e) && l->B[e] >= 0) for (int q = 0; q < 2; q++) { int v = q ? l->E1[e] : l->E0[e]; if (flag[v]) up[root(at(l, l->A[e], v))] = root(at(l, l->B[e], v)); }
  nR = 0;
  for (int c = 0; c < nC; c++) {
    int v = l->idx[c], *slot = flag[v] ? &split[root(c)] : &plain[v];
    if (*slot < 0) { *slot = nR; src[nR++] = v; }
    corner[c] = *slot; if (first[v] < 0) first[v] = *slot;
  }
  tri = INTS(d ? nC / 4 * 6 : 1);
  if (d) for (int c = 0, *t = tri; c < nC; c += 4, t += 6) { t[0] = t[3] = corner[c]; t[1] = corner[c + 1]; t[2] = t[4] = corner[c + 2]; t[5] = corner[c + 3]; }
  nIso = d ? isoEdges << d : 0; iso = INTS(2 * nIso + 1);
  for (int e = 0; e < nIso; e++) { iso[2 * e] = first[l->E0[e]]; iso[2 * e + 1] = first[l->E1[e]]; }
  N = take(16 * nR, 0); out = take(24 * nR + 16, 0);
}
EXPORT(cornerAt) int cornerAt(int c) { return corner[c]; }

static v4 all(float x) { return (v4){ x, x, x, x }; }
static void step(const Level *l, v4 *R) {
  const v4 *P = l->P; v4 *Q = l->Q, *D = l->D, *Ep = R + l->nV, *Fp = Ep + l->nE; int nV = l->nV;
  __builtin_memset(Q, 0, 16 * nV); __builtin_memset(D, 0, 16 * nV);
  for (int f = 0; f < l->nF; f++) {
    int a = l->off ? l->off[f] : 4 * f, b = l->off ? l->off[f + 1] : a + 4; v4 s = all(0);
    for (int c = a; c < b; c++) s += P[l->idx[c]];
    s *= all(1.f / (b - a)); Fp[f] = s; for (int c = a; c < b; c++) Q[l->idx[c]] += s;
  }
  for (int e = 0; e < l->nE; e++) {
    v4 m = (P[l->E0[e]] + P[l->E1[e]]) * all(.5f); D[l->E0[e]] += m; D[l->E1[e]] += m;
    float s = l->B[e] < 0 ? 1 : l->sh[e];
    Ep[e] = s >= 1 ? m : m * all(s) + all(1 - s) * (m * all(.5f) + (Fp[l->A[e]] + Fp[l->B[e]]) * all(.25f));
  }
  for (int v = 0; v < nV; v++) {
    int n = l->val[v], k = l->k[v]; v4 p = P[v]; if (!n) { R[v] = p; continue; }
    float in = 1.f / n; v4 r = (Q[v] * all(in) + D[v] * all(2.f / l->ne[v]) + p * all(n - 3)) * all(in);
    if (k == 2) r += all(l->w[v]) * ((all(6) * p + P[l->c0[v]] + P[l->c1[v]]) * all(.125f) - r); else if (k > 2) r += all(l->w[v]) * (p - r);
    float c = l->vs[v]; if (c > 0) r += all(c < 1 ? c : 1) * (p - r);
    R[v] = r;
  }
}
static v4 cross(v4 a, v4 b) {
  v4 c = a * __builtin_shufflevector(b, b, 1, 2, 0, 3) - __builtin_shufflevector(a, a, 1, 2, 0, 3) * b;
  return __builtin_shufflevector(c, c, 1, 2, 0, 3);
}
EXPORT(update) void update(void) {
  for (int i = 0; i < depth; i++) step(&lv[i], lv[i + 1].P);
  const Level *l = &lv[depth]; const v4 *P = l->P; __builtin_memset(N, 0, 16 * nR);
  for (int f = 0; f < l->nF; f++) {
    int a = l->off ? l->off[f] : 4 * f, b = l->off ? l->off[f + 1] : a + 4; const int *i = l->idx + a; v4 n;
    if (b - a == 4) n = cross(P[i[2]] - P[i[0]], P[i[3]] - P[i[1]]);
    else { n = all(0); for (int c = 1; c + 1 < b - a; c++) n += cross(P[i[c]] - P[i[0]], P[i[c + 1]] - P[i[0]]); }
    for (int c = a; c < b; c++) N[corner[c]] += n;
  }
  low = 1e30f; float *o = out;
  for (int i = 0; i < nR; i++, o += 6) {
    v4 p = P[src[i]], n = N[i]; float d = __builtin_sqrtf(n[0] * n[0] + n[1] * n[1] + n[2] * n[2]); d = d > 0 ? 1 / d : 1;
    o[0] = p[0]; o[1] = p[1]; o[2] = p[2]; o[3] = n[0] * d; o[4] = n[1] * d; o[5] = n[2] * d; if (p[1] < low) low = p[1];
  }
}
