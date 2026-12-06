//! sgmemo: CPU subgroup-chain memo counter for F(m) = number of minimal zero-sum sequences over Z_m avoiding 0.
//!
//! Computes: F(m) exactly for composite or prime m (for prime m no key is emitted and the count is the plain
//! orbit-reduced DFS of zsc, ratio rule). Output per m:   m=M F=... nodes=... peak_keys=... t=...s threads=T
//! Relies on: PROOFS.md Lemmas 2, 3, 5, 6 (the orbit-reduced DFS at level 0) and Lemma 10 (subgroup-chain memo:
//! split criterion S1, key sufficiency S2, unit invariance S4, emitted weights S5, slicing).
//!
//! Level 0: the orbit-reduced DFS (ratio rule) restricted to the alphabet Z_m minus pZ_m; every node O with
//! sigma(O) in pZ_m emits the key (N(O) n H, sigma(O)), canonicalised under U(Z_{m/p}), weight phi(m/d)/N(O).
//! Level i >= 1: for each distinct key, a plain DFS over H_i minus H_{i+1} from that state; it emits keys for level i+1.
//!
//! Usage: sgmemo M | sgmemo LO HI [--slices S] [--tasks N] [-v]
//! --slices S splits the keys of the top level into S hash slices (bounded memory, S level-0 passes); finished
//! slices are recorded in ckpt/ and a restarted run resumes. SGMEMO_STOP_AFTER=k stops after slice k (resume test).
//! Requires x86-64 with BMI2 (pext).
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::Mutex;
use std::arch::x86_64::_pext_u64;
use a002956::{gcd, phi, WEIGHT_DEN};

fn spf(n: usize) -> usize { let mut p = 2; while p * p <= n { if n % p == 0 { return p; } p += 1; } n }
/// Common denominator for the weights 1/N(O): lcm(1..40).
const D: u128 = WEIGHT_DEN;
const NMAXW: usize = 41;

#[inline(always)] fn mix(k: u128) -> u64 {
    let (a, b) = (k as u64, (k >> 64) as u64);
    let mut h = (a ^ b.wrapping_mul(0x9e3779b97f4a7c15)).wrapping_mul(0xff51afd7ed558ccd);
    h ^= h >> 33; h = h.wrapping_mul(0xc4ceb9fe1a85ec53); h ^ (h >> 33)
}
const SHB: u32 = 10; const NSH: usize = 1 << SHB;
const CB: usize = 15; const CSZ: usize = 1 << CB;
struct Table { sh: Vec<Mutex<FxHashMap<u128, u128>>>, nsl: u64, sl: u64 }
impl Table {
    fn new(nsl: u64, sl: u64) -> Table { Table { sh: (0..NSH).map(|_| Mutex::new(FxHashMap::default())).collect(), nsl, sl } }
    fn len(&self) -> usize { self.sh.iter().map(|s| s.lock().unwrap().len()).sum() }
    fn drain(self) -> Vec<(u128, u128)> { let mut v = Vec::with_capacity(self.len()); for s in self.sh { v.extend(s.into_inner().unwrap().into_iter()); } v }
}
/// Per-thread state: totals, a direct-mapped combining cache and per-shard output buffers.
struct Local { total: u128, nodes: u64, emits: u64, ck: Vec<u128>, cw: Vec<u128>, buf: Vec<Vec<(u128, u128)>> }
impl Local {
    fn new() -> Local { Local { total: 0, nodes: 0, emits: 0, ck: vec![0; CSZ], cw: vec![0; CSZ], buf: (0..NSH).map(|_| Vec::new()).collect() } }
    #[inline(always)] fn emit(&mut self, tab: &Table, key: u128, w: u128) {
        let h = mix(key);
        if tab.nsl > 1 && (h.wrapping_mul(0x9e3779b97f4a7c15) >> 32) % tab.nsl != tab.sl { return; }
        self.emits += 1;
        let i = (h >> 20) as usize & (CSZ - 1);
        if self.cw[i] != 0 && self.ck[i] == key { self.cw[i] += w; return; }
        if self.cw[i] != 0 { let (k0, w0) = (self.ck[i], self.cw[i]); self.out(tab, k0, w0); }
        self.ck[i] = key; self.cw[i] = w;
    }
    #[inline(never)] fn out(&mut self, tab: &Table, key: u128, w: u128) {
        let s = (mix(key) >> (64 - SHB)) as usize;
        self.buf[s].push((key, w));
        if self.buf[s].len() >= 128 { let mut g = tab.sh[s].lock().unwrap(); for (k, w) in self.buf[s].drain(..) { *g.entry(k).or_insert(0) += w; } }
    }
    fn flush(&mut self, tab: &Table) {
        for i in 0..CSZ { if self.cw[i] != 0 { let (k0, w0) = (self.ck[i], self.cw[i]); self.cw[i] = 0; self.out(tab, k0, w0); } }
        for s in 0..NSH { if !self.buf[s].is_empty() { let mut g = tab.sh[s].lock().unwrap(); for (k, w) in self.buf[s].drain(..) { *g.entry(k).or_insert(0) += w; } } }
    }
}

/// Canonical form of keys (V, c) over Z_n under U(Z_n): c -> gcd(c, n), V -> min over the units doing that.
struct Canon { n: usize, nb: usize, lists: Vec<Vec<u32>>, tabs: Vec<u128> }
impl Canon {
    fn new(n: usize) -> Canon {
        assert!(n >= 2 && n <= 121, "key packing needs n <= 121");
        let units: Vec<usize> = (1..n).filter(|&u| gcd(u, n) == 1).collect();
        let nb = n.div_ceil(8);
        let mut tabs = vec![0u128; units.len() * nb * 256];
        for (ui, &u) in units.iter().enumerate() { for j in 0..nb { for val in 0..256usize { let mut r = 0u128;
            for i in 0..8 { let b = 8 * j + i; if b < n && (val >> i) & 1 == 1 { r |= 1u128 << ((b * u) % n); } }
            tabs[(ui * nb + j) * 256 + val] = r; } } }
        let mut lists = vec![Vec::new(); n];
        for c in 1..n { let e = gcd(c, n); for (ui, &u) in units.iter().enumerate() { if (u * c) % n == e { lists[c].push(ui as u32); } } assert!(!lists[c].is_empty()); }
        Canon { n, nb, lists, tabs }
    }
    #[inline(always)] fn canon(&self, v: u128, c: usize) -> u128 {
        let mut best = !0u128;
        for &ui in &self.lists[c] {
            let base = ui as usize * self.nb * 256; let mut r = 0u128; let mut x = v;
            for j in 0..self.nb { r |= unsafe { *self.tabs.get_unchecked(base + j * 256 + (x & 255) as usize) }; x >>= 8; }
            if r < best { best = r; }
        }
        best | ((gcd(c, self.n) as u128) << self.n)
    }
}

// ---------------------------------------------------------------- level 0 (ported from src/bin/zsc.rs)
#[derive(Clone, Copy, PartialEq, Eq)]
struct Bs<const W: usize>([u64; W]);
impl<const W: usize> Bs<W> {
    #[inline(always)] fn zero() -> Self { Bs([0; W]) }
    #[inline(always)] fn has(&self, i: usize) -> bool { (self.0[i >> 6] >> (i & 63)) & 1 == 1 }
    #[inline(always)] fn set(&mut self, i: usize) { self.0[i >> 6] |= 1u64 << (i & 63); }
    #[inline(always)] fn or(&self, o: &Self) -> Self { let mut r = *self; for i in 0..W { r.0[i] |= o.0[i]; } r }
    #[inline(always)] fn meets(&self, o: &Self) -> bool { let mut a = 0; for i in 0..W { a |= self.0[i] & o.0[i]; } a != 0 }
    #[inline(always)] fn shl(&self, s: usize) -> Self {
        let (q, r) = (s >> 6, s & 63); let mut o = [0u64; W];
        for i in q..W { let lo = self.0[i - q]; o[i] = if r == 0 { lo } else { (lo << r) | if i > q { self.0[i - q - 1] >> (64 - r) } else { 0 } }; }
        Bs(o)
    }
    #[inline(always)] fn shr(&self, s: usize) -> Self {
        let (q, r) = (s >> 6, s & 63); let mut o = [0u64; W];
        for i in 0..W.saturating_sub(q) { let hi = self.0[i + q]; o[i] = if r == 0 { hi } else { (hi >> r) | if i + q + 1 < W { self.0[i + q + 1] << (64 - r) } else { 0 } }; }
        Bs(o)
    }
    #[inline(always)] fn rot_down(&self, s: usize, m: usize, mask: &Self) -> Self {
        let mut r = self.shr(s).or(&self.shl(m - s)); for i in 0..W { r.0[i] &= mask.0[i]; } r
    }
}
struct Ctx<const W: usize> {
    m: usize, d: usize, mask: Bs<W>,
    allowed: Bs<W>, // gcd(x,m) >= d and x not in H
    cls: Bs<W>, inz: Bs<W>, q: Vec<Bs<W>>, comp: Vec<u16>,
    wtab: Vec<u128>,  // wtab[N] = phi(m/d) * D / N
    cdiv: Vec<u16>,   // sigma -> sigma/p if p | sigma, else 0xffff
    pm: [u64; W], po: [u32; W], // pext masks / output offsets: bits at multiples of p
}
#[derive(Clone, Copy)]
struct Nd<const W: usize> { n: Bs<W>, supp: Bs<W>, ustar: Bs<W>, forb: Bs<W>, sigma: u16, last: u16, mlast: u16, k: u16, r: u16, root: bool }
struct Env<'a> { tab: &'a Table, canon: Option<&'a Canon> }

impl<const W: usize> Ctx<W> {
    #[inline(always)] fn q(&self, r: usize, x: usize) -> &Bs<W> { &self.q[r * self.m + x] }
    #[inline(always)] fn weight_n(&self, r: usize, ustar: &Bs<W>, supp: &Bs<W>) -> usize {
        if r == 0 { return 1; }
        let mut n = 0usize; let base = r * self.m;
        for wi in 0..W { let mut w = ustar.0[wi]; while w != 0 { let x = wi * 64 + w.trailing_zeros() as usize; w &= w - 1; if supp.has(self.comp[base + x] as usize) { n += 1; } } }
        n
    }
    /// Type B: T = S.g with g = -sigma(S) outside H (zsc `leaf`). Type A: S itself as outside part O, sigma(S) in H.
    #[inline(always)]
    fn visit(&self, s: &Nd<W>, loc: &mut Local, env: &Env) {
        loc.nodes += 1;
        let c = self.cdiv[s.sigma as usize];
        if c != 0xffff {
            // S is in E_d (all prefix checks passed); emit its key
            let n = self.weight_n(s.r as usize, &s.ustar, &s.supp);
            let mut v = 0u128;
            for i in 0..W { v |= (unsafe { _pext_u64(s.n.0[i], self.pm[i]) } as u128) << self.po[i]; }
            let key = env.canon.unwrap().canon(v, c as usize);
            loc.emit(env.tab, key, self.wtab[n]);
            return; // g = -sigma is in H: no type-B leaf here
        }
        let m = self.m;
        let g = m - s.sigma as usize;
        let last = s.last as usize;
        if g < last || !self.allowed.has(g) { return; }
        if s.root && g == self.d { return; }
        let mut r = s.r as usize;
        let (mut ustar, mut supp) = (s.ustar, s.supp);
        if g == last {
            if self.cls.has(g) {
                let cm = s.mlast + 1;
                if cm > s.k { return; }
                if cm == s.k { if supp.meets(self.q(r, g)) { return; } ustar.set(g); }
            }
        } else {
            if self.inz.has(g) { if r == 0 { r = g; } else if s.forb.has(g) { return; } }
            if self.cls.has(g) && s.k == 1 { if s.supp.meets(self.q(r, g)) { return; } ustar.set(g); }
            supp.set(g);
        }
        let n = self.weight_n(r, &ustar, &supp);
        loc.total += self.wtab[n];
    }
    #[inline(always)]
    fn child(&self, s: &Nd<W>, b: usize) -> Option<Nd<W>> {
        let m = self.m;
        let mut t = *s;
        t.root = false;
        let last = s.last as usize;
        if b == last {
            t.mlast += 1;
            if self.cls.has(b) {
                if t.mlast > s.k { return None; }
                if t.mlast == s.k { let qb = self.q(s.r as usize, b); if s.supp.meets(qb) { return None; } t.ustar.set(b); t.forb = t.forb.or(qb); }
            }
        } else {
            if self.inz.has(b) {
                if s.r == 0 { t.r = b as u16; t.forb = *self.q(b, self.d); }
                else if s.forb.has(b) { return None; }
            }
            t.last = b as u16; t.mlast = 1;
            if self.cls.has(b) && s.k == 1 { let qb = self.q(t.r as usize, b); if s.supp.meets(qb) { return None; } t.ustar.set(b); t.forb = t.forb.or(qb); }
            t.supp.set(b);
        }
        t.n = s.n.or(&s.n.rot_down(b, m, &self.mask));
        let sg = s.sigma as usize + b;
        t.sigma = (if sg >= m { sg - m } else { sg }) as u16;
        Some(t)
    }
    #[inline(always)]
    fn cands(&self, s: &Nd<W>) -> Bs<W> {
        let last = s.last as usize;
        let lo = last + 1;
        let mut c = Bs::<W>::zero();
        for i in 0..W {
            let base = i * 64;
            let ge = if lo <= base { !0u64 } else if lo >= base + 64 { 0 } else { !0u64 << (lo - base) };
            c.0[i] = self.allowed.0[i] & !s.n.0[i] & !s.forb.0[i] & ge;
        }
        if !s.root && !s.n.has(last) { c.set(last); }
        c
    }
    fn dfs(&self, s: &Nd<W>, loc: &mut Local, env: &Env) {
        self.visit(s, loc, env);
        let c = self.cands(s);
        for wi in 0..W { let mut w = c.0[wi]; while w != 0 {
            let b = wi * 64 + w.trailing_zeros() as usize; w &= w - 1;
            if let Some(t) = self.child(s, b) { self.dfs(&t, loc, env); } } }
    }
    fn expand(&self, s: &Nd<W>, loc: &mut Local, env: &Env, out: &mut Vec<Nd<W>>) {
        self.visit(s, loc, env);
        let c = self.cands(s);
        for wi in 0..W { let mut w = c.0[wi]; while w != 0 {
            let b = wi * 64 + w.trailing_zeros() as usize; w &= w - 1;
            if let Some(t) = self.child(s, b) { out.push(t); } } }
    }
}
fn build<const W: usize>(m: usize, d: usize, p: usize) -> Ctx<W> {
    let mm = m / d;
    let mut mask = Bs::<W>::zero(); for i in 0..m { mask.set(i); }
    let (mut allowed, mut cls, mut inz) = (Bs::<W>::zero(), Bs::<W>::zero(), Bs::<W>::zero());
    for x in 1..m { let g = gcd(x, m); if g >= d && x % p != 0 { allowed.set(x); } if g == d { cls.set(x); } if x % d == 0 { inz.set(x); } }
    let mut q = vec![Bs::<W>::zero(); (m + 1) * m];
    let mut comp = vec![0u16; (m + 1) * m];
    for x in (d..m).step_by(d) {
        for j in 1..mm { comp[j * d * m + x] = (d * ((j * (x / d)) % mm)) as u16; }
        let mut a = Bs::<W>::zero();
        for j in 2..=mm { if j * d <= m { q[j * d * m + x] = a; } if j < mm { a.set(d * ((j * (x / d)) % mm)); } }
    }
    let phid = phi(mm);
    let wtab: Vec<u128> = (0..NMAXW).map(|n| if n == 0 { 0 } else { phid * D / n as u128 }).collect();
    let cdiv: Vec<u16> = (0..m).map(|s| if s % p == 0 { (s / p) as u16 } else { 0xffff }).collect();
    let (mut pm, mut po) = ([0u64; W], [0u32; W]);
    let mut cnt = 0u32;
    for i in 0..W { po[i] = cnt; for b in 0..64 { let x = i * 64 + b; if x < m && x % p == 0 { pm[i] |= 1u64 << b; cnt += 1; } } }
    Ctx { m, d, mask, allowed, cls, inz, q, comp, wtab, cdiv, pm, po }
}
fn run_pivot<const W: usize>(m: usize, d: usize, p: usize, ntasks: usize, env: &Env, locals: &[Mutex<Local>]) -> u128 {
    let c = build::<W>(m, d, p);
    let mm = m / d;
    let mut front: Vec<Nd<W>> = Vec::new();
    for k in 1..mm {
        let mut n = Bs::<W>::zero(); n.set(0);
        for j in 1..=k { n.set((m - (j * d) % m) % m); }
        let mut supp = Bs::<W>::zero(); supp.set(d);
        front.push(Nd { n, supp, ustar: supp, forb: Bs::zero(), sigma: ((k * d) % m) as u16, last: d as u16, mlast: k as u16, k: k as u16, r: 0, root: true });
    }
    {
        let mut loc = locals[0].lock().unwrap();
        while !front.is_empty() && front.len() < ntasks {
            let mut nf = Vec::new();
            for s in &front { c.expand(s, &mut loc, env, &mut nf); }
            front = nf;
        }
    }
    front.par_iter().with_max_len(16).for_each(|s| {
        let mut loc = locals[rayon::current_thread_index().map(|i| i + 1).unwrap_or(0)].lock().unwrap();
        c.dfs(s, &mut loc, env);
    });
    // closed form T = d^{m/d} (type B), weight phi(m/d)
    c.wtab[1]
}

// ---------------------------------------------------------------- levels >= 1
struct Lvl { n: usize, p: usize, mask: u128, allowed: u128, cdiv: Vec<u16>, pm: [u64; 2], po: u32, canon: Option<Canon> }
impl Lvl {
    fn new(n: usize) -> Lvl {
        let p = if spf(n) == n { 0 } else { spf(n) };
        let mask = (1u128 << n) - 1;
        let mut allowed = 0u128; for b in 1..n { if p == 0 || b % p != 0 { allowed |= 1u128 << b; } }
        let cdiv: Vec<u16> = (0..n).map(|s| if p != 0 && s % p == 0 { (s / p) as u16 } else { 0xffff }).collect();
        let mut pm = [0u64; 2]; let mut po = 0;
        if p != 0 { for x in (0..n).step_by(p) { pm[x >> 6] |= 1u64 << (x & 63); if x < 64 { po += 1; } } }
        Lvl { n, p, mask, allowed, cdiv, pm, po, canon: if p != 0 { Some(Canon::new(n / p)) } else { None } }
    }
    fn dfs(&self, nn: u128, sig: usize, last: usize, w: u128, loc: &mut Local, next: &Table) {
        loc.nodes += 1;
        let c = self.cdiv[sig];
        if c != 0xffff {
            let v = unsafe { _pext_u64(nn as u64, self.pm[0]) as u128 | (_pext_u64((nn >> 64) as u64, self.pm[1]) as u128) << self.po };
            loc.emit(next, self.canon.as_ref().unwrap().canon(v, c as usize), w);
        } else if self.n - sig >= last { loc.total += w; }
        let mut cand = !nn & self.allowed & (!0u128 << last);
        let n = self.n;
        while cand != 0 {
            let b = cand.trailing_zeros() as usize; cand &= cand - 1;
            let n2 = nn | (((nn >> b) | (nn << (n - b))) & self.mask);
            let s2 = sig + b; let s2 = if s2 >= n { s2 - n } else { s2 };
            self.dfs(n2, s2, b, w, loc, next);
        }
    }
}

struct Stat { lv: Vec<(usize, usize, u64, u64, f64)>, peak: usize } // (n, keys in, nodes, emits, secs)

/// D-scaled count of all MZS over Z_m with at least one element outside H = pZ_m (p = least prime factor).
fn count(m: usize, nsl: u64, ntasks: usize, st: &mut Stat) -> u128 {
    let p = spf(m); let n1 = m / p;
    let nt = rayon::current_num_threads();
    let locals: Vec<Mutex<Local>> = (0..nt + 1).map(|_| Mutex::new(Local::new())).collect();
    let canon1 = if n1 >= 2 { Some(Canon::new(n1)) } else { None };
    let mut lvls = Vec::new();
    if n1 >= 2 { let mut n = n1; loop { let l = Lvl::new(n); let np = if l.p == 0 { 0 } else { n / l.p }; lvls.push(l); if np == 0 { break; } n = np; } }
    let mut total = 0u128;
    let collect = |tab: &Table, total: &mut u128| -> (u64, u64) { let (mut nd, mut em) = (0, 0);
        for l in &locals { let mut l = l.lock().unwrap(); l.flush(tab); *total += l.total; l.total = 0; nd += l.nodes; em += l.emits; l.nodes = 0; l.emits = 0; } (nd, em) };
    st.lv = vec![(m, 1, 0, 0, 0.0)]; for l in &lvls { st.lv.push((l.n, 0, 0, 0, 0.0)); }
    // slice checkpoint (only for the sliced top level): ckpt/sgmemo_m{m}_s{nsl}.txt holds lines "slice total"
    // after each finished slice; a restart resumes after the last one. total is u128 (exact).
    let ck = format!("ckpt/sgmemo_m{m}_s{nsl}.txt");
    let mut first = 0u64;
    if nsl > 1 {
        if let Ok(txt) = std::fs::read_to_string(&ck) {
            for l in txt.lines() { let v: Vec<&str> = l.split_whitespace().collect();
                if v.len() == 2 { first = v[0].parse::<u64>().unwrap() + 1; total = v[1].parse::<u128>().unwrap(); } }
            if first > 0 { eprintln!("  resuming m={m} at slice {}/{nsl} from {ck}", first + 1); }
        }
    }
    for sl in first..nsl {
        let t0 = std::time::Instant::now();
        let tab = Table::new(nsl, sl);
        let env = Env { tab: &tab, canon: canon1.as_ref() };
        let w = m.div_ceil(64);
        let mut closed = 0u128;
        for d in 1..m {
            if m % d != 0 || d % p == 0 { continue; }
            closed += match w { 1 => run_pivot::<1>(m, d, p, ntasks, &env, &locals), 2 => run_pivot::<2>(m, d, p, ntasks, &env, &locals),
                3 => run_pivot::<3>(m, d, p, ntasks, &env, &locals), _ => run_pivot::<4>(m, d, p, ntasks, &env, &locals) };
        }
        let mut t = 0u128;
        let (nd, em) = collect(&tab, &mut t);
        if sl == 0 { total += t + closed; } // type-B part does not depend on the slice
        st.lv[0].2 += nd; st.lv[0].3 += em; st.lv[0].4 += t0.elapsed().as_secs_f64();
        let mut cur = tab;
        for (i, l) in lvls.iter().enumerate() {
            let t0 = std::time::Instant::now();
            let nk = cur.len();
            let keys = cur.drain();
            let next = Table::new(1, 0);
            keys.par_chunks(8).for_each(|ch| {
                let mut loc = locals[rayon::current_thread_index().map(|i| i + 1).unwrap_or(0)].lock().unwrap();
                for &(k, wt) in ch { l.dfs(k & l.mask, (k >> l.n) as usize, 0, wt, &mut loc, &next); }
            });
            let (nd, em) = collect(&next, &mut total);
            let nn = next.len();
            st.peak = st.peak.max(nk + nn);
            st.lv[i + 1].1 += nk; st.lv[i + 1].2 += nd; st.lv[i + 1].3 += em; st.lv[i + 1].4 += t0.elapsed().as_secs_f64();
            cur = next;
        }
        assert_eq!(cur.len(), 0);
        if nsl > 1 {
            eprintln!("  slice {}/{nsl} m={m} running_total={total} peak_keys={} t={:.1}s", sl + 1, st.peak, t0.elapsed().as_secs_f64());
            use std::io::Write;
            let _ = std::fs::create_dir_all("ckpt");
            let mut f = std::fs::OpenOptions::new().create(true).append(true).open(&ck).unwrap();
            writeln!(f, "{sl} {total}").unwrap(); f.sync_all().unwrap();
            if std::env::var("SGMEMO_STOP_AFTER").ok().and_then(|v| v.parse::<u64>().ok()) == Some(sl + 1) { eprintln!("  test stop"); std::process::exit(9); }
        }
    }
    total
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let pos: Vec<usize> = a.iter().skip(1).take_while(|x| !x.starts_with('-')).map(|x| x.parse().expect("usage: sgmemo M | sgmemo LO HI [options]")).collect();
    let (lo, hi) = match pos.as_slice() { [m] => (*m, *m), [l, h] => (*l, *h), _ => { eprintln!("usage: sgmemo M | sgmemo LO HI [--slices S] [--tasks N] [-v]"); std::process::exit(2) } };
    let opt = |k: &str, d: &str| -> String { a.iter().position(|x| x == k).map(|i| a[i + 1].clone()).unwrap_or(d.to_string()) };
    let nsl: u64 = opt("--slices", "1").parse().unwrap(); let ntasks: usize = opt("--tasks", "20000").parse().unwrap();
    let verbose = a.iter().any(|x| x == "-v");
    for m in lo..=hi {
        assert!((2..=242).contains(&m));
        let t0 = std::time::Instant::now();
        // F(m) = F(m/p) + [MZS with an element outside pZ_m]; recurse down the chain (each call is a full count)
        let mut chain = vec![m]; while *chain.last().unwrap() > 1 { let x = *chain.last().unwrap(); chain.push(x / spf(x)); }
        let mut f = 0u128; let mut top = Stat { lv: vec![], peak: 0 }; let mut nodes = 0u64;
        for &x in chain.iter().rev() {
            if x == 1 { continue; }
            let mut st = Stat { lv: vec![], peak: 0 };
            let t = count(x, if x == m { nsl } else { 1 }, ntasks, &mut st);
            assert_eq!(t % D, 0, "non-integer count for m={x}");
            f += t / D;
            nodes += st.lv.iter().map(|l| l.2).sum::<u64>();
            if x == m { top = st; }
        }
        let secs = t0.elapsed().as_secs_f64();
        println!("m={m} F={f} nodes={nodes} peak_keys={} t={secs:.2}s threads={}", top.peak, rayon::current_num_threads());
        if verbose { for (i, l) in top.lv.iter().enumerate() { println!("   level {i} n={} keys={} nodes={} emits={} t={:.2}s", l.0, l.1, l.2, l.3, l.4); } }
    }
}
