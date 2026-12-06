//! zsc: CPU orbit-reduced DFS for F(m) = number of minimal zero-sum sequences over Z_m avoiding 0
//! (F(n) = A002956(n+1) - 1 with m = n + 1).
//!
//! Computes: for each m, F exactly (u128 rational assembly), the number of canonical leaves, the DFS node count
//! and the counts per sequence length.
//! Relies on: PROOFS.md Lemma 2 (bijection with zero-sum-free S closing by g = -sigma(S)), Lemma 3 (incremental
//! zero-sum-freeness via N(S)), Lemma 5 (weighted orbit counting), Lemma 6 (pivot classes and the ratio rule),
//! Lemma 6' (the independent "top" rule, `--rule top`).
//!
//! Usage: zsc M | zsc LO HI [--rule ratio|top] [--out FILE.tsv] [--ckpt DIR] [--chunk 512] [--tasks 200000]
//! Prints one line per m:   m=M F=... canon=... nodes=... t=...s
//! --out FILE appends "m n F canon nodes seconds len_counts(lengths 2..m)" per m and skips m already in FILE.
//! Finished task chunks are checkpointed to DIR/m{m}_d{d}_t{tasks}_c{chunk}_{rule}.txt (default DIR = ckpt),
//! so an interrupted run resumes where it stopped.
use rayon::prelude::*;
use std::io::{BufRead, Write};
use a002956::{gcd, gcd128, phi};


/// Bitset over Z_m with W 64-bit words (m <= 64*W).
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
    /// {x - s mod m : x in self}, for 0 < s < m and bits >= m clear.
    #[inline(always)] fn rot_down(&self, s: usize, m: usize, mask: &Self) -> Self {
        let mut r = self.shr(s).or(&self.shl(m - s)); for i in 0..W { r.0[i] &= mask.0[i]; } r
    }
}

/// Upper bound (exclusive) on the weight N(T) (<= number of distinct class-d elements in T).
const NMAX: usize = 64;

/// Per-pivot context (PROOFS.md Lemma 6).
struct Ctx<const W: usize> {
    m: usize, d: usize, mask: Bs<W>,
    ratio: bool,    // false: rule "top" (Lemma 6'), no ratio condition, weight |top(T)|
    allowed: Bs<W>, // gcd(x,m) >= d
    cls: Bs<W>,     // C_d: gcd(x,m) == d
    inz: Bs<W>,     // dZ_m
    q: Vec<Bs<W>>,  // q[r*m + x] = Q_r[x] = { x o j : 2 <= j <= r/d - 1 }
    comp: Vec<u16>, // comp[r*m + x] = r o x
}

/// DFS node: a zero-sum-free prefix S (nondecreasing) satisfying all canonical prefix checks.
#[derive(Clone, Copy)]
struct Nd<const W: usize> {
    n: Bs<W>,     // N(S) = -A(S); b is admissible iff b not in n (Lemma 3b)
    supp: Bs<W>, ustar: Bs<W>, forb: Bs<W>,
    sigma: u16, last: u16, mlast: u16, k: u16, r: u16, len: u16, root: bool,
}

/// Accumulator: h[len*NMAX + N] = number of canonical T of that length and weight N.
struct Acc { h: Vec<u64>, nodes: u64 }
impl Acc {
    fn new(m: usize) -> Acc { Acc { h: vec![0; (m + 2) * NMAX], nodes: 0 } }
    fn add(mut self, o: Acc) -> Acc { for i in 0..self.h.len() { self.h[i] += o.h[i]; } self.nodes += o.nodes; self }
}

impl<const W: usize> Ctx<W> {
    #[inline(always)] fn q(&self, r: usize, x: usize) -> &Bs<W> { &self.q[r * self.m + x] }

    /// Account for T = S.g, g = -sigma(S), if T is in E_d (Lemma 2 + Lemma 6 checks 1-5).
    #[inline(always)]
    fn leaf(&self, s: &Nd<W>, acc: &mut Acc) {
        let m = self.m;
        let g = m - s.sigma as usize;
        let last = s.last as usize;
        if g < last || !self.allowed.has(g) { return; }
        if s.root && g == self.d { return; } // T = d^{m/d}: closed form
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
        let n = if !self.ratio { ustar.0.iter().map(|w| w.count_ones() as usize).sum() } else if r == 0 { 1 } else {
            let mut n = 0usize;
            let base = r * m;
            for wi in 0..W { let mut w = ustar.0[wi]; while w != 0 { let x = wi * 64 + w.trailing_zeros() as usize; w &= w - 1; if supp.has(self.comp[base + x] as usize) { n += 1; } } }
            n
        };
        assert!(n >= 1 && n < NMAX);
        acc.h[(s.len as usize + 1) * NMAX + n] += 1;
    }

    /// Child S.b (b admissible for zero-sum-freeness), or None if a canonical check fails.
    #[inline(always)]
    fn child(&self, s: &Nd<W>, b: usize) -> Option<Nd<W>> {
        let m = self.m;
        let mut t = *s;
        t.root = false;
        t.len += 1;
        let last = s.last as usize;
        if b == last {
            t.mlast += 1;
            if self.cls.has(b) {
                if t.mlast > s.k { return None; }
                if t.mlast == s.k { let qb = self.q(s.r as usize, b); if s.supp.meets(qb) { return None; } t.ustar.set(b); t.forb = t.forb.or(qb); }
            }
        } else {
            if self.inz.has(b) {
                if s.r == 0 { t.r = b as u16; t.forb = *self.q(b, self.d); } // U* = {d} here
                else if s.forb.has(b) { return None; }
            }
            t.last = b as u16; t.mlast = 1;
            if self.cls.has(b) && s.k == 1 { let qb = self.q(t.r as usize, b); if s.supp.meets(qb) { return None; } t.ustar.set(b); t.forb = t.forb.or(qb); }
            t.supp.set(b);
        }
        t.n = s.n.or(&s.n.rot_down(b, m, &self.mask)); // N(S.b) = N(S) u (N(S) - b)
        let sg = s.sigma as usize + b;
        t.sigma = (if sg >= m { sg - m } else { sg }) as u16;
        Some(t)
    }

    /// Candidate children as a bitset: admissible (not in N(S)), allowed for the pivot, not
    /// ratio-forbidden (forb only matters for new elements > last), and >= last (> last at a root).
    #[inline(always)]
    fn cands(&self, s: &Nd<W>) -> Bs<W> {
        let last = s.last as usize;
        let lo = if s.root { last + 1 } else { last + 1 }; // new elements start above last
        let mut c = Bs::<W>::zero();
        for i in 0..W {
            // bits >= lo
            let base = i * 64;
            let ge = if lo <= base { !0u64 } else if lo >= base + 64 { 0 } else { !0u64 << (lo - base) };
            c.0[i] = self.allowed.0[i] & !s.n.0[i] & !s.forb.0[i] & ge;
        }
        // repeated last element (not at a root: d's multiplicity is fixed there)
        if !s.root && !s.n.has(last) { c.set(last); }
        c
    }

    fn dfs(&self, s: &Nd<W>, acc: &mut Acc) {
        acc.nodes += 1;
        self.leaf(s, acc);
        let c = self.cands(s);
        for wi in 0..W {
            let mut w = c.0[wi];
            while w != 0 {
                let b = wi * 64 + w.trailing_zeros() as usize; w &= w - 1;
                if let Some(t) = self.child(s, b) { self.dfs(&t, acc); }
            }
        }
    }

    fn expand(&self, s: &Nd<W>, acc: &mut Acc, out: &mut Vec<Nd<W>>) {
        acc.nodes += 1;
        self.leaf(s, acc);
        let start = if s.root { s.last as usize + 1 } else { s.last as usize };
        for b in start..self.m {
            if s.n.has(b) || !self.allowed.has(b) { continue; }
            if let Some(t) = self.child(s, b) { out.push(t); }
        }
    }
}

fn build<const W: usize>(m: usize, d: usize, ratio: bool) -> Ctx<W> {
    let mm = m / d;
    let mut mask = Bs::<W>::zero(); for i in 0..m { mask.set(i); }
    let (mut allowed, mut cls, mut inz) = (Bs::<W>::zero(), Bs::<W>::zero(), Bs::<W>::zero());
    for x in 1..m { let g = gcd(x, m); if g >= d { allowed.set(x); } if g == d { cls.set(x); } if x % d == 0 { inz.set(x); } }
    let mut q = vec![Bs::<W>::zero(); (m + 1) * m];
    let mut comp = vec![0u16; (m + 1) * m];
    for x in (d..m).step_by(d) {
        for j in 1..mm { comp[j * d * m + x] = (d * ((j * (x / d)) % mm)) as u16; }
        let mut a = Bs::<W>::zero();
        if !ratio { continue; } // rule top: all Q sets empty, so no ratio constraint and forb stays empty
        for j in 2..=mm { if j * d <= m { q[j * d * m + x] = a; } if j < mm { a.set(d * ((j * (x / d)) % mm)); } }
    }
    Ctx { m, d, mask, ratio, allowed, cls, inz, q, comp }
}

/// FNV-1a 64-bit, used for checkpoint line checksums and the frontier hash.
struct Fnv(u64);
impl Fnv {
    fn new() -> Fnv { Fnv(0xcbf29ce484222325) }
    fn bytes(&mut self, b: &[u8]) { for &x in b { self.0 ^= x as u64; self.0 = self.0.wrapping_mul(0x100000001b3); } }
    fn nd<const W: usize>(&mut self, s: &Nd<W>) {
        for bs in [&s.n, &s.supp, &s.ustar, &s.forb] { for w in bs.0 { self.bytes(&w.to_le_bytes()); } }
        for v in [s.sigma, s.last, s.mlast, s.k, s.r, s.len, s.root as u16] { self.bytes(&v.to_le_bytes()); }
    }
}
fn fnv_str(t: &str) -> u64 { let mut h = Fnv::new(); h.bytes(t.as_bytes()); h.0 }

struct Res { f: u128, canon: u128, nodes: u128, bylen: Vec<u128> }

fn run_pivot<const W: usize>(m: usize, d: usize, ckdir: &str, chunk: usize, ntasks: usize, ratio: bool) -> (Vec<u64>, u64) {
    let c = build::<W>(m, d, ratio);
    let mm = m / d;
    let mut acc = Acc::new(m);
    let mut front: Vec<Nd<W>> = Vec::new();
    for k in 1..mm {
        let mut n = Bs::<W>::zero(); n.set(0);
        for j in 1..=k { n.set((m - (j * d) % m) % m); }
        let mut supp = Bs::<W>::zero(); supp.set(d);
        front.push(Nd { n, supp, ustar: supp, forb: Bs::zero(), sigma: ((k * d) % m) as u16, last: d as u16, mlast: k as u16, k: k as u16, r: 0, len: k as u16, root: true });
    }
    // Deterministic breadth-first frontier (identical on every run, so chunk ids are stable).
    while !front.is_empty() && front.len() < ntasks {
        let mut nf = Vec::new();
        for s in &front { c.expand(s, &mut acc, &mut nf); }
        front = nf;
    }
    // Checkpoint file: header "#v2 <frontier-hash> <nchunks>", then one line per
    // finished chunk "id nodes idx:val,... <fnv64 of the preceding text>". Each line is written with a single
    // write_all + fsync. On open, only lines with a valid checksum and id < nchunks are kept, and the file is
    // rewritten atomically with exactly those lines (this drops torn tails). An exclusive lock stops a second process.
    let nchunks = front.len().div_ceil(chunk.max(1));
    let fh = { let mut h = Fnv::new(); for s in &front { h.nd(s); } h.0 };
    let header = format!("#v2 {fh:016x} {nchunks}");
    let ckpath = format!("{ckdir}/m{m}_d{d}_t{ntasks}_c{chunk}_{}.txt", if ratio { "ratio" } else { "top" });
    let lockf = std::fs::OpenOptions::new().create(true).write(true).truncate(false).open(format!("{ckpath}.lock")).unwrap();
    lockf.try_lock().unwrap_or_else(|_| panic!("{ckpath} is locked by another process"));
    let mut done = std::collections::HashSet::new();
    let mut kept: Vec<String> = Vec::new();
    if let Ok(text) = std::fs::read_to_string(&ckpath) {
        let mut lines = text.split('\n');
        if let Some(h0) = lines.next() { if !h0.is_empty() { assert_eq!(h0, header, "checkpoint {ckpath} belongs to a different frontier"); } }
        for line in lines {
            let Some((body, sum)) = line.rsplit_once(' ') else { continue };
            if format!("{:016x}", fnv_str(body)) != sum { eprintln!("  dropping invalid checkpoint line in {ckpath}"); continue; }
            let p: Vec<&str> = body.split(' ').collect();
            if p.len() != 3 { continue; }
            let id: usize = p[0].parse().unwrap();
            assert!(id < nchunks, "chunk id {id} >= {nchunks} in {ckpath}");
            if !done.insert(id) { continue; }
            acc.nodes += p[1].parse::<u64>().unwrap();
            if p[2] != "-" { for kv in p[2].split(',') { let (i, v) = kv.split_once(':').unwrap(); acc.h[i.parse::<usize>().unwrap()] += v.parse::<u64>().unwrap(); } }
            kept.push(line.to_string());
        }
    }
    {   // atomic rewrite with header + valid lines
        let tmp = format!("{ckpath}.tmp");
        let mut body = header.clone(); body.push('\n');
        for l in &kept { body.push_str(l); body.push('\n'); }
        let mut f = std::fs::File::create(&tmp).unwrap(); f.write_all(body.as_bytes()).unwrap(); f.sync_all().unwrap();
        std::fs::rename(&tmp, &ckpath).unwrap();
    }
    let mut ckf = std::fs::OpenOptions::new().append(true).open(&ckpath).unwrap();
    let t0 = std::time::Instant::now();
    for ci in 0..nchunks {
        if done.contains(&ci) { continue; }
        let lo = ci * chunk; let hi = ((ci + 1) * chunk).min(front.len());
        let part = front[lo..hi].par_iter().fold(|| Acc::new(m), |mut a, s| { c.dfs(s, &mut a); a }).reduce(|| Acc::new(m), |a, b| a.add(b));
        let sparse: Vec<String> = part.h.iter().enumerate().filter(|(_, &v)| v > 0).map(|(i, v)| format!("{i}:{v}")).collect();
        let body = format!("{ci} {} {}", part.nodes, if sparse.is_empty() { "-".to_string() } else { sparse.join(",") });
        let line = format!("{body} {:016x}\n", fnv_str(&body));
        ckf.write_all(line.as_bytes()).unwrap();
        ckf.sync_data().unwrap();
        acc = acc.add(part);
        if nchunks > 4 && (ci % 64 == 63 || ci + 1 == nchunks) { eprintln!("  m={m} d={d} chunk {}/{} nodes={} {:.0}s", ci + 1, nchunks, acc.nodes, t0.elapsed().as_secs_f64()); }
    }
    drop(lockf);
    (acc.h, acc.nodes)
}

fn count(m: usize, ckdir: &str, chunk: usize, ntasks: usize, ratio: bool) -> Res {
    let words = m.div_ceil(64);
    let (mut num, mut den) = (0u128, 1u128);
    let mut lnum = vec![0u128; m + 2]; let mut lden = vec![1u128; m + 2];
    let (mut canon, mut nodes) = (0u128, 0u128);
    // exact rational accumulation num/den += a/b
    let add = |num: &mut u128, den: &mut u128, a: u128, b: u128| {
        let l = *den / gcd128(*den, b) * b;
        *num = num.checked_mul(l / *den).unwrap().checked_add(a.checked_mul(l / b).unwrap()).unwrap(); *den = l;
        let g = gcd128(*num, *den); if g > 1 { *num /= g; *den /= g; }
    };
    for d in 1..m {
        if m % d != 0 { continue; }
        let mm = m / d;
        let phid = phi(mm);
        let (h, nd) = match words { 1 => run_pivot::<1>(m, d, ckdir, chunk, ntasks, ratio), 2 => run_pivot::<2>(m, d, ckdir, chunk, ntasks, ratio),
            3 => run_pivot::<3>(m, d, ckdir, chunk, ntasks, ratio), _ => run_pivot::<4>(m, d, ckdir, chunk, ntasks, ratio) };
        nodes += nd as u128;
        // closed form T = d^{m/d}: length m/d, total weight phi(m/d)
        add(&mut num, &mut den, phid, 1); add(&mut lnum[mm], &mut lden[mm], phid, 1);
        for len in 0..=m { for n in 1..NMAX { let v = h[len * NMAX + n] as u128; if v == 0 { continue; }
            canon += v; add(&mut num, &mut den, phid * v, n as u128); add(&mut lnum[len], &mut lden[len], phid * v, n as u128); } }
    }
    assert_eq!(den, 1, "non-integer F for m={m}");
    let bylen: Vec<u128> = (0..=m).map(|l| { assert_eq!(lden[l], 1, "non-integer length count m={m} len={l}"); lnum[l] }).collect();
    assert_eq!(bylen.iter().sum::<u128>(), num);
    Res { f: num, canon, nodes, bylen }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let pos: Vec<usize> = a.iter().skip(1).take_while(|x| !x.starts_with("--")).map(|x| x.parse().expect("usage: zsc M | zsc LO HI [options]")).collect();
    let (lo, hi) = match pos.as_slice() { [m] => (*m, *m), [l, h] => (*l, *h), _ => { eprintln!("usage: zsc M | zsc LO HI [--rule ratio|top] [--out FILE] [--ckpt DIR]"); std::process::exit(2) } };
    let opt = |k: &str, d: &str| -> String { a.iter().position(|x| x == k).map(|i| a[i + 1].clone()).unwrap_or(d.to_string()) };
    let out = opt("--out", ""); let ck = opt("--ckpt", "ckpt");
    let ratio = match opt("--rule", "ratio").as_str() { "ratio" => true, "top" => false, x => panic!("unknown rule {x}") };
    let chunk: usize = opt("--chunk", "512").parse().unwrap(); let ntasks: usize = opt("--tasks", "200000").parse().unwrap();
    std::fs::create_dir_all(&ck).unwrap();
    let mut have = std::collections::HashSet::new();
    if !out.is_empty() { if let Ok(f) = std::fs::File::open(&out) { for l in std::io::BufReader::new(f).lines().map_while(Result::ok) { if let Some(x) = l.split('\t').next() { if let Ok(v) = x.parse::<usize>() { have.insert(v); } } } } }
    for m in lo..=hi {
        assert!((2..=256).contains(&m));
        if have.contains(&m) { eprintln!("m={m} already done"); continue; }
        let t0 = std::time::Instant::now();
        let r = count(m, &ck, chunk, ntasks, ratio);
        let secs = t0.elapsed().as_secs_f64();
        if !out.is_empty() {
            let lens: Vec<String> = (2..=m).map(|l| r.bylen[l].to_string()).collect();
            let line = format!("{m}\t{}\t{}\t{}\t{}\t{:.1}\t{}", m - 1, r.f, r.canon, r.nodes, secs, lens.join(","));
            let mut f = std::fs::OpenOptions::new().create(true).append(true).open(&out).unwrap();
            writeln!(f, "{line}").unwrap(); f.sync_all().ok();
        }
        println!("m={m} F={} canon={} nodes={} t={secs:.1}s", r.f, r.canon, r.nodes);
    }
}
