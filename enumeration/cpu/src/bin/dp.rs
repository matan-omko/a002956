//! dp: residue DP for F(m) (independent checker; shares no code with the DFS counters; practical for m <= ~60).
//!
//! Computes: a DP over the residues a = 1..m-1 in increasing order. The state after the residues < a is
//! (A = Sigma(S) u {0}, sigma(S)) -> number of zero-sum-free S using only residues < a. Each S with
//! max(S) <= -sigma(S) is counted once, so F = #{nonempty zero-sum-free S : max(S) <= -sigma(S)}.
//! Relies on: PROOFS.md Lemma 2 (bijection) and Lemma 4 (the residue DP).
//! Usage: dp M | dp LO HI        Output: m=M F=... oeis-1=... nodes=<total states> max_layer=... t=...s
use rustc_hash::FxHashMap;
use a002956::*;

fn main() {
    let (lo, hi) = a002956::range_args("dp");
    for m in lo..=hi {
        let t0 = std::time::Instant::now();
        let mask = B::mask(m);
        let mut cur: FxHashMap<(B, u8), u128> = FxHashMap::default();
        cur.insert((B::single(0), 0), 1);
        let mut f: u128 = 0;
        let (mut maxl, mut tot) = (0usize, 0usize);
        for a in 1..m {
            let mut nxt: FxHashMap<(B, u8), u128> = FxHashMap::default();
            nxt.reserve(cur.len());
            for (&(st, sg), &c) in cur.iter() {
                *nxt.entry((st, sg)).or_insert(0) += c;
                let (mut s, mut g) = (st, sg as usize);
                while !s.has(m - a) {
                    s = s.or(&s.rot(a, m, &mask));
                    g = (g + a) % m;
                    if m - g >= a { f += c; }
                    *nxt.entry((s, g as u8)).or_insert(0) += c;
                }
            }
            maxl = maxl.max(nxt.len()); tot += nxt.len();
            cur = nxt;
        }
        let known = if m <= 39 { format!("{}", A002956[m - 1] - 1) } else { "-".into() };
        println!("m={m} F={f} oeis-1={known} nodes={tot} max_layer={maxl} t={:.2}s", t0.elapsed().as_secs_f64());
    }
}
