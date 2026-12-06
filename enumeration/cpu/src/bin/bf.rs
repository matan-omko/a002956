//! bf: checked brute force for F(m) (independent checker, no symmetry; practical for m <= ~57).
//!
//! Computes: DFS over all zero-sum-free multisets S (nondecreasing); for each S with g = -sigma(S) >= max(S) it forms
//! T = S.g and VERIFIES minimality from scratch (T has sum 0 and every T minus one element is zero-sum-free,
//! recomputed independently of the DFS state). Counts verified T; "bad" counts candidates that failed (must be 0:
//! a numerical check of Lemma 2). For m <= 39 it also compares with OEIS A002956(m) - 1.
//! Relies on: PROOFS.md Lemma 0 (vectors and multisets), Lemma 2 (bijection), Lemma 3 (zero-sum-free extension).
//! Usage: bf M | bf LO HI        Output: m=M F=... bad=... nodes=... oeis-1=... t=...s
use a002956::*;

fn zsf_from_scratch(s: &[usize], m: usize) -> bool {
    let mask = B::mask(m);
    let mut sig = B::zero();
    for &e in s {
        let mut n = sig.or(&sig.rot(e, m, &mask));
        n.set(e);
        sig = n;
    }
    !sig.has(0)
}

struct Ctx { m: usize, mask: B, good: u64, bad: u64, nodes: u64 }

fn dfs(c: &mut Ctx, s: &mut Vec<usize>, a: B, sigma: usize, last: usize) {
    c.nodes += 1;
    let m = c.m;
    if !s.is_empty() {
        let g = m - sigma; // sigma != 0 since S zero-sum-free
        if g >= last {
            let mut t = s.clone(); t.push(g);
            let mut ok = (t.iter().sum::<usize>()) % m == 0;
            for i in 0..t.len() {
                if !ok { break; }
                if i > 0 && t[i] == t[i - 1] { continue; }
                let mut r = t.clone(); r.remove(i);
                if !zsf_from_scratch(&r, m) { ok = false; }
            }
            if ok { c.good += 1 } else { c.bad += 1 }
        }
    }
    for b in last..m {
        if a.has(m - b) { continue; } // -b in Sigma(S) u {0}: S*b has a zero-sum subsequence
        let na = a.or(&a.rot(b, m, &c.mask));
        s.push(b);
        dfs(c, s, na, (sigma + b) % m, b);
        s.pop();
    }
}

fn main() {
    let (lo, hi) = a002956::range_args("bf");
    for m in lo..=hi {
        let mut c = Ctx { m, mask: B::mask(m), good: 0, bad: 0, nodes: 0 };
        let t0 = std::time::Instant::now();
        dfs(&mut c, &mut Vec::new(), B::single(0), 0, 1);
        let known = if m <= 39 { Some(A002956[m - 1] - 1) } else { None };
        let st = match known { Some(k) if k == c.good => "OK", Some(_) => "MISMATCH", None => "-" };
        println!("m={m} F={} bad={} nodes={} oeis-1={} {st} t={:.3}s", c.good, c.bad, c.nodes - 1, known.map_or("-".to_string(), |k| k.to_string()), t0.elapsed().as_secs_f64());
    }
}
