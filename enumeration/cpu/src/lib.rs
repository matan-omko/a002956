//! Shared helpers for the CPU programs (zsc, sgmemo, bf, dp).
//! - `B`: a 256-bit cyclic bitset over Z_m (m <= 256), used by the checkers bf and dp.
//! - exact arithmetic: gcd on usize/u128, Euler phi, and the common weight denominator D = lcm(1..40)
//!   used by the orbit-weighted counters (PROOFS.md Lemma 5, section "Exact arithmetic" of METHOD.md).
//! - `A002956`: the OEIS values for m = 1..39 (OEIS A002956), used by the checkers as a reference.

/// Bitset over Z_m, m <= 256. Bit i set <=> residue i present.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct B(pub [u64; 4]);

impl B {
    #[inline(always)]
    pub fn zero() -> B { B([0; 4]) }
    #[inline(always)]
    pub fn single(i: usize) -> B { let mut b = B::zero(); b.set(i); b }
    #[inline(always)]
    pub fn has(&self, i: usize) -> bool { (self.0[i >> 6] >> (i & 63)) & 1 == 1 }
    #[inline(always)]
    pub fn set(&mut self, i: usize) { self.0[i >> 6] |= 1u64 << (i & 63); }
    #[inline(always)]
    pub fn or(&self, o: &B) -> B { B([self.0[0] | o.0[0], self.0[1] | o.0[1], self.0[2] | o.0[2], self.0[3] | o.0[3]]) }
    #[inline(always)]
    pub fn and(&self, o: &B) -> B { B([self.0[0] & o.0[0], self.0[1] & o.0[1], self.0[2] & o.0[2], self.0[3] & o.0[3]]) }
    #[inline(always)]
    pub fn is_zero(&self) -> bool { (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0 }
    #[inline(always)]
    pub fn count(&self) -> u32 { self.0.iter().map(|w| w.count_ones()).sum() }
    #[inline(always)]
    pub fn shl(&self, s: usize) -> B {
        if s >= 256 { return B::zero(); }
        let (q, r) = (s >> 6, s & 63);
        let mut o = [0u64; 4];
        for i in (q..4).rev() {
            let lo = self.0[i - q];
            o[i] = if r == 0 { lo } else {
                let carry = if i - q >= 1 { self.0[i - q - 1] >> (64 - r) } else { 0 };
                (lo << r) | carry
            };
        }
        B(o)
    }
    #[inline(always)]
    pub fn shr(&self, s: usize) -> B {
        if s >= 256 { return B::zero(); }
        let (q, r) = (s >> 6, s & 63);
        let mut o = [0u64; 4];
        for i in 0..(4 - q) {
            let hi = self.0[i + q];
            o[i] = if r == 0 { hi } else {
                let carry = if i + q + 1 < 4 { self.0[i + q + 1] << (64 - r) } else { 0 };
                (hi >> r) | carry
            };
        }
        B(o)
    }
    pub fn mask(m: usize) -> B {
        let mut b = B::zero();
        for i in 0..m { b.set(i); }
        b
    }
    /// Cyclic rotation in Z_m: {x + s mod m : x in self}. Requires bits >= m clear, 0 < s < m.
    #[inline(always)]
    pub fn rot(&self, s: usize, m: usize, mask: &B) -> B {
        self.shl(s).or(&self.shr(m - s)).and(mask)
    }
}

/// A002956(m) for m = 1..39 (OEIS). F(n) = A002956(n+1) - 1.
pub const A002956: [u64; 39] = [1, 2, 4, 7, 15, 20, 48, 65, 119, 166, 348, 367, 827, 974, 1494, 2135, 3913, 4038, 7936, 8247, 12967, 17476, 29162, 28065, 49609, 59358, 83420, 97243, 164967, 152548, 280352, 295291, 405919, 508162, 674630, 708819, 1230259, 1325732, 1709230];

/// gcd on usize (Euclid).
pub fn gcd(a: usize, b: usize) -> usize { if b == 0 { a } else { gcd(b, a % b) } }
/// gcd on u128 (Euclid).
pub fn gcd128(a: u128, b: u128) -> u128 { if b == 0 { a } else { gcd128(b, a % b) } }
/// Euler phi(n) = #{1 <= x < n : gcd(x, n) = 1}, with phi(1) = 1. Equal to the |U(Z_n)| factor of Lemma 6.
pub fn phi(n: usize) -> u128 { (1..n).filter(|&x| gcd(x, n) == 1).count() as u128 + if n == 1 { 1 } else { 0 } }
/// Common denominator for the orbit weights 1/N, N <= 40: D = lcm(1..40). Scaled totals are exact multiples of D.
pub const WEIGHT_DEN: u128 = 5342931457063200;

#[cfg(test)]
mod tests {
    #[test] fn weight_den_is_lcm_1_40() {
        let mut l: u128 = 1; for k in 1..=40u128 { l = l / super::gcd128(l, k) * k; } assert_eq!(l, super::WEIGHT_DEN);
    }
}

/// Command line "PROG M" or "PROG LO HI" (inclusive range of m); exits with a usage line otherwise.
pub fn range_args(prog: &str) -> (usize, usize) {
    let v: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap_or_else(|_| { eprintln!("usage: {prog} M | {prog} LO HI"); std::process::exit(2) })).collect();
    match v.as_slice() { [m] => (*m, *m), [l, h] => (*l, *h), _ => { eprintln!("usage: {prog} M | {prog} LO HI"); std::process::exit(2) } }
}
