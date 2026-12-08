import A002956.ShapeTrim

namespace A002956.Shape
open Descent
structure StageBounds (s h L d D B J M : ℕ) : Prop where
  Dpos : 0<D
  small : h<2^d
  dense : h*(2*L+1)≤D*s
  room : 2*D*(4*(9*D*(2*d)))<s
  B_eq : B=128*D
  Jpos : 0<J
  horiz : 100*B^3*J≤M
  budget : 20*B*M≤s
  long : 10*B^2*(L+1)<M*J
  vertical : 2*(9*D*(2*d))≤M
  BJ : B≤J
  index : B^3≤M
  bound : B^3<2^d

structure Numerics (n t : ℕ) : Prop where
  big : 10000≤t
  logle : rounds n≤t
  narrow_le : t^60≤narrow n
  cutoff_le : t^61≤SieveRates.cutoff n
  scrap_le : t^63≤SieveRates.scrap n
  upper : n ≤ 2*t^128
  lower : t^128 ≤ n

end A002956.Shape
