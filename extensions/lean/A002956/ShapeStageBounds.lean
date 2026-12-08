import A002956.ShapeTrim

namespace A002956.Shape
open Descent
structure Numerics (n t : ℕ) : Prop where
  big : 10000≤t
  logle : rounds n≤t
  narrow_le : t^60≤narrow n
  cutoff_le : t^61≤SieveRates.cutoff n
  scrap_le : t^63≤SieveRates.scrap n
  upper : n ≤ 2*t^128
  lower : t^128 ≤ n

end A002956.Shape
