import A002956.Blocks
import A002956.Fourier
import A002956.Euler

namespace A002956.ColorSieve
open LiftedParts
noncomputable section
variable {n : ℕ}

abbrev High (q b : ℕ) (i : Fin n) := (b:ℤ) < rep q i.val
def frame (q b : ℕ) (v : Counts n) : Counts n :=
  fun i => if High q b i then 0 else v i
def pm (q : ℕ) (v : Counts n) := Packets.mass (size q) (positive q v)

end
end A002956.ColorSieve
