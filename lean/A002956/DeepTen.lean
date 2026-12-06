import A002956.DeepFirst
import A002956.DeepPointed

namespace A002956.Deep

/-- A row's constant term counts atoms pointed at an occupied residue. -/
theorem pointed_coeff {g : ℕ} (hg : 0<g) :
    letI := Fintype.ofFinite (Records.Atom g)
    coeff g 0 = ((∑ A : Records.Atom g, (Sparse.support A.val).card : ℕ):ℚ)/g := by
  rw [constant_coeff hg,DeepPointed.support_sum hg]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem tenth_kernel : Nat.card {v : Counts 10 // ZeroFree v} = 434 :=
  KernelCount.certificate (by decide +kernel)

theorem tenth_coeff : coeff 10 0 = 217/5 := by
  rw [constant_coeff (by decide),tenth_kernel]
  norm_num

end A002956.Deep
