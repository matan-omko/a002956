import A002956.CoreParameters
import A002956.Leading

namespace A002956.SieveRates

noncomputable def cutoff (n : ℕ) := Sparse.cutoff (1/2-3/100000) n

end A002956.SieveRates
