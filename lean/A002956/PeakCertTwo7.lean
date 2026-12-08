import A002956.PeakCert
namespace A002956.Deep
open Transfer.Radix DeepProfile
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000

private def qTwo7 : List ℤ :=
  [220,-318,-290,168,222,464,-144,-364,642,-48,-928,-564,-650,926,754,-300,1174,800,602,-610,-1898,-1192,
   -584,-1172,308,642,2496,2818,294,194,-1012,-1838,-1980,-2428,-1074,1640,1714,2114,1678,454,204,-1516,-1922,-1228,
   -498,296,890,592,918,518,-384,-414,-512,-96,32,-114,52,264,146,28,-170,-100,84]

theorem momentsTwo7 (j : ℕ) : DeepNewton.coeff (stencil 2 7) j =
    DeepNewton.coeff (descending 7 qTwo7) j :=
  certify (g:=2) (b:=7) qTwo7 (by decide +kernel) j

theorem two_ten_7 : DeepNewton.coeff (stencil 2 7) 10 = 2002952 := by
  rw [momentsTwo7]
  decide +kernel

end A002956.Deep
