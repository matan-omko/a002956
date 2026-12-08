import A002956.PeakCert
namespace A002956.Deep
open Transfer.Radix DeepProfile
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000

private def qTwo6 : List ℤ :=
  [130,-176,-184,120,83,250,-335,580,211,-764,-301,-564,583,-400,598,1140,211,246,-968,-462,-1406,-260,
   480,608,1111,574,664,-770,-827,-802,-439,86,470,624,277,282,-254,-264,-390,2,147,-72,172,62,
   37,-92,-70,52]

theorem momentsTwo6 (j : ℕ) : DeepNewton.coeff (stencil 2 6) j =
    DeepNewton.coeff (descending 6 qTwo6) j :=
  certify (g:=2) (b:=6) qTwo6 (by decide +kernel) j

theorem two_ten_6 : DeepNewton.coeff (stencil 2 6) 10 = 2338360 := by
  rw [momentsTwo6]
  decide +kernel

end A002956.Deep
