import A002956.CoefficientRun
import A002956.ShapeAssemble
open A002956 A002956.Transfer
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem A002956.Transfer.cert_one : rowCheck 1 (rowPoly 1) = true := by decide +kernel
