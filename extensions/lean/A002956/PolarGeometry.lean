import WrappedGeometry

namespace A002956.Shape
open Descent

/-- One finite quotient and one band suffice for the geometric input. -/
theorem geometry_of_numerics {n t : ℕ} [NeZero n] (h : Numerics n t) : Geometry n :=
  PopularPairs.wrapped_geometry h

end A002956.Shape
