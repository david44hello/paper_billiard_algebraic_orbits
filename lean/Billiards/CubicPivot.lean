-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

namespace Billiards.CubicPivot
/-- Three pivot relations eliminate the unknown pure second-variable part in a
truncated commutative ring, without any division. -/
theorem pivot {A : Type*} [CommRing A] (d r a b c h u v w k : A)
    (hi : d*(a+r*b) = c-h*r) (hj : d*(u+r*v) = w-k*r) :
    d^2*(a*v-u*b)-c*k+w*h = d*(c*v-w*b-k*a+h*u) := by
  linear_combination (d * v + k) * hi - (d * b + h) * hj

end Billiards.CubicPivot
