-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcNormal
/-- Mixed derivative of a Euclidean chord as product of endpoint normal
projections, valid also at zero with the totalized quotient convention. -/
theorem mixed (x y u v U V d : ℝ) (hd : d^2=x^2+y^2) :
    -(u*U+v*V)/d + (x*u+y*v)*(x*U+y*V)/d^3 =
      -((u*y-v*x)*(U*y-V*x))/d^3 := by
  by_cases h : d = 0
  · simp [h]
  · field_simp
    linear_combination -(u * U + v * V) * hd

end Billiards.ArcNormal
