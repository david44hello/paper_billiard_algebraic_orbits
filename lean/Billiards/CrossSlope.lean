-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.CrossSlope
/-- Differentiate the first-end derivative in the second argument. -/
theorem cross (x y : ℝ → ℝ) (a b u v w z : ℝ)
    (hx : HasDerivAt x w b) (hy : HasDerivAt y z b)
    (hn : 0 < (x b - x a)^2 + (y b - y a)^2) :
    let D := Real.sqrt ((x b-x a)^2 + (y b-y a)^2)
    HasDerivAt (fun s => -((x s-x a)*u + (y s-y a)*v) /
      Real.sqrt ((x s-x a)^2 + (y s-y a)^2))
      (-(u*w+v*z)/D +
        ((x b-x a)*u + (y b-y a)*v)*((x b-x a)*w + (y b-y a)*z)/D^3) b := by
  dsimp only
  have hX : HasDerivAt (fun s => x s - x a) w b :=
    hx.sub_const (x a)
  have hY : HasDerivAt (fun s => y s - y a) z b :=
    hy.sub_const (y a)
  have hnum : HasDerivAt
      (fun s => -((x s - x a) * u + (y s - y a) * v))
      (-(w * u + z * v)) b :=
    ((hX.mul_const u).add (hY.mul_const v)).neg
  have hsq : HasDerivAt
      (fun s => (x s - x a)^2 + (y s - y a)^2)
      (2 * ((x b - x a) * w + (y b - y a) * z)) b := by
    convert (hX.pow 2).add (hY.pow 2) using 1; ring
  have hden := hsq.sqrt hn.ne'
  have hD : Real.sqrt ((x b - x a)^2 + (y b - y a)^2) ≠ 0 :=
    (Real.sqrt_pos.2 hn).ne'
  convert hnum.div hden hD using 1; field_simp; ring

end Billiards.CrossSlope
