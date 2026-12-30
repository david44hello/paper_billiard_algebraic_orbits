-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.FirstSlope
/-- Derivative in the first point of the positive chord. -/
theorem first (x y : ℝ → ℝ) (a b u v : ℝ)
    (hx : HasDerivAt x u a) (hy : HasDerivAt y v a)
    (hn : 0 < (x b - x a)^2 + (y b - y a)^2) :
    HasDerivAt (fun s => Real.sqrt ((x b - x s)^2 + (y b - y s)^2))
      (-((x b-x a)*u + (y b-y a)*v) / Real.sqrt ((x b-x a)^2 + (y b-y a)^2)) a := by
  have h := (((hx.const_sub (x b)).pow 2).add
    ((hy.const_sub (y b)).pow 2)).sqrt hn.ne'
  have hs := (Real.sqrt_pos.mpr hn).ne'
  convert h using 1; norm_num; field_simp [hs]; ring

end Billiards.FirstSlope
