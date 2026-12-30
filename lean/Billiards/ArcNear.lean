-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcNear
/-- A positive period has no nonzero integer multiple smaller than it. -/
theorem separated (L : ℝ) (hl : 0 < L) (x y : ℝ) (h : x ≠ y)
    (hs : |x-y| < L) : ¬∃ n : ℤ, y = x + n • L := by
  rintro ⟨n, hn⟩
  rw [zsmul_eq_mul] at hn
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hs
  have hn0 : n ≠ 0 := by
    intro hz
    subst n
    apply h
    simpa using hn.symm
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have hn' : (n : ℝ) ≤ -1 := by
      exact_mod_cast (show n ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_right hn' hl.le
    linarith
  · have hn' : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 1 ≤ n by omega)
    have hm := mul_le_mul_of_nonneg_right hn' hl.le
    linarith

end Billiards.ArcNear
