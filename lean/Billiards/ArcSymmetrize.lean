-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcSymmetrize
open Set
/-- Absolute-value equality of projected mixed kernels extends to equality
with signs when both endpoint changes are the same monotone map. -/
theorem signed (M N : ℝ → ℝ → ℝ) (T : ℝ → ℝ)
    (hm : ∀ a b, 0 ≤ M a b) (hn : ∀ a b, 0 ≤ N a b)
    (ha : ∀ x, AnalyticAt ℝ T x) (hd : ∀ x, deriv T x ≠ 0)
    (he : ∀ x y, (M x y)^2 = (N (T x) (T y))^2 * deriv T x ^ 2 * deriv T y ^ 2) :
    ∀ x y, M x y = N (T x) (T y) * deriv T x * deriv T y := by
  have hcont : Continuous (deriv T) :=
    continuous_iff_continuousAt.mpr fun x => (ha x).deriv.continuousAt
  have hno : ∀ a b : ℝ, deriv T a < 0 → 0 < deriv T b → False := by
    intro a b hneg hpos
    rcases le_total a b with hab | hba
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hab hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (deriv T a) (deriv T b) from ⟨hneg.le, hpos.le⟩)
      exact hd c hc
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hba hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (deriv T a) (deriv T b) from ⟨hneg.le, hpos.le⟩)
      exact hd c hc
  intro x y
  have hprod : 0 ≤ deriv T x * deriv T y := by
    rcases lt_or_gt_of_ne (hd x) with hx | hx <;>
      rcases lt_or_gt_of_ne (hd y) with hy | hy
    · exact mul_nonneg_of_nonpos_of_nonpos hx.le hy.le
    · exact (hno x y hx hy).elim
    · exact (hno y x hy hx).elim
    · exact mul_nonneg hx.le hy.le
  have hr : 0 ≤ N (T x) (T y) * deriv T x * deriv T y := by
    rw [mul_assoc]
    exact mul_nonneg (hn _ _) hprod
  apply (sq_eq_sq₀ (hm x y) hr).mp
  rw [mul_pow, mul_pow]
  exact he x y

end Billiards.ArcSymmetrize
