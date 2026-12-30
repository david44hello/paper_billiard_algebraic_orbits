-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcTaylor
/-- Second-order diagonal vanishing data for the two normal determinants
and the squared chord. -/
theorem diagonal_orders (x y u v : ℝ → ℝ)
    (hx : ∀ a, HasDerivAt x (u a) a) (hy : ∀ a, HasDerivAt y (v a) a)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (a b : ℝ) (h1 : x b = x a) (h2 : y b = y a) (h3 : u b = u a) (h4 : v b = v a) :
    deriv (fun t => u a*(y t-y a) - v a*(x t-x a)) b = 0 ∧
    deriv (fun t => u t*(y t-y a) - v t*(x t-x a)) b = 0 ∧
    deriv (fun t => (x t-x a)^2 + (y t-y a)^2) b = 0 ∧
    deriv (deriv (fun t => (x t-x a)^2 + (y t-y a)^2)) b =
      2*(u a^2 + v a^2) := by
  have dx (t : ℝ) : HasDerivAt (fun s => x s - x a) (u t) t :=
    (hx t).sub_const (x a)
  have dy (t : ℝ) : HasDerivAt (fun s => y s - y a) (v t) t :=
    (hy t).sub_const (y a)
  have du : HasDerivAt u (deriv u b) b := (hu b).hasDerivAt
  have dv : HasDerivAt v (deriv v b) b := (hv b).hasDerivAt
  have hsq : deriv (fun t => (x t-x a)^2 + (y t-y a)^2) =
      fun t => 2 * (x t - x a) * u t + 2 * (y t - y a) * v t := by
    funext t
    refine (((dx t).pow 2).add ((dy t).pow 2)).deriv.trans ?_
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (((dy b).const_mul (u a)).sub ((dx b).const_mul (v a))).deriv.trans ?_
    rw [h3, h4]
    ring
  · refine ((du.mul (dy b)).sub (dv.mul (dx b))).deriv.trans ?_
    simp only [h1, h2, h3, h4]
    ring
  · rw [hsq]
    simp [h1, h2]
  · rw [hsq]
    have dxx := ((dx b).const_mul 2).mul du
    have dyy := ((dy b).const_mul 2).mul dv
    refine (dxx.add dyy).deriv.trans ?_
    simp only [h1, h2, h3, h4]
    ring

end Billiards.ArcTaylor
