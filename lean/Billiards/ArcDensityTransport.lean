-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcDensityTransport
open Set
/-- Differentiating a reparametrized chord twice in independent
parameters multiplies by the two coordinate velocities. -/
theorem transformed (D A M : ℝ → ℝ → ℝ) (p q : ℝ → ℝ) (x y : ℝ)
    (hx : DifferentiableAt ℝ p x) (hy : DifferentiableAt ℝ q y)
    (hf : ∀ᶠ z in nhds y, HasDerivAt (fun a => D a (q z)) (A (p x) (q z)) (p x))
    (hm : HasDerivAt (A (p x)) (M (p x) (q y)) (q y)) :
    deriv (fun z => deriv (fun w => D (p w) (q z)) x) y =
      M (p x) (q y) * deriv p x * deriv q y := by
  have h : HasDerivAt (fun z => deriv (fun w => D (p w) (q z)) x)
      (M (p x) (q y) * deriv q y * deriv p x) y := by
    refine ((hm.comp y hy.hasDerivAt).mul_const (deriv p x)).congr_of_eventuallyEq ?_
    filter_upwards [hf] with z hz
    exact (hz.comp x hx.hasDerivAt).deriv
  rw [h.deriv]
  ring

end Billiards.ArcDensityTransport
