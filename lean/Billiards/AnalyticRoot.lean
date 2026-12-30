-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.AnalyticRoot
open Set
open scoped Topology

/-- Square roots of positive real analytic functions are analytic. -/
theorem analytic_root {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x)
    (hx : 0 < f x) : AnalyticAt ℝ (fun t => Real.sqrt (f t)) x := by
  have hpos : ∀ᶠ t in 𝓝 x, 0 < f t :=
    hf.continuousAt.eventually (Ioi_mem_nhds hx)
  have hlog : AnalyticAt ℝ (fun t => Real.log (f t)) x :=
    hf.log hx
  have hm : AnalyticAt ℝ
      (fun t => Real.log (f t) * (1 / 2 : ℝ)) x :=
    hlog.mul (analyticAt_const :
      AnalyticAt ℝ (fun _ : ℝ => (1 / 2 : ℝ)) x)
  have he : AnalyticAt ℝ
      (fun t => Real.exp (Real.log (f t) * (1 / 2 : ℝ))) x := by
    exact hm.rexp
  refine he.congr ?_
  filter_upwards [hpos] with t ht
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

end Billiards.AnalyticRoot
