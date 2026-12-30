-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetConstRatio

open Filter Set Topology
/-- A fraction of analytic functions with derivative zero is constant. -/
theorem ratio (f g : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (hn : ∃ a, g a ≠ 0)
    (hd : ∀ t, deriv f t * g t = f t * deriv g t) :
    ∃ c : ℂ, ∀ t, f t = c * g t := by
  obtain ⟨a, ha⟩ := hn
  have hmem : {t | g t ≠ 0} ∈ 𝓝 a :=
    (hg a (mem_univ a)).continuousAt.eventually_ne ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let q : ℝ → ℂ := f / g
  have hq : ∀ t ∈ Metric.ball a r, HasDerivAt q 0 t := by
    intro t ht
    have hgt : g t ≠ 0 := hball ht
    have hdiv := (hf t (mem_univ t)).differentiableAt.hasDerivAt.div
      (hg t (mem_univ t)).differentiableAt.hasDerivAt hgt
    simp only [hd t, sub_self, zero_div] at hdiv
    exact hdiv
  have hlocal : f =ᶠ[𝓝 a] (fun t => q a * g t) := by
    filter_upwards [Metric.ball_mem_nhds a hr] with t ht
    have hle := (convex_ball a r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := q) (f' := fun _ => (0 : ℂ)) (C := 0)
      (fun x hx => (hq x hx).hasDerivWithinAt)
      (fun _ _ => by simp)
      (Metric.mem_ball_self hr) ht
    have hconst : q t = q a := by
      simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hle
    exact (div_eq_iff (show g t ≠ 0 from hball ht)).mp hconst
  have hc : AnalyticOnNhd ℝ (fun t => q a * g t) univ := by
    intro t ht
    exact analyticAt_const.mul (hg t ht)
  refine ⟨q a, ?_⟩
  intro t
  exact congrFun (hf.eq_of_eventuallyEq hc hlocal) t

end Billiards.JetConstRatio
