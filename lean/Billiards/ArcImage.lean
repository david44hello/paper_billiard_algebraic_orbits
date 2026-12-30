-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcImage
open Set Filter Topology

/-- An analytic identity true on a parametrized arc with nonvanishing derivative holds everywhere. -/
theorem propagate (p f g : ℝ → ℝ) (I : Set ℝ)
    (ho : IsOpen I) (hi : I.Nonempty) (hp : ∀ x ∈ I, deriv p x ≠ 0)
    (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (h : ∀ x ∈ I, f (p x) = g (p x)) : ∀ x, f x = g x := by
  obtain ⟨a, ha⟩ := hi
  have hd : DifferentiableAt ℝ p a := by
    by_contra hn
    exact hp a ha (deriv_zero_of_not_differentiableAt hn)
  have hc : Tendsto p (𝓝 a) (𝓝 (p a)) := hd.continuousAt
  have hfreq : ∃ᶠ y in 𝓝[≠] (p a), f y = g y := by
    intro hn
    have he := eventually_nhdsWithin_iff.mp hn
    have hloc : p =ᶠ[𝓝 a] fun _ => p a := by
      filter_upwards [ho.mem_nhds ha, hc.eventually he] with x hx hne
      by_contra hxa
      exact hne hxa (h x hx)
    have hz : HasDerivAt p 0 a :=
      (hasDerivAt_const a (p a)).congr_of_eventuallyEq hloc
    exact hp a ha hz.deriv
  exact fun x => congrFun (hf.eq_of_frequently_eq hg hfreq) x

end Billiards.ArcImage
