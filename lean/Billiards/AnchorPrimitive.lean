-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.IntervalIntegral
public import Billiards.ArcNormalize
public import Billiards.ArcWeights
public import Billiards.ArcSign
public import Billiards.ArcTransport
public import Billiards.AnalyticRoot
@[expose] public section

/-! Analytic reparametrization by a positive periodic density. The integration
argument uses Tau Ceti's interval integral theorem. See also the primitive
argument in the formalization of arXiv:2603.03943, AnalyticClasses. -/
noncomputable section
namespace Billiards.Arc
open Set Phase

theorem primitive (f F : ℝ → ℝ) (hf : ∀ x, AnalyticAt ℝ f x)
    (h : ∀ x, HasDerivAt F (f x) x) (x : ℝ) : AnalyticAt ℝ F x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  let R (t : ℝ) := t • ContinuousLinearMap.id ℝ ℝ
  have hR : ContinuousOn R (Icc 0 1) := by unfold R; fun_prop
  have normR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖R t‖ ≤ 1 := by
    unfold R
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, ContinuousLinearMap.norm_id, mul_one]
    exact ht.2
  have hA := (hf x).intervalIntegral_comp hR normR
  have ht : AnalyticAt ℝ (fun z => F x + (z-x) * ∫ t in (0 : ℝ)..1, f (x + R t (z-x))) x :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hA)
  apply ht.congr
  refine Filter.Eventually.of_forall fun z => ?_
  have hv : ∀ t, f (x + R t (z-x)) = f (x + (z-x) * t) :=
    fun t => by simp [R, mul_comm]
  simp_rw [hv]
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero,
    mul_one, add_sub_cancel]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y) (hc.intervalIntegrable x z)]
  ring

theorem coordinate (f : ℝ → ℝ) (hf : ∀ x, AnalyticAt ℝ f x)
    (hp : Function.Periodic f period) (hpos : ∀ x, 0 < f x) :
    ∃ F : ℝ → ℝ, Function.Bijective F ∧ (∀ x, AnalyticAt ℝ F x) ∧ (∀ x, deriv F x = f x) := by
  obtain ⟨F,b,h⟩ := ArcNormalize.monotone_primitive _ period_pos f
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt) hp hpos
  exact ⟨F,b,primitive f F hf h,fun x => (h x).deriv⟩

theorem extend_normalized {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I) (hn : I.Nonempty)
    {p r : ℝ → ℝ} (hp : Regular I p) (hr : Regular I r)
    (f g : ℝ → ℝ) (hf : ∀ x, AnalyticAt ℝ f x) (hg : ∀ x, AnalyticAt ℝ g x)
    (pf : Function.Periodic f period) (pg : Function.Periodic g period)
    (posf : ∀ x, 0 < f x) (posg : ∀ x, 0 < g x)
    (he : ∀ x ∈ I, (f (p x)*deriv p x)^2 = (g (r x)*deriv r x)^2) :
    ∃ T : Change, MatchesOn T I p r := by
  have h₁ : ContinuousOn (fun x => f (p x)*deriv p x) I := by
    intro x hx
    exact (((hf _).comp (f := p) (hp.1 x hx)).mul (hp.1 x hx).deriv).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fun x => g (r x)*deriv r x) I := by
    intro x hx
    exact (((hg _).comp (f := r) (hr.1 x hx)).mul (hr.1 x hx).deriv).continuousAt.continuousWithinAt
  obtain ⟨c,hc2,heq⟩ := ArcSign.constant_sign I hc hn _ _ h₁ h₂
    (fun x hx => mul_ne_zero (posf _).ne' (hp.2 x hx)) he
  have hc0 : c ≠ 0 := by intro he'; rw [he'] at hc2; norm_num at hc2
  obtain ⟨F,bF,hF,dF⟩ := coordinate f hf pf posf
  obtain ⟨G,bG,hG,dG⟩ := coordinate g hg pg posg
  have hF0 (x) : deriv F x ≠ 0 := (dF x).trans_ne (posf x).ne'
  have hG0 (x) : deriv G x ≠ 0 := (dG x).trans_ne (posg x).ne'
  obtain ⟨T,hta,htb,htd,hte⟩ := ArcWeights.globalize I ho hc hn p r hp.1 hr.1
    F G hF hG bF bG hF0 hG0 c hc0 (fun x hx => by rw [dG,dF]; exact heq x hx)
  exact ⟨⟨T,hta,htb,htd⟩,hte⟩

end Billiards.Arc
