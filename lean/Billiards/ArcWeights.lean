-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcWeights
open Set

private lemma const_of_zero_deriv (I : Set ℝ) (hc : IsPreconnected I)
    (H : ℝ → ℝ) (hd : ∀ x ∈ I, HasDerivAt H 0 x)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : H x = H y := by
  have aux : ∀ a ∈ I, ∀ b ∈ I, a < b → H a = H b := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ I := hc.ordConnected.out ha hb
    have hdiff : DifferentiableOn ℝ H (Icc a b) := by
      intro t ht
      exact (hd t (hsub ht)).differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, hm⟩ := exists_deriv_eq_slope H hab hdiff.continuousOn
      (hdiff.mono Ioo_subset_Icc_self)
    rw [(hd t (hsub (Ioo_subset_Icc_self ht))).deriv] at hm
    have he : H b - H a = 0 * (b - a) :=
      (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hm.symm
    rw [zero_mul] at he
    exact (sub_eq_zero.mp he).symm
  rcases lt_trichotomy x y with h | h | h
  · exact aux x hx y hy h
  · rw [h]
  · exact (aux y hy x hx h).symm

private lemma analytic_inverse (G : ℝ → ℝ) (hG : ∀ x, AnalyticAt ℝ G x)
    (bG : Function.Bijective G) (dG : ∀ x, deriv G x ≠ 0) :
    ∀ y, AnalyticAt ℝ (Equiv.ofBijective G bG).symm y := by
  intro y
  obtain ⟨x, rfl⟩ := bG.2 y
  apply ((hG x).analyticAt_localInverse (dG x)).congr
  have hd : HasStrictDerivAt G (deriv G x) x := (hG x).hasStrictDerivAt
  filter_upwards [hd.eventually_right_inverse (dG x)] with z hz
  apply bG.1
  exact hz.trans ((Equiv.ofBijective G bG).apply_symm_apply z).symm

private lemma affine_bijective (F : ℝ → ℝ) (bF : Function.Bijective F)
    (c k : ℝ) (hc0 : c ≠ 0) :
    Function.Bijective (fun x => c * F x + k) := by
  constructor
  · intro x y h
    apply bF.1
    change c * F x + k = c * F y + k at h
    exact mul_left_cancel₀ hc0 (add_right_cancel h)
  · intro y
    obtain ⟨x, hx⟩ := bF.2 ((y - k) / c)
    refine ⟨x, ?_⟩
    change c * F x + k = y
    rw [hx, mul_comm c, div_mul_cancel₀ _ hc0, sub_add_cancel]

/-- Analytic changes of coordinates carrying one positive density to another. -/
theorem globalize (I : Set ℝ) (_ho : IsOpen I) (hc : IsPreconnected I) (hi : I.Nonempty)
    (p q : ℝ → ℝ) (hp : AnalyticOnNhd ℝ p I) (hq : AnalyticOnNhd ℝ q I)
    (F G : ℝ → ℝ) (hF : ∀ x, AnalyticAt ℝ F x) (hG : ∀ x, AnalyticAt ℝ G x)
    (bF : Function.Bijective F) (bG : Function.Bijective G)
    (dF : ∀ x, deriv F x ≠ 0) (dG : ∀ x, deriv G x ≠ 0)
    (c : ℝ) (hc0 : c ≠ 0)
    (hs : ∀ x ∈ I, deriv G (q x)*deriv q x = c*(deriv F (p x)*deriv p x)) :
    ∃ T : ℝ → ℝ, (∀ x, AnalyticAt ℝ T x) ∧ Function.Bijective T ∧
      (∀ x, deriv T x ≠ 0) ∧ ∀ x ∈ I, T (p x) = q x := by
  let H : ℝ → ℝ := fun x => G (q x) - c * F (p x)
  have hdH : ∀ x ∈ I, HasDerivAt H 0 x := by
    intro x hx
    have h₁ : HasDerivAt (G ∘ q) (deriv G (q x) * deriv q x) x :=
      (hG (q x)).differentiableAt.hasDerivAt.comp x
        (hq x hx).differentiableAt.hasDerivAt
    have h₂ : HasDerivAt (F ∘ p) (deriv F (p x) * deriv p x) x :=
      (hF (p x)).differentiableAt.hasDerivAt.comp x
        (hp x hx).differentiableAt.hasDerivAt
    have h := h₁.sub (h₂.const_mul c)
    rw [hs x hx, sub_self] at h
    exact h
  obtain ⟨a, ha⟩ := hi
  let k : ℝ := H a
  have hconst : ∀ x ∈ I, G (q x) - c * F (p x) = k := by
    intro x hx
    exact const_of_zero_deriv I hc H hdH hx ha
  let A : ℝ → ℝ := fun x => c * F x + k
  have hA : ∀ x, AnalyticAt ℝ A x := by
    intro x
    have h₁ : AnalyticAt ℝ (fun _ : ℝ => c) x := analyticAt_const
    have h₂ : AnalyticAt ℝ (fun _ : ℝ => k) x := analyticAt_const
    exact (h₁.mul (hF x)).add h₂
  have bA : Function.Bijective A := affine_bijective F bF c k hc0
  let e : ℝ ≃ ℝ := Equiv.ofBijective G bG
  let T : ℝ → ℝ := e.symm ∘ A
  have hinv : ∀ y, AnalyticAt ℝ e.symm y :=
    analytic_inverse G hG bG dG
  have hT : ∀ x, AnalyticAt ℝ T x := by
    intro x
    exact (hinv (A x)).comp (hA x)
  have hcomp : G ∘ T = A := by
    funext x
    exact e.apply_symm_apply (A x)
  refine ⟨T, hT, e.symm.bijective.comp bA, ?_, ?_⟩
  · intro x
    have hd : HasDerivAt (G ∘ T) (deriv G (T x) * deriv T x) x :=
      (hG (T x)).differentiableAt.hasDerivAt.comp x
        (hT x).differentiableAt.hasDerivAt
    rw [hcomp] at hd
    have hdA : HasDerivAt A (c * deriv F x) x :=
      ((hF x).differentiableAt.hasDerivAt.const_mul c).add_const k
    have he := hd.unique hdA
    intro hz
    rw [hz, mul_zero] at he
    exact mul_ne_zero hc0 (dF x) he.symm
  · intro x hx
    apply bG.1
    change (G ∘ T) (p x) = G (q x)
    rw [hcomp]
    change c * F (p x) + k = G (q x)
    rw [← hconst x hx]
    ring

end Billiards.ArcWeights
