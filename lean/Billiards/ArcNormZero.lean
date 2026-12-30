-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcNormZero
open Filter Topology

private lemma reassemble (f : ℝ → ℝ) (a : ℝ) (h : f a = 0) (z : ℝ) :
    f z = (z - a) * dslope f a z := by
  by_cases hz : z = a
  · simp [hz, h]
  · have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
    simp [dslope, hz, slope_def_field, h]; field_simp

private lemma factor_double_zero (f : ℝ → ℝ) (a : ℝ)
    (hf : AnalyticAt ℝ f a) (h0 : f a = 0) (h1 : deriv f a = 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧
      f = fun z => (z - a) ^ 2 * g z := by
  have hd : AnalyticAt ℝ (dslope f a) a := by
    apply AnalyticAt.dslope
    exact hf
  have hdd : AnalyticAt ℝ (dslope (dslope f a) a) a := by
    apply AnalyticAt.dslope
    exact hd
  have hd0 : dslope f a a = 0 := by
    simp [dslope, h1]
  refine ⟨dslope (dslope f a) a, hdd, ?_⟩
  funext z
  rw [reassemble f a h0 z, reassemble (dslope f a) a hd0 z]
  ring

private lemma square_derivative (a x : ℝ) :
    HasDerivAt (fun z : ℝ => (z - a) ^ 2) (2 * (x - a)) x := by
  have h : HasDerivAt (fun z : ℝ => z - a) 1 x :=
    (hasDerivAt_id' x).sub_const a
  have hmul := h.mul h
  simp only [one_mul, mul_one] at hmul
  simp only [pow_two, two_mul]
  exact hmul

private lemma second_derivative_factor (g : ℝ → ℝ) (a : ℝ)
    (hg : AnalyticAt ℝ g a) :
    deriv (deriv (fun z => (z - a) ^ 2 * g z)) a = 2 * g a := by
  have hd : deriv (fun z => (z - a) ^ 2 * g z) =ᶠ[𝓝 a]
      (fun z => 2 * (z - a) * g z + (z - a) ^ 2 * deriv g z) := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    exact ((square_derivative a z).mul hz.differentiableAt.hasDerivAt).deriv
  have hlin : HasDerivAt (fun z : ℝ => z - a) 1 a :=
    (hasDerivAt_id' a).sub_const a
  have hsecond : HasDerivAt
      (fun z => 2 * (z - a) * g z + (z - a) ^ 2 * deriv g z)
      (2 * g a) a := by
    have hsum :=
      ((hlin.const_mul (2 : ℝ)).mul hg.differentiableAt.hasDerivAt).add
        ((square_derivative a a).mul hg.deriv.differentiableAt.hasDerivAt)
    simp at hsum
    exact hsum
  exact (hsecond.congr_of_eventuallyEq hd).deriv

private lemma cancel_factors (x p q r : ℝ) :
    (x ^ 2 * p * (x ^ 2 * q)) ^ 2 / (x ^ 2 * r) ^ 3 =
      x ^ 2 * ((p * q) ^ 2 / r ^ 3) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hr : r = 0
  · simp [hr]
  field_simp

/-- A squared mixed density built from two double zeros of the
normal projections divided by the cube of squared length is analytic at coincidence. -/
theorem removable (P Q R : ℝ → ℝ) (a : ℝ)
    (hp : AnalyticAt ℝ P a) (hq : AnalyticAt ℝ Q a) (hr : AnalyticAt ℝ R a)
    (hp0 : P a = 0) (hq0 : Q a = 0) (hr0 : R a = 0)
    (hp1 : deriv P a = 0) (hq1 : deriv Q a = 0) (hr1 : deriv R a = 0)
    (hr2 : deriv (deriv R) a ≠ 0) :
    AnalyticAt ℝ (fun z => (P z * Q z)^2 / R z ^ 3) a := by
  obtain ⟨p, hap, ep⟩ := factor_double_zero P a hp hp0 hp1
  obtain ⟨q, haq, eq⟩ := factor_double_zero Q a hq hq0 hq1
  obtain ⟨r, har, er⟩ := factor_double_zero R a hr hr0 hr1
  have hrne : r a ≠ 0 := by
    intro h
    apply hr2
    rw [er, second_derivative_factor r a har, h, mul_zero]
  have heq : (fun z => (P z * Q z) ^ 2 / R z ^ 3) =
      (fun z => (z - a) ^ 2 * ((p z * q z) ^ 2 / r z ^ 3)) := by
    funext z
    rw [ep, eq, er]
    exact cancel_factors (z - a) (p z) (q z) (r z)
  rw [heq]
  have hlin : AnalyticAt ℝ (fun z : ℝ => z - a) a :=
    analyticAt_id.sub analyticAt_const
  exact (hlin.pow 2).mul
    (((hap.mul haq).pow 2).div (har.pow 3) (pow_ne_zero 3 hrne))

end Billiards.ArcNormZero
