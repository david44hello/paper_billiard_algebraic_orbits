-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.ArcKernel
public import Billiards.ArcImage
public import Billiards.ArcLift
public import Billiards.ArcSymmetrize
@[expose] public section

/-! Coordinate transformation and separate analytic continuation. -/
noncomputable section
namespace Billiards.Arc
open Phase Set Filter Topology

variable (g : Curve)

theorem second_deriv {a b : ℝ} (hn : ¬Same a b) :
    HasDerivAt (fun z => g.d z b) (g.first a b) a :=
  FirstSlope.first _ _ _ _ _ _ (g.dx _) (g.dy _) (q_pos g hn)

theorem mixed_deriv {a b : ℝ} (hn : ¬Same a b) :
    HasDerivAt (g.first a) (g.mixed a b) b := by
  have hh := CrossSlope.cross _ _ a b (g.u a) (g.v a) _ _ (g.dx _) (g.dy _) (q_pos g hn)
  convert hh using 1 <;> try rfl
  unfold Curve.mixed Curve.proj Curve.d Curve.q
  ring

theorem transform {I J : Set ℝ} {p q : ℝ → ℝ} (hj : IsOpen J)
    (hp : Regular I p) (hq : Regular J q) (hd : Apart g I J p q)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    density g p q x y = g.mixed (p x) (q y) * deriv p x * deriv q y := by
  refine ArcDensityTransport.transformed g.d g.first g.mixed p q x y
    (hp.1 x hx).differentiableAt (hq.1 y hy).differentiableAt ?_
    (mixed_deriv g (apart_ne hd hx hy))
  filter_upwards [hj.mem_nhds hy] with t ht
  exact second_deriv g (apart_ne hd hx ht)

def Corresponds (g h : Curve) (I J : Set ℝ) (p q r s : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, g.mixed (p x) (q y) * deriv p x * deriv q y =
    h.mixed (r x) (s y) * deriv r x * deriv s y

theorem swap {g h : Curve} {I J : Set ℝ} {p q r s : ℝ → ℝ}
    (hc : Corresponds g h I J p q r s) : Corresponds g h J I q p s r := by
  intro y hy x hx
  rw [g.mixed_flip,h.mixed_flip,mul_right_comm,mul_right_comm (h.mixed _ _)]
  exact hc x hx y hy

structure Change where
  f : ℝ → ℝ
  analytic : ∀ x, AnalyticAt ℝ f x
  bijective : Function.Bijective f
  regular : ∀ x, deriv f x ≠ 0

def MatchesOn (T : Change) (I : Set ℝ) (p r : ℝ → ℝ) := ∀ x ∈ I, T.f (p x) = r x

theorem change_deriv {T : Change} {I : Set ℝ} {p r : ℝ → ℝ} (h : MatchesOn T I p r)
    (hi : IsOpen I) (hp : Regular I p) {x : ℝ} (hx : x ∈ I) :
    deriv r x = deriv T.f (p x) * deriv p x := by
  have he : r =ᶠ[𝓝 x] T.f ∘ p := by
    filter_upwards [hi.mem_nhds hx] with z hz
    exact (h z hz).symm
  exact he.deriv_eq.trans (((T.analytic _).differentiableAt.hasDerivAt.comp x
    (hp.1 x hx).differentiableAt.hasDerivAt).deriv)

theorem square_left (x y : ℝ) : AnalyticAt ℝ (fun z => g.mixed z y ^ 2) x := by
  have h : (fun z => g.mixed z y ^ 2) = fun z => g.mixed y z ^ 2 :=
    funext fun z => by rw [g.mixed_flip z y]
  rw [h]
  exact square_analytic g y x

def transformed (g : Curve) (T U : Change) (x y : ℝ) :=
  g.mixed (T.f x) (U.f y)^2 * deriv T.f x ^ 2 * deriv U.f y ^ 2

theorem extend_both {g h : Curve} {I J : Set ℝ} {p q r s : ℝ → ℝ}
    (hi : IsOpen I) (hj : IsOpen J) (ni : I.Nonempty) (nj : J.Nonempty)
    (hp : Regular I p) (hq : Regular J q) (hc : Corresponds g h I J p q r s)
    {T U : Change} (ht : MatchesOn T I p r) (hu : MatchesOn U J q s) :
    ∀ x y, g.mixed x y ^ 2 = transformed h T U x y := by
  have eq (x) (hx : x ∈ I) (y) (hy : y ∈ J) :
      g.mixed (p x) (q y)^2 = transformed h T U (p x) (q y) := by
    have he := hc x hx y hy
    rw [← ht x hx, ← hu y hy, change_deriv ht hi hp hx, change_deriv hu hj hq hy] at he
    have hf : g.mixed (p x) (q y) =
        h.mixed (T.f (p x)) (U.f (q y)) * deriv T.f (p x) * deriv U.f (q y) := by
      apply mul_right_cancel₀ (hq.2 y hy)
      apply mul_right_cancel₀ (hp.2 x hx)
      linear_combination he
    simp only [transformed,hf,mul_pow]
  have hfirst (y) (hy : y ∈ J) :
      ∀ x, g.mixed x (q y)^2 = transformed h T U x (q y) := by
    apply ArcImage.propagate p (fun x => g.mixed x (q y)^2)
      (fun x => transformed h T U x (q y)) I hi ni hp.2
    · exact fun x _ => square_left g x _
    · intro x _
      exact (((square_left h (T.f x) (U.f (q y))).comp (f := T.f) (T.analytic x)).mul
        ((T.analytic x).deriv.pow 2)).mul analyticAt_const
    · exact fun x hx => eq x hx y hy
  intro x
  apply ArcImage.propagate q (fun y => g.mixed x y^2)
    (transformed h T U x) J hj nj hq.2
  · exact fun y _ => square_analytic g x y
  · intro y _
    exact (((square_analytic h (T.f x) (U.f y)).comp (f := U.f) (U.analytic y)).mul
      analyticAt_const).mul ((U.analytic y).deriv.pow 2)
  · exact fun y hy => hfirst y hy x

theorem one_change {g h : Curve} {T U : Change}
    (he : ∀ x y, g.mixed x y ^ 2 = transformed h T U x y) :
    (∀ x, Same (T.f x) (U.f x)) ∧
    (∀ x y, g.mixed x y = h.mixed (T.f x) (T.f y) * deriv T.f x * deriv T.f y) := by
  have hsame (x) : Same (T.f x) (U.f x) := by
    have hh := he x x
    rw [(mixed_zero g).mpr (same_refl _),zero_pow (by decide : 2 ≠ 0)] at hh
    apply (mixed_zero h).mp
    by_contra hn
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 2 (T.regular x)))
      (pow_ne_zero 2 (U.regular x)) hh.symm
  refine ⟨hsame, ArcSymmetrize.signed g.mixed h.mixed T.f
    (mixed_nonneg g) (mixed_nonneg h) T.analytic T.regular ?_⟩
  have hd := ArcLift.same_derivative _ period_pos U.f T.f
    (continuous_iff_continuousAt.mpr fun z => (U.analytic z).continuousAt)
    (continuous_iff_continuousAt.mpr fun z => (T.analytic z).continuousAt) hsame
  intro x y
  rw [he,transformed,mixed_periodic h (hsame y),hd]

end Billiards.Arc
