-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.ArcAnchor
public import Billiards.AnchorPrimitive
public import Billiards.ArcReconstruct
@[expose] public section

/-! Direct proof of Corollary 22.1 by two reference points. Only the
mixed distance derivative is used. No jet reconstruction is assumed. -/
noncomputable section
namespace Billiards.Arc
open Phase Set

def weight (g : Curve) (q : ℝ → ℝ) (a b x : ℝ) :=
  Real.sqrt ((g.mixed x (q a))^2 * (deriv q a)^2 + (g.mixed x (q b))^2 * (deriv q b)^2)

theorem weight_square (g : Curve) (q : ℝ → ℝ) (a b x : ℝ) :
    weight g q a b x ^ 2 =
      g.mixed x (q a)^2 * deriv q a^2 + g.mixed x (q b)^2 * deriv q b^2 :=
  Real.sq_sqrt (by positivity)

theorem weight_period (g : Curve) (q : ℝ → ℝ) (a b : ℝ) :
    Function.Periodic (weight g q a b) period := by
  intro x
  have h : Same x (x+period) := ⟨1,by simp⟩
  unfold weight
  rw [g.mixed_flip (x+period) (q a),g.mixed_flip (x+period) (q b),
    mixed_periodic g h, mixed_periodic g h, g.mixed_flip (q a), g.mixed_flip (q b)]

theorem weight_properties (g : Curve) (q : ℝ → ℝ) (a b : ℝ)
    (ha : deriv q a ≠ 0) (hb : deriv q b ≠ 0) (hn : ¬Same (q a) (q b)) :
    (∀ x, AnalyticAt ℝ (weight g q a b) x) ∧ ∀ x, 0 < weight g q a b x := by
  let f (x : ℝ) := (g.mixed x (q a))^2 * (deriv q a)^2 +
    (g.mixed x (q b))^2 * (deriv q b)^2
  have hpos (x) : 0 < f x := by
    unfold f
    by_cases h : Same x (q a)
    · have h' : ¬ Same x (q b) := fun hh => hn (same_trans (same_symm h) hh)
      exact add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (sq_pos_of_pos (mixed_pos g h')) (sq_pos_of_ne_zero hb))
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sq_pos_of_pos (mixed_pos g h)) (sq_pos_of_ne_zero ha)) (by positivity)
  have han (x) : AnalyticAt ℝ f x :=
    ((square_left g x (q a)).mul analyticAt_const).add ((square_left g x (q b)).mul analyticAt_const)
  exact ⟨fun x => AnalyticRoot.analytic_root (han x) (hpos x),fun x => Real.sqrt_pos.mpr (hpos x)⟩

/-- Two nearby reference points give a globally positive analytic density.
Its primitive uniquely continues the given local correspondence. -/
theorem extend_first {g h : Curve} {I J : Set ℝ} {p q r s : ℝ → ℝ}
    (hi : IsOpen I) (ci : IsPreconnected I) (ni : I.Nonempty)
    (hj : IsOpen J) (nj : J.Nonempty)
    (hp : Regular I p) (hq : Regular J q) (hr : Regular I r) (hs : Regular J s)
    (hc : Corresponds g h I J p q r s) :
    ∃ T : Change, MatchesOn T I p r := by
  obtain ⟨a,ha,b,hb,h₁,h₂⟩ := ArcAnchor.anchors _ period_pos _ hj nj q s hq.2 hs.2
  obtain ⟨hf,pf⟩ := weight_properties g q a b (hq.2 _ ha) (hq.2 _ hb)
    (ArcNear.separated _ period_pos _ _ h₁.1 h₁.2)
  obtain ⟨hg,pg⟩ := weight_properties h s a b (hs.2 _ ha) (hs.2 _ hb)
    (ArcNear.separated _ period_pos _ _ h₂.1 h₂.2)
  refine extend_normalized hi ci ni hp hr _ _ hf hg (weight_period _ _ _ _)
    (weight_period _ _ _ _) pf pg ?_
  intro x hx
  rw [mul_pow,mul_pow,weight_square,weight_square]
  have hu := congrArg (fun t : ℝ => t^2) (hc x hx a ha)
  have hv := congrArg (fun t : ℝ => t^2) (hc x hx b hb)
  linear_combination hu + hv

/-- First match both pairs over the rectangle of agreement. -/
theorem on_rectangle :
  ∀ (g h : Curve) (I J : Set ℝ) (p q r s : ℝ → ℝ),
    IsOpen I → IsPreconnected I → I.Nonempty →
    IsOpen J → IsPreconnected J → J.Nonempty →
    Regular I p → Regular J q → Regular I r → Regular J s →
    Apart g I J p q → Apart h I J r s →
    (∀ x ∈ I, ∀ y ∈ J, density g p q x y = density h r s x y) →
    Matches g h I J p q r s := by
  intro g h I J p q r s hi ci ni hj cj nj hp hq hr hs hg hh he
  have hc : Corresponds g h I J p q r s := by
    intro x hx y hy
    rw [← transform g hj hp hq hg hx hy, ← transform h hj hr hs hh hx hy]
    exact he x hx y hy
  obtain ⟨T,ht⟩ := extend_first hi ci ni hj nj hp hq hr hs hc
  obtain ⟨U,hu⟩ := extend_first hj cj nj hi ni hq hp hs hr (swap hc)
  obtain ⟨hcong,hk⟩ := one_change (extend_both hi hj ni nj hp hq hc ht hu)
  obtain ⟨M,hm,hpnt,hall⟩ := ambient (recover_distance hk)
  refine ⟨M,hm,?_,?_,hall⟩
  · intro x hx
    rw [hpnt,ht x hx]
  · intro y hy
    rw [hpnt,← hu y hy]
    exact (same_point h (hcong _)).symm

theorem restrict_regular {p : ℝ → ℝ} {I U : Set ℝ} (hp : Regular I p) (hu : U ⊆ I) :
    Regular U p :=
  ⟨fun x hx => hp.1 x (hu hx), fun x hx => hp.2 x (hu hx)⟩

/-- Extend the pointwise matching by the same affine map along the parameter interval. -/
theorem extend_match {g h : Curve} {p r : ℝ → ℝ} {I U : Set ℝ}
    {M : ℝ × ℝ → ℝ × ℝ} (hm : Isometry M)
    (ci : IsPreconnected I) (hp : Regular I p) (hr : Regular I r)
    (ho : IsOpen U) (hn : U.Nonempty) (hu : U ⊆ I)
    (he : ∀ x ∈ U, M (point g (p x)) = point h (r x)) :
    ∀ x ∈ I, M (point g (p x)) = point h (r x) := by
  obtain ⟨t, ht⟩ := hn
  have hleft : AnalyticOnNhd ℝ (fun x => M (point g (p x))) I := by
    obtain ⟨a,b,c,d,u,v,_,_,_,hmxy⟩ := hm
    simp only [point, hmxy]
    intro x hx
    have h₁ := (g.xa (p x)).comp (f := p) (hp.1 x hx)
    have h₂ := (g.ya (p x)).comp (f := p) (hp.1 x hx)
    exact (((analyticAt_const.mul h₁).add (analyticAt_const.mul h₂)).add analyticAt_const).prod
      (((analyticAt_const.mul h₁).add (analyticAt_const.mul h₂)).add analyticAt_const)
  have hright : AnalyticOnNhd ℝ (fun x => point h (r x)) I := by
    intro x hx
    exact ((h.xa (r x)).comp (f := r) (hr.1 x hx)).prod ((h.ya (r x)).comp (f := r) (hr.1 x hx))
  intro x hx
  refine hleft.eqOn_of_preconnected_of_eventuallyEq hright ci (hu ht) ?_ hx
  filter_upwards [ho.mem_nhds ht] with z hz
  exact he z hz

/-- Corollary 22.1. On each closed strictly convex regular real analytic plane oval take
two disjoint open arcs. Corresponding arcs have the same nonempty open parameter
interval. All four lifts are analytic with nowhere-zero derivative there.
If the signed mixed derivatives of distance agree on any nonempty open
subrectangle, one Euclidean isometry matches both pairs on the full intervals
and maps the first oval onto the second. -/
theorem corollary_22_1 :
  ∀ (g h : Curve) (I J : Set ℝ) (p q r s : ℝ → ℝ),
    IsOpen I → IsConnected I → IsOpen J → IsConnected J →
    Regular I p → Regular J q → Regular I r → Regular J s →
    Apart g I J p q → Apart h I J r s →
    (∃ U V : Set ℝ, IsOpen U ∧ IsConnected U ∧ U ⊆ I ∧
      IsOpen V ∧ IsConnected V ∧ V ⊆ J ∧
      ∀ x ∈ U, ∀ y ∈ V, density g p q x y = density h r s x y) →
    Matches g h I J p q r s := by
  intro g h I J p q r s _ ci _ cj hp hq hr hs hg hh he
  obtain ⟨U,V,ou,cu,su,ov,cv,sv,he⟩ := he
  obtain ⟨M,hm,hu,hv,hall⟩ := on_rectangle g h U V p q r s
    ou cu.isPreconnected cu.nonempty ov cv.isPreconnected cv.nonempty
    (restrict_regular hp su) (restrict_regular hq sv)
    (restrict_regular hr su) (restrict_regular hs sv)
    (fun x hx y hy => hg x (su hx) y (sv hy))
    (fun x hx y hy => hh x (su hx) y (sv hy)) he
  exact ⟨M,hm,extend_match hm ci.isPreconnected hp hr ou cu.nonempty su hu,
    extend_match hm cj.isPreconnected hq hs ov cv.nonempty sv hv,hall⟩

end Billiards.Arc
