-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.ArcTransport
public import Billiards.ArcIso
public import Billiards.ArcRectangle
public import Billiards.ArcNear
@[expose] public section

/-! Recovery of all distances and one rigid motion from the common
reparametrization. -/
noncomputable section
namespace Billiards.Arc
open Phase Set

theorem no_turn {a b : ℝ} (h : a < b) (h' : b < a+period) : ¬Same a b :=
  ArcNear.separated _ period_pos a b h.ne (by rw [abs_lt]; constructor <;> linarith [period_pos])

theorem preserve_turns {g h : Curve} {T : Change}
    (he : ∀ x y, g.mixed x y = h.mixed (T.f x) (T.f y) * deriv T.f x * deriv T.f y)
    (x y : ℝ) : Same x y ↔ Same (T.f x) (T.f y) := by
  rw [← mixed_zero g,← mixed_zero h,he]
  simp [mul_eq_zero,T.regular]

theorem d_cont (g : Curve) (x : ℝ) : Continuous (g.d x) :=
  (((g.xc.sub continuous_const).pow 2).add ((g.yc.sub continuous_const).pow 2)).sqrt

theorem d_second (g : Curve) (x y : ℝ) (hne : ¬Same x y) :
    HasDerivAt (g.d x) (g.first y x) y := by
  rw [show g.d x = (fun t => g.d t x) from funext (g.dflip x)]
  exact second_deriv g (mt same_symm hne)

theorem d_period (g : Curve) (x : ℝ) : Function.Periodic (g.d x) period := by
  intro y
  simp only [Curve.d,Curve.q,g.xp y,g.yp y]

theorem recover_distance {g h : Curve} {T : Change}
    (he : ∀ x y, g.mixed x y = h.mixed (T.f x) (T.f y) * deriv T.f x * deriv T.f y) :
    ∀ x y, g.d x y = h.d (T.f x) (T.f y) := by
  let H (x y) := g.d x y - h.d (T.f x) (T.f y)
  let K (x y) := g.first y x - h.first (T.f y) (T.f x) * deriv T.f y
  have hK (x y) (hne : ¬Same x y) : HasDerivAt (H x) (K x y) y :=
    (d_second g x y hne).sub
      ((d_second h _ _ (mt (preserve_turns he x y).mpr hne)).comp y
        (T.analytic y).differentiableAt.hasDerivAt)
  have hc (x) : Continuous (H x) :=
    (d_cont g x).sub ((d_cont h (T.f x)).comp
      (continuous_iff_continuousAt.mpr fun t => (T.analytic t).continuousAt))
  have hp (x) : Function.Periodic (H x) period := by
    intro y
    have hs : Same y (y+period) := ⟨1, by simp⟩
    unfold H
    rw [d_period g x y,periodic_eq (d_period h (T.f x)) ((preserve_turns he y _).mp hs)]
  have hsym (x y) : H x y = H y x := by unfold H; rw [g.dflip x y,h.dflip]
  have h0 (x) : H x x = 0 := by simp [H,Curve.d,Curve.q]
  have hm (x y : ℝ) (h1 : y < x) (h2 : x < y+period) :
      HasDerivAt (fun z => K z y) 0 x := by
    have hne := no_turn h1 h2
    have hder := (mixed_deriv g hne).sub
      (((mixed_deriv h (mt (preserve_turns he y x).mpr hne)).comp x
        (T.analytic x).differentiableAt.hasDerivAt).mul_const (deriv T.f y))
    rw [he y x, mul_right_comm (h.mixed _ _), sub_self] at hder
    exact hder
  intro x y
  exact sub_eq_zero.mp (ArcRectangle.rectangle _ period_pos H K hc hp hsym h0
    (fun a b h₁ h₂ => hK a b (no_turn h₁ h₂))
    (fun a b h₁ h₂ => hK a b (mt same_symm (no_turn h₁ h₂))) hm x y)

theorem ambient {g h : Curve} {T : Change}
    (hd : ∀ x y, g.d x y = h.d (T.f x) (T.f y)) :
    ∃ M, Isometry M ∧ (∀ x, M (point g x) = point h (T.f x)) ∧
      M '' Set.range (point g) = Set.range (point h) := by
  have hq (i j : ℝ) : (g.x i-g.x j)^2+(g.y i-g.y j)^2 =
      (h.x (T.f i)-h.x (T.f j))^2+(h.y (T.f i)-h.y (T.f j))^2 := by
    change g.q j i = h.q (T.f j) (T.f i)
    rw [← g.dsq, ← h.dsq, hd]
  obtain ⟨a,b,c,d,p,q,hac,hbd,ho,he⟩ :=
    ArcIso.planar_iso g.x g.y (fun i => h.x (T.f i)) (fun i => h.y (T.f i)) hq
  let M : ℝ × ℝ → ℝ × ℝ := fun z => (a*z.1+b*z.2+p,c*z.1+d*z.2+q)
  have heq (x : ℝ) : M (point g x) = point h (T.f x) :=
    Prod.ext (he x).1.symm (he x).2.symm
  refine ⟨M,⟨a,b,c,d,p,q,hac,hbd,ho,fun _ _ => rfl⟩, heq, ?_⟩
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(heq x).symm⟩
  rintro ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := T.bijective.surjective y
  exact ⟨_,⟨x,rfl⟩,heq x⟩

end Billiards.Arc
