-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.ArcStatement
public import Billiards.ArcRemainder
public import Billiards.ArcTaylor
public import Billiards.ArcNormal
public import Billiards.ArcNormZero
public import Billiards.FirstSlope
public import Billiards.CrossSlope
public import Billiards.ArcDensityTransport
@[expose] public section

/-! The square of the mixed derivative is analytic in each variable at
every point of the closed oval, including across the diagonal. -/
noncomputable section
namespace Billiards.Arc
open Set Phase
variable (g : Curve)

def normal (x y : ℝ) := g.u x * (g.y y-g.y x) - g.v x * (g.x y-g.x x)

theorem velocity_norm (x : ℝ) : g.u x ^ 2 + g.v x ^ 2 ≠ 0 := g.regular x

theorem normal_pos {x y : ℝ} (hn : ¬Same x y) : 0 < normal g x y := by
  obtain ⟨n,h1,h2⟩ := ArcRemainder.proper_gap _ period_pos x y hn
  have hs := g.support x (y+n • period) h1 h2
  rw [g.yp.zsmul n y, g.xp.zsmul n y] at hs
  exact hs

theorem q_pos {x y : ℝ} (hn : ¬Same x y) : 0 < g.q x y := by
  have h := normal_pos g hn
  unfold Curve.q
  by_contra! he
  have hx : g.x y - g.x x = 0 := by nlinarith [sq_nonneg (g.y y-g.y x)]
  have hy : g.y y - g.y x = 0 := by nlinarith [sq_nonneg (g.x y-g.x x)]
  simp [normal,hx,hy] at h

theorem mixed_formula (x y : ℝ) :
    g.mixed x y = normal g x y * normal g y x / g.d x y ^ 3 := by
  have h := ArcNormal.mixed _ _ (g.u x) (g.v x) (g.u y) (g.v y) _ (g.dsq x y)
  unfold Curve.mixed Curve.proj normal
  convert h using 1 <;> ring

theorem mixed_pos {x y : ℝ} (hn : ¬Same x y) : 0 < g.mixed x y := by
  rw [mixed_formula]
  exact div_pos (mul_pos (normal_pos g hn) (normal_pos g (mt same_symm hn)))
    (pow_pos (Real.sqrt_pos.mpr (q_pos g hn)) _)

theorem mixed_zero {x y : ℝ} : g.mixed x y = 0 ↔ Same x y := by
  constructor
  · exact fun h => by_contra fun hn => (mixed_pos g hn).ne' h
  · intro h
    rw [mixed_formula]
    simp [normal,periodic_eq g.xp h,periodic_eq g.yp h]

theorem mixed_nonneg (x y : ℝ) : 0 ≤ g.mixed x y := by
  by_cases h : Same x y
  · exact ((mixed_zero g).mpr h).ge
  exact (mixed_pos g h).le

theorem mixed_periodic {x y : ℝ} (h : Same x y) (z : ℝ) :
    g.mixed z y = g.mixed z x := by
  simp only [Curve.mixed,Curve.proj,Curve.d,Curve.q,periodic_eq g.xp h,periodic_eq g.yp h,
    periodic_eq g.up h,periodic_eq g.vp h]

theorem u_analytic (x : ℝ) : AnalyticAt ℝ g.u x := by
  exact (g.xa x).deriv

theorem v_analytic (x : ℝ) : AnalyticAt ℝ g.v x := by
  exact (g.ya x).deriv

theorem square_analytic (a b : ℝ) : AnalyticAt ℝ (fun z => g.mixed a z ^ 2) b := by
  let P := normal g a
  let Q := fun z => g.u z * (g.y z-g.y a) - g.v z * (g.x z-g.x a)
  have hp : AnalyticAt ℝ P b :=
    (analyticAt_const.mul ((g.ya b).sub analyticAt_const)).sub
      (analyticAt_const.mul ((g.xa b).sub analyticAt_const))
  have hq : AnalyticAt ℝ Q b :=
    ((u_analytic g b).mul ((g.ya b).sub analyticAt_const)).sub
      ((v_analytic g b).mul ((g.xa b).sub analyticAt_const))
  have hr : AnalyticAt ℝ (g.q a) b :=
    (((g.xa b).sub analyticAt_const).pow 2).add (((g.ya b).sub analyticAt_const).pow 2)
  have he (z : ℝ) : g.mixed a z ^ 2 = (P z * Q z)^2 / g.q a z ^ 3 := by
    have hz : normal g z a = -Q z := by unfold normal Q; ring
    change g.mixed a z ^ 2 = (normal g a z * Q z)^2 / g.q a z ^ 3
    rw [mixed_formula,hz,mul_neg,div_pow,neg_sq,← g.dsq]
    ring
  simp_rw [he]
  by_cases h : Same a b
  · have hx := periodic_eq g.xp h
    have hy := periodic_eq g.yp h
    obtain ⟨h1,h2,h3,h4⟩ := ArcTaylor.diagonal_orders _ _ _ _ g.dx g.dy
      (fun x => (u_analytic g x).differentiableAt) (fun x => (v_analytic g x).differentiableAt)
      a b hx hy (periodic_eq g.up h) (periodic_eq g.vp h)
    refine ArcNormZero.removable P Q (g.q a) b hp hq hr ?_ ?_ ?_ h1 h2 h3 ?_
    · simp [P,normal,hx,hy]
    · simp [Q,hx,hy]
    · simp [Curve.q,hx,hy]
    · exact h4.trans_ne (mul_ne_zero (by norm_num) (velocity_norm g a))
  exact ((hp.mul hq).pow 2).div (hr.pow 3) (pow_ne_zero _ (q_pos g h).ne')

end Billiards.Arc
