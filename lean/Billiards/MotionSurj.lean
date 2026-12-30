-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.MotionWindow
public import Billiards.Chords
@[expose] public section

noncomputable section
namespace Billiards.Motion
open Set Filter Topology

open Phase Chords

/-! A quadratic circle equation describes the whole oval image. -/
def OnCircle (g : Curve) := ∃ x y k : ℝ, ∀ t, (g.x t-x)^2 + (g.y t-y)^2 = k

variable {g : Curve} {x y k : ℝ}

private theorem chord_length
    (h : ∀ t, (g.x t-x)^2 + (g.y t-y)^2 = k) {t : ℝ} (ht : t ∈ localArc 0) :
    gapD g 0 t + 2*((g.x 0-x)*ex g 0 t+(g.y 0-y)*ey g 0 t) = 0 := by
  rcases eq_or_ne t 0 with rfl|hnt
  · have hc : (fun s => (g.x s-x)^2+(g.y s-y)^2) = fun _ => k := funext h
    have hd := (((g.dx 0).sub_const x).pow 2).add (((g.dy 0).sub_const y).pow 2)
    have he := hd.deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
    change deriv (fun s => (g.x s-x)^2+(g.y s-y)^2) 0 = _ at he
    rw [hc,deriv_const] at he
    unfold gapD ex ey
    rw [sub_self,zero_mul,zero_add,dslope_same,dslope_same,(g.dx 0).deriv,(g.dy 0).deriv]
    have h0 := (speed_pos g ht).ne'
    field_simp
    linarith
  obtain ⟨hx,hy⟩ := displacement g ht
  have hd : gapD g 0 t ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hnt) (speed_pos g ht).ne'
  have he := sq_gapD g ht
  rw [g.dsq, Curve.q] at he
  apply mul_left_cancel₀ hd
  linear_combination h t - h 0 + he + 2*(g.x 0-x)*hx + 2*(g.y 0-y)*hy

private theorem hit_circle
    (h : ∀ t, (g.x t-x)^2 + (g.y t-y)^2 = k)
    (u v : ℝ) (hp : (u-x)^2+(v-y)^2 = k) :
    ∃ t, g.x t = u ∧ g.y t = v := by
  have h0 : (0:ℝ) ∈ small 0 := by constructor <;> linarith [period_pos]
  obtain ⟨t,ht,hz⟩ := (axis g 0 0 h0).zero (v-g.y 0) (-(u-g.x 0))
  have ha := large_local h0 ht
  change ex g 0 t * (v-g.y 0) + ey g 0 t * (-(u-g.x 0)) = 0 at hz
  let d := ex g 0 t * (u-g.x 0) + ey g 0 t * (v-g.y 0)
  have hx : d*ex g 0 t = u-g.x 0 := by
    unfold d
    linear_combination (u-g.x 0)*unit g ha + ey g 0 t*hz
  have hy : d*ey g 0 t = v-g.y 0 := by
    unfold d
    linear_combination (v-g.y 0)*unit g ha - ex g 0 t*hz
  have hdist : d^2 = (u-g.x 0)^2+(v-g.y 0)^2 := by
    rw [← hx, ← hy, mul_pow, mul_pow, ← mul_add, unit g ha,mul_one]
  have hfactor : d * (d-gapD g 0 t) = 0 := by
    linear_combination hp - h 0 + hdist + 2*(g.x 0-x)*hx + 2*(g.y 0-y)*hy -
      d * chord_length h ha
  rcases mul_eq_zero.mp hfactor with he|he
  · rw [he,zero_mul] at hx hy
    exact ⟨0, by linarith,by linarith⟩
  obtain ⟨h1,h2⟩ := displacement g ha
  rw [sub_eq_zero.mp he] at hx hy
  exact ⟨t,by linarith,by linarith⟩

theorem isCircle (hc : OnCircle g) : IsCircle g := by
  obtain ⟨x,y,k,h⟩ := hc
  have hk : 0 < k := by
    by_contra! hneg
    have hh (t) : g.x t = x ∧ g.y t = y :=
      ⟨by nlinarith [h t,sq_nonneg (g.y t-y)],by nlinarith [h t,sq_nonneg (g.x t-x)]⟩
    have hz := Arc.q_pos g (Arc.no_turn (a := 0) (b := period/2)
      (by linarith [period_pos]) (by linarith [period_pos]))
    simp only [Curve.q, (hh _).1,(hh _).2,sub_self, zero_pow (by decide : 2 ≠ 0),
      add_zero,lt_self_iff_false] at hz
  let c : ℂ := ⟨x,y⟩
  have hd (z : ℂ) : dist z c = Real.sqrt k ↔ (z.re-x)^2 + (z.im-y)^2 = k := by
    simp only [dist_eq_norm, Complex.norm_def,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      c, ← sq]
    exact Real.sqrt_inj (by positivity) hk.le
  refine ⟨c,Real.sqrt k,Real.sqrt_pos.mpr hk,?_⟩
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact (hd _).mpr (h s)
  · intro hz
    obtain ⟨t,hx,hy⟩ := hit_circle h z.re z.im ((hd z).mp hz)
    exact ⟨t,Complex.ext hx hy⟩

end Billiards.Motion
