-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetAffine

/-- The common kernel of restriction of affine forms to two
distinct points of the two coordinate fibers is a line. -/
theorem one_dimension {K : Type} [Field K] (x y u v : K)
    (h : x ≠ u) (h' : y ≠ v)
    (a b c d e f : K)
    (ha : a*x+b*v+c=0) (hb : a*u+b*y+c=0)
    (hd : d*x+e*v+f=0) (he : d*u+e*y+f=0)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ t : K, d=t*a ∧ e=t*b ∧ f=t*c := by
  have hvy : v - y ≠ 0 := sub_ne_zero.mpr h'.symm
  have ha0 : a ≠ 0 := by
    intro hzero
    rw [hzero] at ha hb
    have hprod : b * (v - y) = 0 := by
      linear_combination ha - hb
    have hb0 : b = 0 := (mul_eq_zero.mp hprod).resolve_right hvy
    have hc0 : c = 0 := by
      simpa [hb0] using ha
    simp [hzero, hb0, hc0] at hn
  let t := d / a
  have hda : d = t * a := (div_mul_cancel₀ d ha0).symm
  rw [hda] at hd he
  have heb : e = t * b := by
    have hprod : (e - t * b) * (v - y) = 0 := by
      linear_combination hd - he - t * ha + t * hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hvy)
  refine ⟨t, hda, heb, ?_⟩
  rw [heb] at hd
  linear_combination hd - t * ha

end Billiards.JetAffine
