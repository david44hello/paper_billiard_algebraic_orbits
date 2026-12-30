-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcRectangle
open Set

private lemma eq_of_hasDerivAt_zero {a b : ℝ} (f : ℝ → ℝ)
    (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  have hdiff : DifferentiableOn ℝ f (Ioo a b) := by
    intro t ht
    exact (hf t ht).differentiableAt.differentiableWithinAt
  obtain ⟨c, hci, he⟩ := exists_deriv_eq_slope (f := f) hab hc hdiff
  rw [(hf c hci).deriv] at he
  have he' : (0 : ℝ) = (f b - f a) / (b - a) := by
    simpa only [slope_def_field] using he
  have hz := (eq_div_iff (sub_pos.mpr hab).ne').mp he'
  linarith

/-- Vanishing mixed derivative away from the diagonal and periodic symmetry
force a distance difference which is zero on the diagonal to vanish. -/
theorem rectangle (L : ℝ) (hl : 0 < L) (H K : ℝ → ℝ → ℝ)
    (hcp : ∀ x, Continuous (H x))
    (hp : ∀ x, Function.Periodic (H x) L)
    (hs : ∀ x y, H x y = H y x) (hd : ∀ x, H x x = 0)
    (_hk : ∀ x y, x < y → y < x+L → HasDerivAt (H x) (K x y) y)
    (hk' : ∀ x y, y < x → x < y+L → HasDerivAt (H x) (K x y) y)
    (hm : ∀ x y, y < x → x < y+L → HasDerivAt (fun z => K z y) 0 x) :
    ∀ x y, H x y = 0 := by
  have hlocal : ∀ x y : ℝ, x < y → y < x + L → H x y = 0 := by
    intro x y hxy hyL
    have hK : ∀ t ∈ Ioo x y, K (x + L) t = K y t := by
      intro t ht
      have hder : ∀ u ∈ Icc y (x + L),
          HasDerivAt (fun z => K z t) 0 u := by
        intro u hu
        apply hm u t
        · exact lt_of_lt_of_le ht.2 hu.1
        · linarith only [hu.2, ht.1]
      apply eq_of_hasDerivAt_zero (fun z => K z t) hyL
      · intro u hu
        exact (hder u hu).continuousAt.continuousWithinAt
      · intro u hu
        exact hder u ⟨hu.1.le, hu.2.le⟩
    have hdiff : H y y - H (x + L) y = H y x - H (x + L) x := by
      apply eq_of_hasDerivAt_zero (fun t => H y t - H (x + L) t) hxy
      · exact ((hcp y).sub (hcp (x + L))).continuousOn
      · intro t ht
        have h₁ := hk' y t ht.2 (by linarith only [hyL, ht.1])
        have h₂ := hk' (x + L) t
          (by linarith only [ht.2, hyL]) (by linarith only [ht.1])
        rw [hK t ht] at h₂
        have hsub := h₁.sub h₂
        rw [sub_self] at hsub
        exact hsub
    have hper₁ : H (x + L) y = H y x :=
      (hs (x + L) y).trans (hp y x)
    have hper₂ : H (x + L) x = 0 :=
      (hs (x + L) x).trans ((hp x x).trans (hd x))
    rw [hd y, hper₁, hper₂] at hdiff
    rw [hs x y]
    linarith
  intro x y
  let n : ℤ := ⌊(y - x) / L⌋
  have hn₁ : (n : ℝ) * L ≤ y - x :=
    (le_div_iff₀ hl).mp (Int.floor_le ((y - x) / L))
  have hn₂ : y - x < ((n : ℝ) + 1) * L :=
    (div_lt_iff₀ hl).mp (Int.lt_floor_add_one ((y - x) / L))
  let z := y - n • L
  have hz₁ : x ≤ z := by
    dsimp only [z]
    rw [zsmul_eq_mul]
    linarith only [hn₁]
  have hz₂ : z < x + L := by
    dsimp only [z]
    rw [zsmul_eq_mul]
    linarith only [hn₂]
  have hper : H x y = H x z := by
    simpa only [z, sub_add_cancel] using (hp x).zsmul n z
  rw [hper]
  rcases eq_or_lt_of_le hz₁ with he | he
  · rw [← he]
    exact hd x
  · exact hlocal x z he hz₂

end Billiards.ArcRectangle
