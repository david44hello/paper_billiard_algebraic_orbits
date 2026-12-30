-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcSign
open Set
/-- A derivative with square equal to another derivative's square has
a fixed proportionality sign on a connected interval if neither vanishes. -/
theorem constant_sign (I : Set ℝ) (hc : IsPreconnected I) (hi : I.Nonempty)
    (u v : ℝ → ℝ) (hu : ContinuousOn u I) (hv : ContinuousOn v I)
    (hn : ∀ x ∈ I, u x ≠ 0) (he : ∀ x ∈ I, u x ^ 2 = v x ^ 2) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ x ∈ I, v x = c * u x := by
  let f : ℝ → ℝ := fun x => v x / u x
  have hf : ContinuousOn f I := hv.div hu hn
  have hs : ∀ x ∈ I, f x ^ 2 = 1 := by
    intro x hx
    change (v x / u x) ^ 2 = 1
    rw [div_pow, ← he x hx, div_self (pow_ne_zero 2 (hn x hx))]
  have hno : (0 : ℝ) ∉ f '' I := by
    rintro ⟨x, hx, hzero⟩
    have h := hs x hx
    rw [hzero] at h
    norm_num at h
  obtain ⟨a, ha⟩ := hi
  refine ⟨f a, hs a ha, ?_⟩
  intro x hx
  apply (div_eq_iff (hn x hx)).mp
  change f x = f a
  have hprod : (f x - f a) * (f x + f a) = 0 := by
    nlinarith [hs x hx, hs a ha]
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    apply hno
    rcases le_total (f x) 0 with hl | hl
    · exact hc.intermediate_value hx ha hf ⟨hl, by linarith⟩
    · exact hc.intermediate_value ha hx hf ⟨by linarith, hl⟩

end Billiards.ArcSign
