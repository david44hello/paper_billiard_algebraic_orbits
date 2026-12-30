-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcLift

open scoped Topology

/-- A continuous lifted map respecting period equivalence in both
directions sends one turn to the same circle point. Two such lifts
that are pointwise congruent have identical derivatives. -/
theorem same_derivative (L : ℝ) (hl : 0 < L) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, ∃ n : ℤ, f x = g x + n • L) :
    ∀ x, deriv f x = deriv g x := by
  intro x
  obtain ⟨n, hn⟩ := h x
  have hmem : Set.Ioo ((n : ℝ) * L - L) ((n : ℝ) * L + L) ∈
      𝓝 (f x - g x) := by
    apply isOpen_Ioo.mem_nhds
    rw [Set.mem_Ioo, hn, zsmul_eq_mul]
    constructor <;> linarith
  have hclose : ∀ᶠ y in 𝓝 x, f y - g y ∈
      Set.Ioo ((n : ℝ) * L - L) ((n : ℝ) * L + L) :=
    (hf.sub hg).tendsto x hmem
  have heq : f =ᶠ[𝓝 x] (fun y => g y + n • L) := by
    filter_upwards [hclose] with y hy
    obtain ⟨m, hm⟩ := h y
    rw [Set.mem_Ioo, hm, zsmul_eq_mul] at hy
    have hmn : m = n := by
      rcases lt_trichotomy m n with hlt | he | hgt
      · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast (show m + 1 ≤ n by omega)
        linarith [mul_le_mul_of_nonneg_right hle hl.le, hy.1]
      · exact he
      · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast (show n + 1 ≤ m by omega)
        linarith [mul_le_mul_of_nonneg_right hle hl.le, hy.2]
    subst m
    exact hm
  calc
    deriv f x = deriv (fun y => g y + n • L) x := heq.deriv_eq
    _ = deriv g x := by simp only [deriv_add_const]

end Billiards.ArcLift
