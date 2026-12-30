-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetBinomial

/-- At a simple zero of Δ the normalized length expansion has the
binomial leading coefficients. Only orders up to five are needed. -/
theorem half {K : Type} [Field K] [CharZero K] (c : ℕ → K) (h : c 0 = 1)
    (h1 : c 1 ≠ 0)
    (hs : ∀ n ∈ Finset.Icc 2 5, (∑ i ∈ Finset.range (n+1), c i*c (n-i)) = 0) :
    (∀ n ≤ 5, c n ≠ 0) ∧ (∀ i j, 2 ≤ i → i < j → j ≤ 4 →
      ∀ l ∈ Finset.Icc 1 i, c (i-l)*c j ≠ c (j-l)*c i) := by
  have hc2 : c 2 = -(c 1 ^ 2) / 2 := by
    have e2 := hs 2 (by norm_num)
    norm_num [Finset.sum_range_succ, h] at e2
    linear_combination (1 / 2 : K) * e2
  have hc3 : c 3 = c 1 ^ 3 / 2 := by
    have e3 := hs 3 (by norm_num)
    norm_num [Finset.sum_range_succ, h, hc2] at e3
    linear_combination (1 / 2 : K) * e3
  have hc4 : c 4 = -5 * c 1 ^ 4 / 8 := by
    have e4 := hs 4 (by norm_num)
    norm_num [Finset.sum_range_succ, h, hc2, hc3] at e4
    linear_combination (1 / 2 : K) * e4
  have hc5 : c 5 = 7 * c 1 ^ 5 / 8 := by
    have e5 := hs 5 (by norm_num)
    norm_num [Finset.sum_range_succ, h, hc2, hc3, hc4] at e5
    linear_combination (1 / 2 : K) * e5
  constructor
  · intro n hn
    interval_cases n
    · rw [h]
      exact one_ne_zero
    · exact h1
    · rw [hc2]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h1)) (by norm_num)
    · rw [hc3]
      exact div_ne_zero (pow_ne_zero 3 h1) (by norm_num)
    · rw [hc4]
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 h1)) (by norm_num)
    · rw [hc5]
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 h1)) (by norm_num)
  · intro i j hi hij hj l hl heq
    obtain ⟨hl1, hli⟩ := Finset.mem_Icc.mp hl
    have hi3 : i ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases l <;>
      simp only [Nat.reduceSub, h, hc2, hc3, hc4] at heq
    · apply pow_ne_zero 4 h1
      linear_combination 4 * heq
    · apply pow_ne_zero 3 h1
      linear_combination heq
    · apply pow_ne_zero 5 h1
      linear_combination (-8 / 3 : K) * heq
    · apply pow_ne_zero 4 h1
      linear_combination (-8 / 7 : K) * heq
    · apply pow_ne_zero 6 h1
      linear_combination 16 * heq
    · apply pow_ne_zero 5 h1
      linear_combination (-8 / 3 : K) * heq
    · apply pow_ne_zero 4 h1
      linear_combination (-8 / 9 : K) * heq

end Billiards.JetBinomial
