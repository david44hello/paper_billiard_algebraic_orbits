-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetLinearCoeff

open Polynomial
/-- A linear polynomial P-yQ in a scalar extension with transcendental
y has numerator and denominator of degree at most one. -/
theorem coeffs {C M : Type} [Field C] [Field M] [Algebra C M]
    (y : M) (hy : Transcendental C y) (p q : C[X])
    (h : (p.map (algebraMap C M) - Polynomial.C y * q.map (algebraMap C M)).natDegree ≤ 1) :
    p.natDegree ≤ 1 ∧ q.natDegree ≤ 1 := by
  have aux (n : ℕ) (hn : 1 < n) : p.coeff n = 0 ∧ q.coeff n = 0 := by
    have he := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hn)
    rw [coeff_sub, coeff_C_mul, coeff_map, coeff_map, sub_eq_zero] at he
    have hq : q.coeff n = 0 := by
      by_contra hne
      have hne' : algebraMap C M (q.coeff n) ≠ 0 := by
        intro hz
        apply hne
        apply (algebraMap C M).injective
        rw [map_zero]
        exact hz
      have hy' : y = algebraMap C M (p.coeff n / q.coeff n) := by
        rw [map_div₀, eq_div_iff hne']
        exact he.symm
      apply hy
      refine ⟨X - Polynomial.C (p.coeff n / q.coeff n), X_sub_C_ne_zero _, ?_⟩
      rw [map_sub, aeval_X, aeval_C, hy', sub_self]
    refine ⟨?_, hq⟩
    apply (algebraMap C M).injective
    rw [he, hq, map_zero, mul_zero]
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact (aux n hn).1
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact (aux n hn).2

end Billiards.JetLinearCoeff
