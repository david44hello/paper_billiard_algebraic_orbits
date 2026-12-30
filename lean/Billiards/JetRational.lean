-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetRational

open Polynomial
/-- A rational expression at a transcendental argument has a reduced
numerator and denominator with nonzero evaluated denominator. -/
theorem reduce {C M : Type} [Field C] [Field M] [Algebra C M] (x y : M)
    (hx : Transcendental C x) (hy : y ≠ 0)
    (h : y ∈ IntermediateField.adjoin C ({x} : Set M)) :
    ∃ p q : C[X], IsCoprime p q ∧ aeval x q ≠ 0 ∧ y * aeval x q = aeval x p := by
  classical
  rw [IntermediateField.mem_adjoin_simple_iff] at h
  obtain ⟨r, s, hrs⟩ := h
  have hdiv : y = aeval x r / aeval x s := by
    first | exact hrs | exact Eq.symm hrs | grind
  have hs : aeval x s ≠ 0 := by
    intro hz
    apply hy
    rw [hdiv, hz, div_zero]
  have hmul : y * aeval x s = aeval x r := (eq_div_iff hs).mp hdiv
  let g := EuclideanDomain.gcd r s
  obtain ⟨p, hp⟩ := EuclideanDomain.gcd_dvd_left r s
  obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right r s
  change r = g * p at hp
  change s = g * q at hq
  have hg : aeval x g ≠ 0 := by
    intro hz
    apply hs
    rw [hq, map_mul, hz, zero_mul]
  have hg0 : g ≠ 0 := by
    intro hz
    apply hg
    rw [hz, map_zero]
  have hq0 : aeval x q ≠ 0 := by
    intro hz
    apply hs
    rw [hq, map_mul, hz, mul_zero]
  refine ⟨p, q, ?_, hq0, ?_⟩
  · let a := EuclideanDomain.gcdA r s
    let b := EuclideanDomain.gcdB r s
    refine ⟨a, b, ?_⟩
    apply mul_left_cancel₀ hg0
    calc
      g * (a * p + b * q) = (g * p) * a + (g * q) * b := by ring
      _ = r * a + s * b := by rw [← hp, ← hq]
      _ = g * 1 := by
        rw [mul_one]
        exact (EuclideanDomain.gcd_eq_gcd_ab r s).symm
  · rw [hp, hq, map_mul, map_mul] at hmul
    apply mul_left_cancel₀ hg
    calc
      aeval x g * (y * aeval x q) = y * (aeval x g * aeval x q) := by ring
      _ = aeval x g * aeval x p := hmul

end Billiards.JetRational
