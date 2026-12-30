-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetSecondValue

open Polynomial

private theorem clearDenominators {C M : Type} [Field C] [Field M] [Algebra C M]
    (p q f : C[X]) :
    ∃ n : ℕ, ∃ F : C[X], ∀ z t : M, t * aeval z q = aeval z p →
      aeval z F = (aeval z q) ^ n * aeval t f := by
  induction f using Polynomial.induction_on' with
  | monomial n a =>
      refine ⟨n, Polynomial.C a * p ^ n, ?_⟩
      intro z t ht
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, aeval_C, aeval_X]
      rw [← ht, mul_pow]
      ring
  | add f g hf hg =>
      obtain ⟨m, F, hF⟩ := hf
      obtain ⟨n, G, hG⟩ := hg
      refine ⟨m + n, F * q ^ n + G * q ^ m, ?_⟩
      intro z t ht
      simp only [map_add, map_mul, map_pow, hF z t ht, hG z t ht, pow_add]
      ring

/-- A rational inverse valid at one transcendental point gives the same
identity anywhere with the two nonzero denominators. -/
theorem transport {C M : Type} [Field C] [Field M] [Algebra C M]
    (x y : M) (hx : Transcendental C x) (p q r s : C[X])
    (hn : aeval x q ≠ 0) (he : y * aeval x q = aeval x p)
    (hv : x * aeval y s = aeval y r)
    (u : M) (hu : aeval u q ≠ 0) (hg : y * aeval u q = aeval u p) :
    u * aeval y s = aeval y r := by
  obtain ⟨nr, R, hR⟩ := clearDenominators (M := M) p q r
  obtain ⟨ns, S, hS⟩ := clearDenominators (M := M) p q s
  have h_eval (z : M) (hz : y * aeval z q = aeval z p) :
      aeval z (X * S * q ^ nr - R * q ^ ns) =
        (z * aeval y s - aeval y r) *
          (aeval z q ^ nr * aeval z q ^ ns) := by
    simp only [map_sub, map_mul, map_pow, aeval_X, hS z y hz, hR z y hz]
    ring
  have hzero : X * S * q ^ nr - R * q ^ ns = 0 := by
    by_contra h
    apply hx
    refine ⟨_, h, ?_⟩
    rw [h_eval x he, hv, sub_self, zero_mul]
  have h := h_eval u hg
  rw [hzero, map_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hu)))

end Billiards.JetSecondValue
