-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetDiffSeries

open PowerSeries

/-- The formal derivative observes the chain rule under pullback
of a one-variable differential field. -/
theorem chain {M F K : Type} [Field M] [Field F] [Field K] [CharZero K]
    (D : Derivation ℤ M M) (D' : Derivation ℤ F F)
    (e : M →+* F) (j : F →+* K) (s : F) (hs : s ≠ 0)
    (h : ∀ z, D' (e z) = s * e (D z))
    (φ : F →+* PowerSeries K)
    (hh : ∀ x n, coeff n (φ x) = j ((D' : F → F)^[n] x / (n.factorial : F))) :
    ∃ Δ : Derivation ℤ (PowerSeries K) (PowerSeries K),
      (∀ z, Δ (φ (e z)) = φ s * φ (e (D z))) ∧
      (∀ t : K, Δ (C t) = 0) := by
  let δ : Derivation K (PowerSeries K) (PowerSeries K) := by
    first
    | exact PowerSeries.derivative K
    | exact PowerSeries.derivative
  let Δ : Derivation ℤ (PowerSeries K) (PowerSeries K) :=
    ⟨δ.toLinearMap.restrictScalars ℤ, δ.2, δ.3⟩
  have hcoeff (x : F) (n : ℕ) :
      coeff n (φ x) = j ((D' : F → F)^[n] x) / (n.factorial : K) := by
    rw [hh, map_div₀, map_natCast]
  have hd (x : F) : δ (φ x) = φ (D' x) := by
    apply PowerSeries.ext
    intro n
    have hn : (n : K) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hf : (n.factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp only [δ]
    simp only [PowerSeries.coeff_derivative, hcoeff,
      Function.iterate_succ_apply, Nat.factorial_succ,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_succ]
    field_simp <;> ring
  refine ⟨Δ, ?_, ?_⟩
  · intro z
    change δ (φ (e z)) = φ s * φ (e (D z))
    rw [hd, h, map_mul]
  · intro t
    change δ (C t) = 0
    dsimp only [δ]
    rw [PowerSeries.derivative_C]

end Billiards.JetDiffSeries
