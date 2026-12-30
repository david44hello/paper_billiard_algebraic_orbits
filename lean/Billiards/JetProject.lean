-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetProject

open Finset
/-- Any rational identity in the entries of a tuple over the base field
can be checked in a field extension by polynomial evaluation. If an
element is equal under all embeddings agreeing on the tuple then a
single denominator suffices. -/
theorem present {K E ι : Type} [Field K] [Field E] [Algebra K E] (x : ι → E)
    (y : E) (h : y ∈ IntermediateField.adjoin K (Set.range x)) :
    ∃ P Q : MvPolynomial ι K, MvPolynomial.aeval x Q ≠ 0 ∧
      y * MvPolynomial.aeval x Q = MvPolynomial.aeval x P := by
  let R : E → Prop := fun z =>
    ∃ P Q : MvPolynomial ι K, MvPolynomial.aeval x Q ≠ 0 ∧
      z * MvPolynomial.aeval x Q = MvPolynomial.aeval x P
  have hpoly (P : MvPolynomial ι K) : R (MvPolynomial.aeval x P) := by
    exact ⟨P, 1, by simp, by simp⟩
  have hzero : R 0 := by
    simpa only [map_zero] using hpoly 0
  have hone : R 1 := by
    simpa only [map_one] using hpoly 1
  have hconst (c : K) : R (algebraMap K E c) := by
    simpa only [MvPolynomial.aeval_C] using hpoly (MvPolynomial.C c)
  have hadd (a b : E) (ha : R a) (hb : R b) : R (a + b) := by
    obtain ⟨P, Q, hQ, hP⟩ := ha
    obtain ⟨U, V, hV, hU⟩ := hb
    refine ⟨P * V + U * Q, Q * V, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hQ hV
    · simp only [map_add, map_mul, ← hP, ← hU]
      ring
  have hmul (a b : E) (ha : R a) (hb : R b) : R (a * b) := by
    obtain ⟨P, Q, hQ, hP⟩ := ha
    obtain ⟨U, V, hV, hU⟩ := hb
    refine ⟨P * U, Q * V, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hQ hV
    · simp only [map_mul, ← hP, ← hU]
      ring
  have hinv (a : E) (ha : R a) : R a⁻¹ := by
    by_cases ha0 : a = 0
    · rw [ha0, inv_zero]
      exact hzero
    obtain ⟨P, Q, hQ, hP⟩ := ha
    refine ⟨Q, P, ?_, ?_⟩
    · rw [← hP]
      exact mul_ne_zero ha0 hQ
    · rw [← hP, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  let A : Subalgebra K E :=
    { carrier := {z | R z}
      zero_mem' := hzero
      one_mem' := hone
      add_mem' := by
        intro a b ha hb
        exact hadd a b ha hb
      mul_mem' := by
        intro a b ha hb
        exact hmul a b ha hb
      algebraMap_mem' := hconst }
  let F : IntermediateField K E :=
    { A, A.toSubring with
      inv_mem' := by
        intro a ha
        exact hinv a ha }
  have hle : IntermediateField.adjoin K (Set.range x) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change R (x i)
    simpa only [MvPolynomial.aeval_X] using hpoly (MvPolynomial.X i)
  exact hle h

end Billiards.JetProject
