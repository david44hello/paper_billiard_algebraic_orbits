-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetConstants

open Finset
/-- Scalar extension of independent constants is still independent in a
differential field, even with a change of speed. -/
theorem independent {C M K E I : Type} [Field C] [Field M] [Field K] [CommRing E] [IsDomain E]
    [Algebra C M] [Algebra C K] (φ : M →+* E) (c : K →+* E)
    (hc : ∀ t, φ (algebraMap C M t) = c (algebraMap C K t))
    (D : Derivation ℤ M M) (Δ : E →+ E)
    (prod : ∀ x y, Δ (x*y) = x*Δ y + y*Δ x) (s : E) (hs : s ≠ 0)
    (hd : ∀ z : M, D z = 0 → ∃ t : C, algebraMap C M t = z)
    (he : ∀ z, Δ (φ z) = s * φ (D z)) (hk : ∀ t, Δ (c t) = 0)
    (b : I → K) (hb : LinearIndependent C b) (T : Finset I) (f : I → M)
    (h : (∑ i ∈ T, φ (f i) * c (b i)) = 0) : ∀ i ∈ T, f i = 0 := by
  classical
  have hD1 : D 1 = 0 := by
    exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by
      simpa only [one_mul, one_smul, add_zero] using (D.leibniz 1 1).symm)
  revert f
  refine Finset.strongInductionOn T ?_
  intro U ih f h i hi
  by_contra hfi
  let g : I → M := fun j => (f i)⁻¹ * f j
  have hgi : g i = 1 := inv_mul_cancel₀ hfi
  have hg : (∑ j ∈ U, φ (g j) * c (b j)) = 0 := by
    simp only [g, map_mul, mul_assoc, ← Finset.mul_sum, h, mul_zero]
  have hder : (∑ j ∈ U, φ (D (g j)) * c (b j)) = 0 := by
    apply mul_left_cancel₀ hs
    rw [mul_zero, Finset.mul_sum]
    calc
      _ = ∑ j ∈ U, Δ (φ (g j) * c (b j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [prod, hk, he, mul_zero, zero_add]
        <;> ring
      _ = 0 := by
        rw [← map_sum, hg, map_zero]
  have herase : (∑ j ∈ U.erase i, φ (D (g j)) * c (b j)) = 0 := by
    rw [← Finset.add_sum_erase U (fun j => φ (D (g j)) * c (b j)) hi] at hder
    simpa only [hgi, hD1, map_zero, zero_mul, zero_add] using hder
  have hdg : ∀ j ∈ U, D (g j) = 0 := by
    intro j hj
    by_cases hji : j = i
    · rw [hji, hgi, hD1]
    · exact ih (U.erase i) (Finset.erase_ssubset hi) (fun k => D (g k))
        herase j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  have hex : ∀ j : I, ∃ t : C, j ∈ U → algebraMap C M t = g j := by
    intro j
    by_cases hj : j ∈ U
    · obtain ⟨t, ht⟩ := hd (g j) (hdg j hj)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun hj' => (hj hj').elim⟩
  choose t ht using hex
  have hrel : (∑ j ∈ U, t j • b j) = 0 := by
    apply c.injective
    rw [map_sum, map_zero]
    calc
      _ = ∑ j ∈ U, φ (g j) * c (b j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Algebra.smul_def, map_mul, ← hc, ht j hj]
      _ = 0 := hg
  have hti : t i = 0 := (linearIndependent_iff'.mp hb) U t hrel i hi
  exact one_ne_zero (show (1 : M) = 0 by
    rw [← hgi, ← ht i hi, hti, map_zero])

end Billiards.JetConstants
