-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetEliminate

open Finset
/-- A monic linear relation among the first m competing position
vectors, with the top term in position m. We only index rows 1..5. -/
def monicRow {K : Type} [Field K] (u v : ℕ → K) (m : ℕ) :=
  ∃ a : ℕ → K, a m = 1 ∧ (∑ j ∈ Icc 1 m, a j * u j) = 0 ∧
    (∑ j ∈ Icc 1 m, a j * v j) = 0

private def rowTerm {K : Type} [Field K] (i : ℕ) (c : K) (j : ℕ) : K :=
  if j = i then c else 0

private theorem sum_rowTerm {K : Type} [Field K] (w : ℕ → K) (c : K)
    {i m : ℕ} (hi : i ∈ Icc 1 m) :
    (∑ j ∈ Icc 1 m, rowTerm i c j * w j) = c * w i := by
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [rowTerm]
  · intro j _ hji
    simp [rowTerm, hji]

private theorem row_of_relation {K : Type} [Field K] (u v : ℕ → K)
    {i m : ℕ} (hi : 1 ≤ i) (him : i < m)
    (a b d : K) (hd : d ≠ 0)
    (hu : a * u 1 + b * u i + d * u m = 0)
    (hv : a * v 1 + b * v i + d * v m = 0) :
    monicRow u v m := by
  have h1m : 1 < m := lt_of_le_of_lt hi him
  have e1 : (1 : ℕ) ∈ Icc 1 m := mem_Icc.mpr ⟨le_rfl, h1m.le⟩
  have ei : i ∈ Icc 1 m := mem_Icc.mpr ⟨hi, him.le⟩
  have em : m ∈ Icc 1 m := mem_Icc.mpr ⟨h1m.le, le_rfl⟩
  let r : ℕ → K := fun j => rowTerm 1 a j + rowTerm i b j + rowTerm m d j
  have hsum (w : ℕ → K) :
      (∑ j ∈ Icc 1 m, (d⁻¹ * r j) * w j) =
        d⁻¹ * (a * w 1 + b * w i + d * w m) := by
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    simp only [r, add_mul, Finset.sum_add_distrib]
    rw [sum_rowTerm w a e1, sum_rowTerm w b ei, sum_rowTerm w d em]
  refine ⟨fun j => d⁻¹ * r j, ?_, ?_, ?_⟩
  · simp [r, rowTerm, h1m.ne', him.ne', hd]
  · simpa only [hu, mul_zero] using hsum u
  · simpa only [hv, mul_zero] using hsum v

private theorem row_of_det_zero {K : Type} [Field K] (u v : ℕ → K)
    (h : u 1 ≠ 0 ∨ v 1 ≠ 0) {m : ℕ} (hm : 1 < m)
    (hd : u 1 * v m - v 1 * u m = 0) :
    monicRow u v m := by
  rcases h with hu | hv
  · refine row_of_relation u v (i := 1) le_rfl hm (-(u m)) 0 (u 1) hu ?_ ?_
    · ring
    · linear_combination hd
  · refine row_of_relation u v (i := 1) le_rfl hm (-(v m)) 0 (v 1) hv ?_ ?_
    · linear_combination -hd
    · ring

private theorem row_of_det_ne {K : Type} [Field K] (u v : ℕ → K)
    {i : ℕ} (hi : 1 ≤ i) (hd : u 1 * v i - v 1 * u i ≠ 0)
    (m : ℕ) (him : i < m) :
    monicRow u v m := by
  refine row_of_relation u v hi him
    (u i * v m - v i * u m)
    (v 1 * u m - u 1 * v m)
    (u 1 * v i - v 1 * u i) hd ?_ ?_
  · ring
  · ring

theorem three {K : Type} [Field K] (u v : ℕ → K) (h : u 1 ≠ 0 ∨ v 1 ≠ 0) :
    ∃ i j k : ℕ, 2 ≤ i ∧ i < j ∧ j < k ∧ k ≤ 5 ∧
      monicRow u v i ∧ monicRow u v j ∧ monicRow u v k := by
  by_cases h2 : u 1 * v 2 - v 1 * u 2 = 0
  · have r2 := row_of_det_zero u v h (m := 2) (by decide) h2
    by_cases h3 : u 1 * v 3 - v 1 * u 3 = 0
    · have r3 := row_of_det_zero u v h (m := 3) (by decide) h3
      by_cases h4 : u 1 * v 4 - v 1 * u 4 = 0
      · have r4 := row_of_det_zero u v h (m := 4) (by decide) h4
        exact ⟨2, 3, 4, by decide, by decide, by decide, by decide, r2, r3, r4⟩
      · have r5 := row_of_det_ne u v (i := 4) (by decide) h4 5 (by decide)
        exact ⟨2, 3, 5, by decide, by decide, by decide, by decide, r2, r3, r5⟩
    · have r := row_of_det_ne u v (i := 3) (by decide) h3
      exact ⟨2, 4, 5, by decide, by decide, by decide, by decide,
        r2, r 4 (by decide), r 5 (by decide)⟩
  · have r := row_of_det_ne u v (i := 2) (by decide) h2
    exact ⟨3, 4, 5, by decide, by decide, by decide, by decide,
      r 3 (by decide), r 4 (by decide), r 5 (by decide)⟩

end Billiards.JetEliminate
