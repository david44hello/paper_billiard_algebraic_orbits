-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetDiffRow

open Module
/-- Every row of iterated derivatives belongs to the span of the
first m rows of an m-column Wronskian, even if its determinant is zero. -/
theorem finite_rows {K : Type} [Field K] (D : Derivation ℤ K K)
    {m : ℕ} (f : Fin m → K) (r : ℕ) :
    (fun j => (D : K → K)^[r] (f j)) ∈
    Submodule.span K (Set.range (fun i : Fin m => fun j => (D : K → K)^[i.val] (f j))) := by
  let R : ℕ → Fin m → K := fun i j => (D : K → K)^[i] (f j)
  let S : ℕ → Submodule K (Fin m → K) :=
    fun n => Submodule.span K (Set.range (fun i : Fin n => R i.val))
  let d : (Fin m → K) → Fin m → K := fun x j => D (x j)
  change R r ∈ S m
  have hsucc (i : ℕ) : d (R i) = R (i + 1) := by
    funext j
    change D ((D : K → K)^[i] (f j)) = (D : K → K)^[i + 1] (f j)
    rw [Function.iterate_succ_apply']
  have hmem {i n : ℕ} (hi : i < n) : R i ∈ S n := by
    apply Submodule.subset_span
    exact ⟨⟨i, hi⟩, rfl⟩
  have hmono : Monotone S := by
    intro a b hab
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hmem (lt_of_lt_of_le i.isLt hab)
  by_cases h : ∃ n : ℕ, n ≤ m ∧ R n ∈ S n
  · obtain ⟨n, hn, hRn⟩ := h
    have hstable (x : Fin m → K) (hx : x ∈ S n) : d x ∈ S n := by
      refine Submodule.span_induction (p := fun y _ => d y ∈ S n) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        change d (R i.val) ∈ S n
        rw [hsucc]
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hlt | heq
        · exact hmem hlt
        · rw [show i.val + 1 = n from heq]
          exact hRn
      · have hz : d 0 = 0 := by
          funext j
          exact map_zero D
        rw [hz]
        exact (S n).zero_mem
      · intro y z _ _ hy hz
        have hadd : d (y + z) = d y + d z := by
          funext j
          exact map_add D (y j) (z j)
        rw [hadd]
        exact (S n).add_mem hy hz
      · intro a y hy hdy
        have hmul : d (a • y) = a • d y + D a • y := by
          funext j
          change D (a * y j) = a * D (y j) + D a * y j
          simpa only [smul_eq_mul, mul_comm, add_comm] using D.leibniz a (y j)
        rw [hmul]
        exact (S n).add_mem ((S n).smul_mem a hdy) ((S n).smul_mem (D a) hy)
    suffices hr : R r ∈ S n from (hmono hn) hr
    induction r with
    | zero =>
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · subst n
        exact hRn
      · exact hmem hn0
    | succ i ih =>
      rw [← hsucc]
      exact hstable _ ih
  · have hdim (i : ℕ) : i ≤ m + 1 → i ≤ finrank K (S i) := by
      induction i with
      | zero =>
        intro _
        exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have him : i ≤ m := Nat.le_of_succ_le_succ hi
        have hlt : S i < S (i + 1) := by
          refine lt_of_le_not_ge (hmono (Nat.le_succ i)) ?_
          intro hle
          exact h ⟨i, him, hle (hmem (Nat.lt_succ_self i))⟩
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt (ih ((Nat.le_succ i).trans hi))
            (Submodule.finrank_lt_finrank_of_lt hlt))
    have hbound : finrank K (S (m + 1)) ≤ m := by
      calc
        finrank K (S (m + 1)) ≤ finrank K (Fin m → K) :=
          (S (m + 1)).finrank_le
        _ = m := by simp
    exact (Nat.not_succ_le_self m ((hdim (m + 1) le_rfl).trans hbound)).elim

end Billiards.JetDiffRow
