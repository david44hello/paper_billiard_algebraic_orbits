-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetGrid

open Finset
def trim (n : ℕ) (i : ℕ) : Fin (n+1) := ⟨min i n,by omega⟩
theorem sumIic {K : Type} [Field K] {n : ℕ} (a : Fin (n+1))
    (f : Fin (n+1) → K) :
    (∑ i ∈ Iic a, f i) = ∑ j ∈ range (a.val+1), f (trim n j) := by
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    have hia : i ≤ a := Finset.mem_Iic.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hia)
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro j hj
    have hja : j ≤ a.val :=
      Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine ⟨⟨j, lt_of_le_of_lt hja a.isLt⟩, ?_, rfl⟩
    apply Finset.mem_Iic.mpr
    exact hja
  · intro i _
    have hi : trim n i.val = i := by
      apply Fin.ext
      change min i.val n = i.val
      exact min_eq_left (Nat.le_of_lt_succ i.isLt)
    exact congrArg f hi.symm

theorem trim_sub {n : ℕ} (a b : ℕ) (ha : a ≤ n) (hb : b ≤ a) :
    (⟨(trim n a).val - (trim n b).val, by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (trim n a).isLt⟩ : Fin (n+1)) =
    trim n (a-b) := by
  apply Fin.ext
  change min a n - min b n = min (a - b) n
  rw [min_eq_left ha, min_eq_left (hb.trans ha),
    min_eq_left ((Nat.sub_le a b).trans ha)]

end Billiards.JetGrid
