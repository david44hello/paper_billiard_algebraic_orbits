-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetGrid
public import Billiards.JetSquares
public import Billiards.Chords
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open JetGrid Chords

def array (T : Coefficients 5 22) (m n : ℕ) := T (trim 5 m) (trim 22 n)
def vector (P : PositionJet 5) (Q : PositionJet 22) (m n : ℕ) :=
  differenceCoeff P Q (trim 5 m) (trim 22 n)
def plus (P : PositionJet 5) (Q : PositionJet 22) (m n : ℕ) :=
  (vector P Q m n).1 + Complex.I * (vector P Q m n).2
def minus (P : PositionJet 5) (Q : PositionJet 22) (m n : ℕ) :=
  (vector P Q m n).1 - Complex.I * (vector P Q m n).2

theorem product_index (f : Fin 6 → Fin 23 → Fin 6 → Fin 23 → ℂ)
    (m n : ℕ) (hm : m ≤ 5) (hn : n ≤ 22) :
    (∑ i ∈ Iic (trim 5 m), ∑ j ∈ Iic (trim 22 n), f i j
        (remainderIndex (trim 5 m) i) (remainderIndex (trim 22 n) j)) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
        f (trim 5 i) (trim 22 j) (trim 5 (m-i)) (trim 22 (n-j)) := by
  rw [sumIic (n := 5),show (trim 5 m).val = m from min_eq_left hm]
  apply sum_congr rfl
  intro i hi
  rw [sumIic (n := 22),show (trim 22 n).val = n from min_eq_left hn]
  apply sum_congr rfl
  intro j hj
  have he : remainderIndex (trim 5 m) (trim 5 i) = trim 5 (m-i) :=
    trim_sub m i hm (Nat.le_of_lt_succ (mem_range.mp hi))
  have hf : remainderIndex (trim 22 n) (trim 22 j) = trim 22 (n-j) :=
    trim_sub n j hn (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [he,hf]

theorem array_eq {P : PositionJet 5} {Q : PositionJet 22} {T : Coefficients 5 22}
    (h : IsLengthJet P Q T) (m n : ℕ) (hm : m ≤ 5) (hn : n ≤ 22) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (n+1), array T i j * array T (m-i) (n-j)) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1), plus P Q i j * minus P Q (m-i) (n-j) := by
  apply JetSquares.isotropic Complex.I Complex.I_sq (array T)
    (fun i j => (vector P Q i j).1) (fun i j => (vector P Q i j).2)
  have he := h.2 (trim 5 m) (trim 22 n)
  unfold squareCoeff separationCoeff at he
  rw [product_index (fun i j r s => T i j * T r s) m n hm hn,
    product_index (fun i j r s => bilinear (differenceCoeff P Q i j)
      (differenceCoeff P Q r s)) m n hm hn] at he
  exact he

theorem axes (P : PositionJet 5) (Q : PositionJet 22) (i n : ℕ)
    (hi : 0 < i) (hn : 0 < n) : plus P Q i n = 0 ∧ minus P Q i n = 0 := by
  have h1 : trim 5 i ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    simp [trim] at h'
    omega
  have h2 : trim 22 n ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    simp [trim] at h'
    omega
  simp [plus,minus,vector,differenceCoeff,h1,h2]

theorem grid_value (T : Coefficients 5 22) (i n : ℕ)
    (hi : i ∈ Icc 1 5) (hn : n ∈ Icc 1 22) :
    ∃ k : Grid 5 22, k.1.val+1 = i ∧ k.2.val+1 = n ∧
      rawMixed T k = (i.factorial:ℂ)*(n.factorial:ℂ)*array T i n := by
  have hi' := mem_Icc.mp hi
  have hn' := mem_Icc.mp hn
  let k : Grid 5 22 := (⟨i-1,by omega⟩,⟨n-1,by omega⟩)
  have h1 : k.1.val+1 = i := Nat.sub_add_cancel hi'.1
  have h2 : k.2.val+1 = n := Nat.sub_add_cancel hn'.1
  have h3 : k.1.succ = trim 5 i := Fin.ext (h1.trans (min_eq_left hi'.2).symm)
  have h4 : k.2.succ = trim 22 n := Fin.ext (h2.trans (min_eq_left hn'.2).symm)
  exact ⟨k,h1,h2,by rw [rawMixed,h1,h2,h3,h4];rfl⟩

end Billiards.Jet
