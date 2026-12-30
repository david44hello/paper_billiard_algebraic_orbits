-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetLeading

open Finset
/-- If P j has pole at most j then normalize it by multiplying by
d^j. A monic combination retains its last leading term. -/
def row {R : Type} [CommRing R] (a P : ℕ → R) (d : R) (m : ℕ) :=
  ∑ j ∈ Icc 1 m, a j * P j * d^(m-j)

theorem leading {R K : Type} [CommRing R] [Field K] (eval : R →+* K)
    (a P : ℕ → R) (d : R) (m : ℕ) (hd : eval d = 0)
    (hm : 1 ≤ m) (ha : a m = 1) :
    eval (row a P d m) = eval (P m) := by
  unfold row
  rw [map_sum, Finset.sum_eq_single m]
  · simp [ha]
  · intro j hj hjm
    obtain ⟨_, hjle⟩ := Finset.mem_Icc.mp hj
    have h : m - j ≠ 0 := by omega
    rw [map_mul, map_pow, hd, zero_pow h, mul_zero]
  · intro h
    exact (h (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)).elim

def conv {R : Type} [CommRing R] (a P p : ℕ → R) (d : R) (m l : ℕ) :=
  ∑ j ∈ Icc 1 m, ∑ i ∈ Icc l j, a j * p i * P (j-i) * d^(m-l-(j-i))

theorem leading_conv {R K : Type} [CommRing R] [Field K] (eval : R →+* K)
    (a P p : ℕ → R) (d : R) (m l : ℕ) (hd : eval d = 0)
    (hl : 1 ≤ l) (hlm : l ≤ m) (ha : a m = 1) :
    eval (conv a P p d m l) = eval (p l) * eval (P (m-l)) := by
  unfold conv
  rw [map_sum, Finset.sum_eq_single m]
  · rw [map_sum, Finset.sum_eq_single l]
    · simp [ha, map_mul]
    · intro i hi hil
      obtain ⟨hli, him⟩ := Finset.mem_Icc.mp hi
      have h : m - l - (m - i) ≠ 0 := by omega
      rw [map_mul, map_pow, hd, zero_pow h, mul_zero]
    · intro h
      exact (h (Finset.mem_Icc.mpr ⟨le_rfl, hlm⟩)).elim
  · intro j hj hjm
    obtain ⟨_, hjle⟩ := Finset.mem_Icc.mp hj
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hli, hij⟩ := Finset.mem_Icc.mp hi
    have h : m - l - (j - i) ≠ 0 := by omega
    rw [map_mul, map_pow, hd, zero_pow h, mul_zero]
  · intro h
    exact (h (Finset.mem_Icc.mpr ⟨le_trans hl hlm, le_rfl⟩)).elim

end Billiards.JetLeading
