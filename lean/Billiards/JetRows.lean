-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.CubicPivot
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

/-! Three monic row combinations in the comparison of two chord jets. -/

variable {R : Type} [CommRing R]

def B (a P : ℕ → R) (m : ℕ) := ∑ j ∈ Icc 1 m, a j * P j

def A (a P p : ℕ → R) (m : ℕ) :=
  ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 j, a j * p i * P (j-i)

def tailA (a P p : ℕ → R) (m l : ℕ) :=
  ∑ j ∈ Icc 1 m, ∑ i ∈ Icc l j, a j * p i * P (j-i)

theorem cut (a P p : ℕ → R) (m l : ℕ) (hl : 1 ≤ l)
    (hz : ∀ k, 1 ≤ k → k < l → p k = 0) : A a P p m = tailA a P p m l := by
  unfold A tailA
  apply sum_congr rfl
  intro j hj
  symm
  apply sum_subset (Icc_subset_Icc hl le_rfl)
  intro i hi hi'
  obtain ⟨hi,hij⟩ := mem_Icc.mp hi
  have hil : i < l := lt_of_not_ge fun h => hi' (mem_Icc.mpr ⟨h,hij⟩)
  rw [hz i hi hil,mul_zero,zero_mul]

theorem vanish (a P p : ℕ → R) (m : ℕ) (hz : ∀ i ∈ Icc 1 m, p i = 0) :
    A a P p m = 0 ∧ B a p m = 0 := by
  constructor
  · apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro i hi
    have him := mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (mem_Icc.mp hj).2⟩
    rw [hz i him,mul_zero,zero_mul]
  · apply sum_eq_zero
    intro j hj
    rw [hz j hj,mul_zero]

theorem mul_entry (x : R) (i j : ℕ) (h : i ≤ j) :
    x^j = x^i * x^(j-i) := by rw [← pow_add,Nat.add_sub_of_le h]

theorem row_scale {E : Type} [CommRing E] (ι : R →+* E)
    (a Q : ℕ → R) (P : ℕ → E) (d : R) (m : ℕ)
    (hs : ∀ j, j ≤ m → ι (Q j) = (ι d)^j * P j) :
    ι (∑ j ∈ Icc 1 m, a j * Q j * d^(m-j)) = (ι d)^m * B (ι ∘ a) P m := by
  rw [map_sum,B,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_Icc.mp hj).2
  simp only [map_mul,map_pow,hs j hj',Function.comp_apply]
  rw [mul_entry (ι d) j m hj']
  ring

theorem conv_scale {E : Type} [CommRing E] (ι : R →+* E)
    (a Q p : ℕ → R) (P : ℕ → E) (d : R) (m l : ℕ)
    (hs : ∀ j, j ≤ m → ι (Q j) = (ι d)^j * P j) :
    ι (∑ j ∈ Icc 1 m, ∑ i ∈ Icc l j, a j * p i * Q (j-i) * d^(m-l-(j-i))) =
      (ι d)^(m-l) * tailA (ι ∘ a) P (ι ∘ p) m l := by
  rw [map_sum,tailA,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hj' := (mem_Icc.mp hj).2
  have hi' := mem_Icc.mp hi
  simp only [map_mul,map_pow, hs (j-i) (by omega),Function.comp_apply]
  rw [mul_entry (ι d) (j-i) (m-l) (by omega)]
  ring

/-- Cross multiplying the two equations supplied by the competing jets
only needs a commutative ring, including the ring of truncated series. -/
def rational (d a b c h u v w k : R) := d^2 * (a*v-u*b) - c*k + w*h
def radical (a b c h u v w k : R) := c*v-w*b-k*a+h*u

theorem cross {S : Type} [CommRing S] (τ : R →+* S) (d a b c h u v w k : R) (r : S)
    (hi : τ d * (τ a + r * τ b) = τ c - τ h * r)
    (hj : τ d * (τ u + r * τ v) = τ w - τ k * r) :
    τ (rational d a b c h u v w k) = τ (d * radical a b c h u v w k) := by
  simp only [rational,radical,map_add,map_sub,map_mul,map_pow]
  exact CubicPivot.pivot _ _ _ _ _ _ _ _ _ _ hi hj

end Billiards.Jet
