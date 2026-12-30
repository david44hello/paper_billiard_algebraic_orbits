-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetRanges
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

namespace Data
variable {K R E S : Type} [Field K] [CharZero K] [CommRing R] [CommRing E] [CommRing S]
    (D : Data K R E)

/-- For positive n the corresponding coefficient of squared distance is
affine in the second endpoint coordinates. -/
def SquaredAffine :=
  ∀ j, 1 ≤ j → j ≤ 4 → ∃ C, Affine D.σ D.x D.z C ∧
    (∑ i ∈ range (j+1), D.root^2 * D.P i * D.P (j-i)) = D.ι C

/-- The rational products with an index zero are redundant. The two
endpoint terms in the square expansion agree, so their sum can be
divided by two. -/
theorem recover_zero (hd : D.SquaredAffine) (M : AddSubgroup E)
    (scale : ∀ c : K, ∀ z ∈ M, D.ι (D.σ c) * z ∈ M)
    (affine : ∀ C, Affine D.σ D.x D.z C → D.ι C ∈ M)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 4)
    (rest : ∀ i, 1 ≤ i → i < j → D.root^2 * D.P i * D.P (j-i) ∈ M) :
    D.root^2 * D.P 0 * D.P j ∈ M := by
  obtain ⟨C,hc,he⟩ := hd j hj hj'
  let f (i) := D.root^2 * D.P i * D.P (j-i)
  have hm : (∑ i ∈ range (j+1), f i) ∈ M := he.symm ▸ affine C hc
  have ht : j ∈ (range (j+1)).erase 0 := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  have h0 : 0 ∈ range (j+1) := mem_range.mpr (by omega)
  have hrest : (∑ i ∈ ((range (j+1)).erase 0).erase j, f i) ∈ M := by
    apply M.sum_mem
    intro i hi
    simp only [mem_erase,mem_range] at hi
    exact rest i (by omega) (by omega)
  rw [← add_sum_erase _ f h0,← add_sum_erase _ f ht,← add_assoc] at hm
  have hsum := M.sub_mem hm hrest
  rw [add_sub_cancel_right] at hsum
  have hsame : f j = f 0 := by simp [f,mul_comm,mul_assoc]
  rw [hsame,← two_mul] at hsum
  have hhalf : D.ι (D.σ ((2 : K)⁻¹)) * 2 = 1 := by
    have hh := congrArg (D.ι.comp D.σ) (inv_mul_cancel₀ (by norm_num : (2:K) ≠ 0))
    simpa only [map_mul, map_ofNat, map_one, RingHom.comp_apply] using hh
  have h := scale (2:K)⁻¹ _ hsum
  rw [← mul_assoc,hhalf,one_mul] at h
  simpa only [f,Nat.sub_zero] using h

theorem complete_pair (hd : D.SquaredAffine) (M : AddSubgroup E)
    (scale : ∀ c : K, ∀ z ∈ M, D.ι (D.σ c) * z ∈ M)
    (affine : ∀ C, Affine D.σ D.x D.z C → D.ι C ∈ M)
    {h n : ℕ} (hh : h ≤ 4)
    (hp : ∀ i j, 1 ≤ i → 1 ≤ j → i ≤ h → j ≤ h → i+j ≤ n →
      D.root^2 * D.P i * D.P j ∈ M) (i j : ℕ) (hi : i ≤ h) (hj : j ≤ h)
    (hij : 1 ≤ i+j) (hn : i+j ≤ n) : D.root^2 * D.P i * D.P j ∈ M := by
  have aux (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ h) (hk'' : k ≤ n) :
      D.root^2 * D.P 0 * D.P k ∈ M := by
    apply D.recover_zero hd M scale affine hk (by omega)
    intro u hu hu'
    exact hp u (k-u) hu (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : i = 0
  · subst i; exact aux j (by omega) hj (by omega)
  by_cases h2 : j = 0
  · subst j
    rw [mul_right_comm]
    exact aux i (by omega) hi (by omega)
  exact hp i j (by omega) (by omega) hi hj hn

end Data

end Billiards.Jet
