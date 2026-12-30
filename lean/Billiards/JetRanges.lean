-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetSpan
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

namespace Data
variable {K R E S : Type} [Field K] [CommRing R] [IsDomain R] [CommRing E] [IsDomain E]
    [CommRing S] {D : Data K R E} {τ : E →+* S}

def Tested (τ : E →+* S) (M : AddSubgroup E) := ∀ x ∈ M, τ x = 0 → x = 0

namespace Columns
variable {M : AddSubgroup E} {h n r : ℕ}

theorem lift_eq (W : D.Columns M h n r) (ht : Tested τ M) (a b p : ℕ → K) {i j : ℕ}
    (hi : i ≤ r) (hj : j ≤ r) {C F : R}
    (hc : Affine D.σ D.x D.z C) (hf : Affine D.σ D.x D.z F)
    (hm : D.root^2 * D.lower a p i * D.upper b j ∈ M)
    (hm' : D.root^2 * D.lower b p j * D.upper a i ∈ M)
    (he : τ (D.left a b p i j C F) = τ (D.root * D.right a b p i j C F)) :
    D.left a b p i j C F = D.root * D.right a b p i j C F := by
  apply sub_eq_zero.mp
  apply ht
  · refine M.sub_mem ?_ (W.radical_mem _ _ _ hi hj hc hf)
    unfold left rational
    rw [mul_sub,← mul_assoc,← mul_assoc _ (D.lower b p j),D.scalar_offset,D.scalar_offset]
    refine M.add_mem (M.sub_mem (M.sub_mem hm hm') ?_) ?_
    · rw [mul_comm]
      exact W.scale _ _ (W.affine C hc)
    · rw [mul_comm]
      exact W.scale _ _ (W.affine F hf)
  · rw [map_sub,he,sub_self]

end Columns

theorem make_tests {M₀ M₁ M₂ : AddSubgroup E} (h₀ : Tested τ M₀)
    (hP : ∀ j, 1 ≤ j → j ≤ 5 → ∀ c : K, D.ι (D.σ c) * D.P j ∈ M₀)
    (W₁ : D.Columns M₁ 4 6 4) (h₁ : Tested τ M₁)
    (W₂ : D.Columns M₂ 3 3 5) (h₂ : Tested τ M₂) : D.Tests τ where
  upper a i hi hj ha := by
    intro hz
    have hm : D.upper a i ∈ M₀ := by
      unfold upper B
      apply M₀.sum_mem
      intro j h
      exact hP j (mem_Icc.mp h).1 ((mem_Icc.mp h).2.trans hj) (a j)
    have hh := D.scaled a hj
    rw [h₀ _ hm hz,mul_zero] at hh
    have hn : D.high a i = 0 := D.inj (hh.trans (map_zero _).symm)
    exact (D.nz a hi hj ha).1 (by rw [hn,map_zero])
  first a b p i j C F hi hij hj hc hf he := by
    have ht : ∀ k : ℕ, 1 ≤ k → k < 1 → p k = 0 := by intros; omega
    exact W₁.lift_eq h₁ a b p (by omega : i ≤ 4) hj hc hf
      (W₁.rat_term a b p i j 1 le_rfl ht (by omega) hj (by omega))
      (W₁.rat_term b a p j i 1 le_rfl ht (by omega) (by omega) (by omega)) he
  last a b p i j k C F hi hij hjk hk hc hf hz he := by
    have hz' : ∀ t ∈ Icc 1 i, p t = 0 := fun t ht => hz _ (Icc_subset_Icc le_rfl hij.le ht)
    have ht : ∀ t : ℕ, 1 ≤ t → t < j+1 → p t = 0 :=
      fun t h h' => hz _ (mem_Icc.mpr ⟨h,by omega⟩)
    refine W₂.lift_eq h₂ a b p (by omega : i ≤ 5) hk hc hf ?_
      (W₂.rat_term b a p k i (j+1) (by omega) ht (by omega) (by omega) (by omega)) he
    rw [(D.vanish_low a p hz').1,mul_zero,zero_mul]
    exact M₂.zero_mem

end Data

end Billiards.Jet
