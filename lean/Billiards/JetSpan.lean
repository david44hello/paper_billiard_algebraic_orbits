-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetRecover
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

namespace Data
variable {K R E S : Type} [Field K] [CommRing R] [CommRing E] [CommRing S]
    (D : Data K R E)

/-- The three types of columns in the second and third Taylor tests.
The parameters bound each rational index, their sum, and each radical
index respectively. -/
structure Columns (M : AddSubgroup E) (h n r : ℕ) : Prop where
  scale : ∀ c : K, ∀ z ∈ M, D.ι (D.σ c) * z ∈ M
  affine : ∀ C, Affine D.σ D.x D.z C → D.ι C ∈ M
  pair : ∀ i j, i ≤ h → j ≤ h → 1 ≤ i+j → i+j ≤ n → D.root^2 * D.P i * D.P j ∈ M
  radical : ∀ C, Affine D.σ D.x D.z C → ∀ j, 1 ≤ j → j ≤ r →
    D.root * D.ι C * D.P j ∈ M

theorem scalar_offset (a p : ℕ → K) (i : ℕ) :
    D.offset a p i = D.σ (B a p i) := by
  simp only [offset,B,map_sum,map_mul,Function.comp_apply]

theorem lower_diff (a p : ℕ → K) (m : ℕ) :
    D.lower a p m - D.ι (D.offset a p m) =
    ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 j, D.emb a j * D.emb p i * (D.P (j-i) -
      if i = j then 1 else 0) := by
  unfold lower A offset B
  rw [map_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  simp only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_Icc.mpr ⟨(mem_Icc.mp hj).1,le_rfl⟩,ite_true,emb,Function.comp_apply,map_mul]

namespace Columns
variable {D} {M : AddSubgroup E} {h n r : ℕ}

theorem upper_rad (W : D.Columns M h n r)
    {C : R} (hc : Affine D.σ D.x D.z C)
    (a : ℕ → K) {m : ℕ} (hm : m ≤ r) :
    D.root * D.ι C * D.upper a m ∈ M := by
  unfold upper B
  rw [mul_sum]
  apply M.sum_mem
  intro i hi
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
  rw [mul_left_comm]
  exact W.scale (a i) _ (W.radical C hc i hi1 (hi2.trans hm))

theorem low_rad (W : D.Columns M h n r) (a p : ℕ → K) {m : ℕ} (hm : m ≤ r) :
    D.root * (D.lower a p m - D.ι (D.offset a p m)) ∈ M := by
  rw [D.lower_diff,mul_sum]
  apply M.sum_mem
  intro j hj
  rw [mul_sum]
  apply M.sum_mem
  intro i hi
  split_ifs with he
  · rw [he,Nat.sub_self,D.normalized,sub_self,mul_zero,mul_zero]
    exact M.zero_mem
  rw [sub_zero,mul_left_comm,mul_assoc (D.emb a j)]
  apply W.scale (a j)
  apply W.scale (p i)
  have h1 : Affine D.σ D.x D.z 1 := ⟨0,0,1,by simp⟩
  have hj' := mem_Icc.mp hj
  have hi' := mem_Icc.mp hi
  simpa using W.radical 1 h1 (j-i) (by omega) (by omega)

theorem radical_mem (W : D.Columns M h n r) (a b p : ℕ → K) {i j : ℕ}
    (hi : i ≤ r) (hj : j ≤ r) {C F : R}
    (hc : Affine D.σ D.x D.z C) (hf : Affine D.σ D.x D.z F) :
    D.root * D.right a b p i j C F ∈ M := by
  have he : D.root * D.right a b p i j C F =
      D.root*D.ι C*D.upper b j - D.root*D.ι F*D.upper a i -
      D.ι (D.offset b p j)*(D.root*(D.lower a p i-D.ι (D.offset a p i))) +
      D.ι (D.offset a p i)*(D.root*(D.lower b p j-D.ι (D.offset b p j))) := by
    unfold right Jet.radical
    ring
  rw [he]
  apply M.add_mem
  · apply M.sub_mem
    · exact M.sub_mem (W.upper_rad hc b hj) (W.upper_rad hf a hi)
    · exact (D.scalar_offset b p j).symm ▸ W.scale _ _ (W.low_rad a p hi)
  · exact (D.scalar_offset a p i).symm ▸ W.scale _ _ (W.low_rad b p hj)

theorem rat_term (W : D.Columns M h n r) (a b p : ℕ → K) (i j l : ℕ)
    (hl : 1 ≤ l) (hz : ∀ k, 1 ≤ k → k < l → p k = 0)
    (hi : i-l ≤ h) (hj : j ≤ h) (hs : i-l+j ≤ n) :
    D.root^2 * D.lower a p i * D.upper b j ∈ M := by
  unfold lower upper
  rw [cut _ _ _ _ _ hl (fun k hk hk' => by simp [emb,hz k hk hk'])]
  unfold tailA B
  rw [mul_sum]
  apply M.sum_mem
  intro z hzz
  rw [mul_sum,sum_mul]
  apply M.sum_mem
  intro t ht
  rw [mul_sum,sum_mul]
  apply M.sum_mem
  intro k hk
  have ht' := mem_Icc.mp ht
  have hk' := mem_Icc.mp hk
  have hz' := mem_Icc.mp hzz
  have hm := W.scale (a t) _ (W.scale (p k) _ (W.scale (b z) _
    (W.pair (t-k) z (by omega) (by omega) (by omega) (by omega))))
  simp only [emb,Function.comp_apply]
  convert hm using 1
  ring

end Columns
end Data

end Billiards.Jet
