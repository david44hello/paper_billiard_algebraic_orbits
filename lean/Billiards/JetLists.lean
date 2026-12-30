-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetTaylor
public import Billiards.JetReduce
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

variable {K R E S : Type} [Field K] [CharZero K] [CommRing R]
    [CommRing E] [CommRing S]

/-- Three affine columns, the positive-index rational products,
and the three affine multiples of each radical column. -/
abbrev ColIndex (m r : ℕ) := Fin 3 ⊕ Fin m ⊕ (Fin 3 × Fin r)

namespace Data
variable (D : Data K R E)

def basis3 : Fin 3 → E := ![D.ι D.x, D.ι D.z, 1]

def list {m : ℕ} (pairs : Fin m → ℕ × ℕ) (r : ℕ) : ColIndex m r → E
  | .inl i => D.basis3 i
  | .inr (.inl t) => D.root ^ 2 * D.P (pairs t).1 * D.P (pairs t).2
  | .inr (.inr (i,j)) => D.root * D.basis3 i * D.P (j.val+1)

/-- The terms in the lists are all Taylor series of elements of one
differential field, before adjoining the scalar coefficients. -/
def fromRing (L : Subring E) := D.root ∈ L ∧ D.ι D.x ∈ L ∧ D.ι D.z ∈ L ∧ ∀ j ≤ 5, D.P j ∈ L

theorem list_mem {L : Subring E} (hl : D.fromRing L)
    {m : ℕ} (pairs : Fin m → ℕ × ℕ) (r : ℕ) (hr : r ≤ 5)
    (hp : ∀ t, (pairs t).1 ≤ 5 ∧ (pairs t).2 ≤ 5) (i) :
    D.list pairs r i ∈ L := by
  obtain ⟨h1,h2,h3,h4⟩ := hl
  have hb (j) : D.basis3 j ∈ L := by
    fin_cases j
    · exact h2
    · exact h3
    · exact L.one_mem
  rcases i with j|(t|⟨j,k⟩)
  · exact hb _
  · exact L.mul_mem (L.mul_mem (L.pow_mem h1 _) (h4 _ (hp t).1)) (h4 _ (hp t).2)
  · exact L.mul_mem (L.mul_mem h1 (hb j)) (h4 _ (k.isLt.trans_le hr))

theorem affine_basis (M : AddSubgroup E)
    (hs : ∀ a : K, ∀ z ∈ M, D.ι (D.σ a) * z ∈ M)
    (e : E) (hb : ∀ i, e * D.basis3 i ∈ M)
    {C : R} (hc : Affine D.σ D.x D.z C) : e * D.ι C ∈ M := by
  obtain ⟨a,b,c,rfl⟩ := hc
  have hx : e * D.ι D.x ∈ M := hb 0
  have hz : e * D.ι D.z ∈ M := hb 1
  have h1 : e * 1 ∈ M := hb 2
  have hh := M.add_mem (M.add_mem (hs a _ hx) (hs b _ hz)) (hs c _ h1)
  simp only [map_add,map_mul]
  convert hh using 1
  ring

variable {τ : E →+* S} {L : Subring E}

theorem build_columns (hd : D.SquaredAffine) (hl : D.fromRing L)
    (ht : TaylorTest (D.ι.comp D.σ) L τ) {m h n r : ℕ} (pairs : Fin m → ℕ × ℕ)
    (hsize : 3 + m + 3*r ≤ 23) (hr : r ≤ 5) (hh : h ≤ 4)
    (hp : ∀ t, (pairs t).1 ≤ 5 ∧ (pairs t).2 ≤ 5)
    (hc : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ h → i+j ≤ n → ∃ t, pairs t = (i,j)) :
    ∃ M, D.Columns M h n r ∧ Tested τ M := by
  have hm : Fintype.card (ColIndex m r) ≤ 23 := by
    simp only [ColIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨M,hm',hf,hs⟩ := ht _ hm (D.list pairs r) (D.list_mem hl pairs r hr hp)
  have ha (C : R) (hC : Affine D.σ D.x D.z C) : D.ι C ∈ M := by
    have hb (i) : D.basis3 i ∈ M := hf (.inl i)
    simpa using D.affine_basis M hs 1 (by simpa using hb) hC
  refine ⟨M, ⟨hs,ha,D.complete_pair hd M hs ha hh ?_,?_⟩,hm'⟩
  · have he (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ h) (ht : i+j ≤ n) :
        D.root^2 * D.P i * D.P j ∈ M := by
      obtain ⟨t,he⟩ := hc i j hi hij hj ht
      simpa only [list,he] using hf (.inr (.inl t))
    intro i j h1 h2 hi hj hn
    rcases le_total i j with h'|h'
    · exact he i j h1 h' hj hn
    · rw [mul_right_comm]
      exact he j i h2 h' hi (by omega)
  · intro C hC j hj hj'
    let k : Fin r := ⟨j-1,by omega⟩
    have hb (i) : D.root * D.P j * D.basis3 i ∈ M := by
      have hz : k.val + 1 = j := by dsimp [k]; omega
      rw [mul_right_comm]
      simpa only [list,hz] using hf (.inr (.inr (i,k)))
    rw [mul_right_comm]
    exact D.affine_basis M hs _ hb hC

end Data

end Billiards.Jet
