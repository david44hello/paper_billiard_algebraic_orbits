-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetChart
public import Billiards.JetPivot
public import Billiards.JetShift
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

namespace Data
variable {K R E S : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [CommRing S] (D : Data K R E) (τ : E →+* S)

def L (j : ℕ) := D.root * D.P j

theorem linear_form (p U V W : ℕ → K) (X Y r : S) (T : ℕ → S)
    (hc : ∀ n ∈ Icc 1 5, squares T n =
      D.constMap τ (U n)*X + D.constMap τ (V n)*Y + D.constMap τ (W n))
    (hp : p 0 = 0) (ht0 : T 0 = τ (D.L 0) + r)
    (ht : ∀ n ∈ Icc 1 5, T n = τ (D.L n) + D.constMap τ (p n))
    (hs : ∀ n ∈ Icc 1 5, ∃ C, Affine D.σ D.x D.z C ∧ squares D.L n = D.ι C)
    (n : ℕ) (hn : n ∈ Icc 1 5) :
    ∃ F, Affine D.σ D.x D.z F ∧
      D.line τ p U V (fun _ => F) (D.constMap τ (2⁻¹)*X) (D.constMap τ (2⁻¹)*Y) r n := by
  obtain ⟨C,hC,hs'⟩ := hs n hn
  let H := D.σ (W n) - C - D.σ (squares p n)
  let u : K := 2⁻¹
  refine ⟨D.σ u * H,?_,?_⟩
  · obtain ⟨a,b,c,he⟩ := hC
    refine ⟨-u*a,-u*b,u*(W n-c-squares p n),?_⟩
    unfold H
    rw [he]
    simp only [map_mul,map_neg,map_sub]
    ring
  · have shift := JetShift.shift (τ ∘ D.L) (D.constMap τ ∘ p) T r
      (by simp [hp]) ht0 ht n hn
    have aux : (∑ i ∈ Icc 1 n, D.constMap τ (p i) * τ (D.L (n-i))) =
        τ D.root * τ (D.shifted p n) := by
      rw [shifted,map_sum,mul_sum]
      apply sum_congr rfl
      intro i hi
      simp only [constMap,L,emb,Function.comp_apply,RingHom.comp_apply,map_mul]
      ring
    have sqmap {A : Type} [CommRing A] (f : A →+* S) (g : ℕ → A) :
        (∑ j ∈ range (n+1), f (g j)*f (g (n-j))) = f (squares g n) := by
      simp only [squares,map_sum,map_mul]
    simp only [Function.comp_apply] at shift
    rw [sqmap τ D.L,sqmap (D.constMap τ) p,aux,hs',show
      (∑ j ∈ range (n+1), T j * T (n-j)) = _ from hc n hn] at shift
    have h2 : D.constMap τ u * 2 = 1 := by
      have hz := congrArg (D.constMap τ) (inv_mul_cancel₀ (by norm_num : (2:K) ≠ 0))
      simpa only [u,map_mul,map_one,map_ofNat] using hz
    unfold line H
    simp only [constMap,RingHom.comp_apply,L,map_mul,map_sub] at h2 shift ⊢
    linear_combination
      -τ (D.ι (D.σ u)) * shift -
        (τ D.root * (τ (D.shifted p n) + r * τ (D.P n)) + τ (D.ι (D.σ (p n))) * r) * h2

end Data

end Billiards.Jet
