-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetRecover
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

/-! A comparison of squared jets produces monic linear combinations
where the unknown second endpoint of the competing jet disappears. -/
variable {K R E S : Type} [Field K] [CharZero K] [CommRing R] [CommRing E] [CommRing S]

theorem affine_sum (σ : K →+* R) (x z : R) (m : ℕ) (a : ℕ → K) (F : ℕ → R)
    (h : ∀ n ∈ Icc 1 m, Affine σ x z (F n)) :
    Affine σ x z (B (σ ∘ a) F m) := by
  classical
  have hh : ∀ n, ∃ u v w, n ∈ Icc 1 m → F n = σ u * x + σ v * z + σ w := by
    intro n
    by_cases hn : n ∈ Icc 1 m
    · obtain ⟨u,v,w,he⟩ := h n hn
      exact ⟨u,v,w,fun _ => he⟩
    · exact ⟨0,0,0,fun h' => (hn h').elim⟩
  choose u v w he using hh
  refine ⟨B a u m,B a v m,B a w m,?_⟩
  simp only [B,Function.comp_apply,map_sum,map_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [he i hi]
  ring

namespace Data
variable (D : Data K R E) (τ : E →+* S)

def constMap : K →+* S := (τ.comp D.ι).comp D.σ

def shifted (p : ℕ → K) (j : ℕ) :=
  ∑ i ∈ Icc 1 j, D.emb p i * D.P (j-i)

def line (p U V : ℕ → K) (F : ℕ → R) (X Y r : S) (j : ℕ) :=
  τ D.root * (τ (D.shifted p j) + r * τ (D.P j)) =
  τ (D.ι (F j)) - D.constMap τ (p j) * r +
    D.constMap τ (U j) * X + D.constMap τ (V j) * Y

theorem use_line (p U V : ℕ → K) (F : ℕ → R) (X Y r : S) (m : ℕ)
    (h : ∀ j ∈ Icc 1 m, D.line τ p U V F X Y r j)
    (a : ℕ → K) (hu : B a U m = 0) (hv : B a V m = 0) :
    D.pivot τ a p m (B (D.σ ∘ a) F m) r := by
  have h1 : D.lower a p m = ∑ j ∈ Icc 1 m, D.emb a j * D.shifted p j := by
    unfold lower A shifted
    simp only [mul_sum,mul_assoc]
  have h2 : ∑ j ∈ Icc 1 m, D.constMap τ (a j) *
      (τ D.root * (τ (D.shifted p j) + r * τ (D.P j))) =
      τ D.root * (τ (D.lower a p m) + r * τ (D.upper a m)) := by
    rw [h1,upper,B,map_sum,map_sum,mul_sum,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [map_mul,emb,Function.comp_apply,constMap,RingHom.comp_apply]
    ring
  unfold pivot
  rw [← h2]
  have h3 : D.constMap τ (B a U m) * X + D.constMap τ (B a V m) * Y = 0 := by
    rw [hu,hv,map_zero,zero_mul,zero_add,zero_mul]
  rw [← add_zero (τ (D.ι _) - _),← h3]
  simp only [B,offset,map_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [h j hj]
  simp only [map_mul,Function.comp_apply,constMap,RingHom.comp_apply]
  ring

end Data

end Billiards.Jet
