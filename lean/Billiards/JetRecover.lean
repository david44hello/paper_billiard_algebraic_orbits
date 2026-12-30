-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetCompare
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

namespace Data
variable {K R E S : Type} [Field K] [CommRing R] [IsDomain R] [CommRing E] [IsDomain E]
    [CommRing S] (D : Data K R E)

/-- The finite Taylor tests needed in the three comparisons. The second
and third tests are stated just for the expressions that arise. -/
structure Tests (τ : E →+* S) : Prop where
  upper : ∀ (a : ℕ → K) i, 1 ≤ i → i ≤ 5 → a i = 1 → τ (D.upper a i) ≠ 0
  first : ∀ a b p i j C F, 2 ≤ i → i < j → j ≤ 4 →
    Affine D.σ D.x D.z C → Affine D.σ D.x D.z F →
    τ (D.left a b p i j C F) = τ (D.root * D.right a b p i j C F) →
    D.left a b p i j C F = D.root * D.right a b p i j C F
  last : ∀ a b p i j k C F, 2 ≤ i → i < j → j < k → k ≤ 5 →
    Affine D.σ D.x D.z C → Affine D.σ D.x D.z F → (∀ n ∈ Icc 1 j, p n = 0) →
    τ (D.left a b p i k C F) = τ (D.root * D.right a b p i k C F) →
    D.left a b p i k C F = D.root * D.right a b p i k C F

theorem recover (τ : E →+* S) (ht : D.Tests τ) (hd : IsUnit (τ D.root))
    (p U V : ℕ → K) (r : S) (hn : U 1 ≠ 0 ∨ V 1 ≠ 0)
    (hc : ∀ m, 2 ≤ m → m ≤ 5 → ∀ a : ℕ → K, a m = 1 →
      (∑ j ∈ Icc 1 m, a j * U j) = 0 → (∑ j ∈ Icc 1 m, a j * V j) = 0 →
      ∃ C, Affine D.σ D.x D.z C ∧ D.pivot τ a p m C r) :
    ¬IsUnit r := by
  intro hr
  obtain ⟨i,j,k,hi,hij,hjk,hk,⟨a,ha,ha1,ha2⟩,⟨b,hb,hb1,hb2⟩,⟨c,hc',hc1,hc2⟩⟩ :=
    JetEliminate.three U V hn
  obtain ⟨F,hF,h1⟩ := hc i hi (by omega) a ha ha1 ha2
  obtain ⟨G,hG,h2⟩ := hc j (by omega) (by omega) b hb hb1 hb2
  obtain ⟨H,hH,h3⟩ := hc k (by omega) hk c hc' hc1 hc2
  have he := ht.first a b p i j F G hi hij (by omega) hF hG (D.cross_trunc τ h1 h2)
  obtain ⟨hl,hr'⟩ := D.separate a b p (by omega : i ≤ 5) (by omega : j ≤ 5) F G he
  have hz := D.coeff_zero a b p hi hij (by omega) ha hb F G hl
  have hz' : ∀ n ∈ Icc 1 i, p n = 0 := fun n hn => hz n (Icc_subset_Icc le_rfl hij.le hn)
  have hf := D.nonzero τ hd hr (ht.upper a i (by omega) (by omega) ha) hz' h1
  have he' := ht.last a c p i j k F H hi hij hjk hk hF hH hz (D.cross_trunc τ h1 h3)
  obtain ⟨_,hr''⟩ := D.separate a c p (by omega : i ≤ 5) hk F H he'
  have hp := D.ratio_pair a b p hij.le (by omega) F G hz' hr'
  have hq := D.ratio_pair a c p (by omega : i ≤ k) hk F H hz' hr''
  rw [show k-i = j-i+(k-j) by omega] at hq
  have nh := D.nz b (by omega : 1 ≤ j) (by omega) hb
  have nk := D.nz c (by omega : 1 ≤ k) hk hc'
  exact impossible D.σ D.v D.w D.vfix D.wfix D.x D.z D.d F G H
    (D.high a i) (D.high b j) (D.high c k) D.hx D.hz hF hG hf D.vd D.wd
    nh.1 nh.2 nk.1 nk.2 (j-i) (k-j) (by omega) (by omega) hp hq

end Data

end Billiards.Jet
