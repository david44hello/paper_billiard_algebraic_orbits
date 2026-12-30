-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetData
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

namespace Data
variable {K R E S : Type} [Field K] [CommRing R] [IsDomain R] [CommRing E] [IsDomain E]
    [CommRing S] (D : Data K R E)

/-- Two monic rows, after lifting the first cross identity to full series. -/
theorem coeff_zero (a b p : ℕ → K) {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ 4)
    (ha : a i = 1) (hb : b j = 1) (C F : R) (he : D.left a b p i j C F = 0) :
    ∀ n ∈ Icc 1 j, p n = 0 := by
  have heq : D.ι D.d * (D.lower a p i * D.upper b j - D.lower b p j * D.upper a i) =
      D.ι (C * D.offset b p j - F * D.offset a p i) := by
    unfold left rational at he
    rw [D.sq] at he
    rw [map_sub,map_mul,map_mul]
    linear_combination he
  have hzero := vanish_through_second D.ι D.inj D.v (D.σ ∘ a) (D.σ ∘ b) D.Q (D.σ ∘ p) D.P D.d
    (C * D.offset b p j - F * D.offset a p i) i j hi hij (by simp [ha]) (by simp [hb])
    (fun _ hn => D.scale _ (by omega)) D.vd (fun _ hn => D.vn _ (by omega))
    (fun n _ hn => by simpa [D.vfix] using hn) (D.ratio _ _ hi hij hj) heq
  intro n hn
  have h := congrArg D.v (hzero n hn)
  simpa only [Function.comp_apply, D.vfix, map_zero] using h

theorem vanish_low (a p : ℕ → K) {i : ℕ} (hz : ∀ n ∈ Icc 1 i, p n = 0) :
    D.lower a p i = 0 ∧ D.offset a p i = 0 := by
  refine ⟨(vanish (D.emb a) D.P (D.emb p) i ?_).1,
    (vanish (D.σ ∘ a) D.Q (D.σ ∘ p) i ?_).2⟩
  · intro n hn
    simp [emb,hz n hn]
  · intro n hn
    simp [hz n hn]

theorem ratio_pair (a b p : ℕ → K) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ 5)
    (C F : R) (hz : ∀ n ∈ Icc 1 i, p n = 0) (he : D.right a b p i j C F = 0) :
    C * D.high b j = F * D.high a i * D.d ^ (j-i) := by
  obtain ⟨hl,ho⟩ := D.vanish_low a p hz
  unfold right radical at he
  rw [hl,ho,map_zero,mul_zero,zero_mul,sub_zero,add_zero] at he
  exact scale_pair D.ι D.inj D.d C F _ _ _ _ i j hi (D.scaled a (hi.trans hj))
    (D.scaled b hj) (sub_eq_zero.mp he)

def pivot (τ : E →+* S) (a p : ℕ → K) (i : ℕ) (C : R) (r : S) : Prop :=
  τ D.root * (τ (D.lower a p i) + r * τ (D.upper a i)) =
    τ (D.ι C) - τ (D.ι (D.offset a p i)) * r

theorem cross_trunc (τ : E →+* S) {a b p : ℕ → K} {i j : ℕ} {C F : R} {r : S}
    (h1 : D.pivot τ a p i C r) (h2 : D.pivot τ b p j F r) :
    τ (D.left a b p i j C F) = τ (D.root * D.right a b p i j C F) :=
  cross τ _ _ _ _ _ _ _ _ _ r h1 h2

theorem nonzero (τ : E →+* S) (hd : IsUnit (τ D.root))
    {a p : ℕ → K} {i : ℕ} {C : R} {r : S}
    (hr : IsUnit r) (ht : τ (D.upper a i) ≠ 0)
    (hz : ∀ n ∈ Icc 1 i, p n = 0) (h : D.pivot τ a p i C r) : C ≠ 0 := by
  rintro rfl
  obtain ⟨hf,hg⟩ := D.vanish_low a p hz
  unfold pivot at h
  rw [hf,hg,map_zero,map_zero,map_zero,zero_mul,sub_zero,zero_add] at h
  exact ht (hr.mul_left_cancel (hd.mul_left_cancel (by simpa using h)))

end Data

end Billiards.Jet
