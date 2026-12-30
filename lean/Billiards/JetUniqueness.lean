-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetNonzero
public import Billiards.JetShifted
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

/-! A finite comparison in a quotient ring, followed by its application to
the 23-row Taylor truncation. No condition is made on the competitors'
tangents, curvature, higher relations or choice of square root. -/

variable {K R E S : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [CommRing S]

namespace Data

theorem unique (D : Data K R E) (τ : E →+* S) (hroot : IsUnit (τ D.root))
    {L : Subring E} (hl : D.fromRing L) (ht : TaylorTest (D.ι.comp D.σ) L τ)
    (hs : ∀ n ∈ Icc 1 5, ∃ C, Affine D.σ D.x D.z C ∧ squares D.L n = D.ι C)
    (p U V W : ℕ → K) (X Y : S) (T : ℕ → S)
    (hc : ∀ n ∈ Icc 1 5, squares T n =
      D.constMap τ (U n)*X + D.constMap τ (V n)*Y + D.constMap τ (W n))
    (hw : W 1 = 0) (hp : p 0 = 0) (ht0 : IsUnit (T 0))
    (he : ∀ n ∈ Icc 1 5, T n = τ (D.L n) + D.constMap τ (p n)) :
    ¬ IsUnit (T 0 - τ D.root) := by
  let r := T 0 - τ D.root
  have h0 : T 0 = τ (D.L 0) + r := by simp [Data.L,r,D.normalized]
  have ha : D.SquaredAffine := by
    intro j hj hj'
    obtain ⟨C,hC,hq⟩ := hs j (mem_Icc.mpr ⟨hj,by omega⟩)
    refine ⟨C,hC,?_⟩
    rw [← hq,squares]
    apply sum_congr rfl
    intro i hi
    unfold Data.L
    ring
  have hn : U 1 ≠ 0 ∨ V 1 ≠ 0 := by
    by_contra! h
    apply D.first_nonzero hl ht T (p 1) ht0 (he 1 (by decide))
    rw [hc 1 (by decide),h.1,h.2,hw]
    simp
  apply D.recover τ (D.tests_of_taylor ha hl ht) hroot p U V r hn
  intro m h2 h5 a ha hu hv
  let X' := D.constMap τ (2⁻¹)*X
  let Y' := D.constMap τ (2⁻¹)*Y
  have haux (j : ℕ) : ∃ C, j ∈ Icc 1 m →
      Affine D.σ D.x D.z C ∧ D.line τ p U V (fun _ => C) X' Y' r j := by
    by_cases hj : j ∈ Icc 1 m
    · obtain ⟨C,hC,hF⟩ := D.linear_form τ p U V W X Y r T hc hp h0 he hs j
        (Icc_subset_Icc le_rfl h5 hj)
      exact ⟨C,fun _ => ⟨hC,hF⟩⟩
    · exact ⟨0,fun hh => (hj hh).elim⟩
  choose F hF using haux
  exact ⟨_,affine_sum D.σ D.x D.z m a F (fun j hj => (hF j hj).1),
    D.use_line τ p U V F X' Y' r m (fun j hj => (hF j hj).2) a hu hv⟩

end Data
namespace Chart
variable {F : Type} [Field F] (G : Chart K R E)

theorem from_field (φ : F →+* E) (hf : ∀ n ≤ 5, G.L n ∈ φ.range) :
    ∀ n ≤ 5, G.P n ∈ φ.range := by
  obtain ⟨a,ha⟩ := hf 0 (by decide)
  have hn : a ≠ 0 := by
    rintro rfl
    exact G.nonzero.ne_zero (ha.symm.trans (map_zero φ))
  intro n hn'
  obtain ⟨b,hb⟩ := hf n hn'
  refine ⟨a⁻¹*b,?_⟩
  apply G.nonzero.mul_left_cancel
  rw [G.length,← ha,← map_mul,← mul_assoc,mul_inv_cancel₀ hn,one_mul,hb]

theorem compare (τ : E →+* S) (φ : F →+* E)
    (ht : TaylorTest (G.ι.comp G.σ) φ.range τ)
    (hx : G.ι G.x ∈ φ.range) (hz : G.ι G.z ∈ φ.range)
    (hl : ∀ n ≤ 5, G.L n ∈ φ.range)
    (p U V W : ℕ → K) (X Y : S) (T : ℕ → S)
    (hc : ∀ n ∈ Icc 1 5, squares T n =
      τ (G.ι (G.σ (U n)))*X + τ (G.ι (G.σ (V n)))*Y + τ (G.ι (G.σ (W n))))
    (hw : W 1 = 0) (hp : p 0 = 0) (ht0 : IsUnit (T 0))
    (he : ∀ n ∈ Icc 1 5, T n = τ (G.L n) + τ (G.ι (G.σ (p n)))) :
    ¬ IsUnit (T 0 - τ (G.L 0)) := by
  obtain ⟨D,hσ,hι,hdx,hdz,hr,hp',_⟩ := G.data
  have hd : D.L = G.L := by
    funext n
    rw [Data.L,hr,hp',G.length]
  have hm : D.fromRing φ.range := by
    unfold Data.fromRing
    rw [hr,hι,hdx,hdz,hp']
    exact ⟨hl 0 (by decide),hx,hz,G.from_field φ hl⟩
  have hh : TaylorTest (D.ι.comp D.σ) φ.range τ := by rw [hι,hσ]; exact ht
  have hk : D.constMap τ = (τ.comp G.ι).comp G.σ := by rw [Data.constMap,hι,hσ]
  rw [← hr]
  refine D.unique τ (by rw [hr]; exact G.nonzero.map τ) hm hh ?_ p U V W X Y T ?_ hw hp ht0 ?_
  · intro n hn
    rw [hd,hι,hσ,hdx,hdz]
    exact ⟨G.H n,⟨G.t n,G.u n,G.c n,rfl⟩,G.squared n hn⟩
  · rw [hk]; exact hc
  · rw [hk,hd]; exact he

end Chart

end Billiards.Jet
