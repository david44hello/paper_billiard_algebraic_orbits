-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetUniqueness
public import Billiards.JetUnit
public import Billiards.JetRange
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open PowerSeries
variable {K R F : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [Field F]

abbrev truncation (K : Type) [Field K] :=
  Ideal.Quotient.mk (Ideal.span ({(X:PowerSeries K)^23} : Set (PowerSeries K)))

def coefficients (X Y : ℕ → PowerSeries K) (n : ℕ) :=
  ∑ i ∈ range (n+1), X i * Y (n-i)

theorem trunc_eq {f g : PowerSeries K}
    (he : ∀ j < 23, coeff j f = coeff j g) :
    truncation K f = truncation K g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [map_sub,he _ hj,sub_self]

/-- The first 5 by 22 mixed coefficients suffice, without any
nondegeneracy of the two competing endpoint jets. -/
theorem series_comparison (G : Chart K R (PowerSeries K))
    (D : Derivation ℤ F F) (j : F →+* K) (φ : F →+* PowerSeries K)
    (hh : ∀ x n, coeff n (φ x) = j ((D : F → F)^[n] x / (n.factorial : F)))
    (hC : G.ι.comp G.σ = PowerSeries.C)
    (hx : G.ι G.x ∈ φ.range) (hz : G.ι G.z ∈ φ.range) (hl : ∀ n ≤ 5, G.L n ∈ φ.range)
    (T A B : ℕ → PowerSeries K) (a b : ℕ → K)
    (ha : a 0 = 0) (hb : b 0 = 0)
    (ha' : ∀ i ∈ Icc 1 5, A i = C (a i)) (hb' : ∀ i ∈ Icc 1 5, B i = C (b i))
    (ht0 : coeff 0 (T 0) ≠ 0)
    (hc : ∀ i ∈ Icc 1 5, ∀ n < 23, coeff n (squares T i) = coeff n (coefficients A B i))
    (hm : ∀ i ∈ Icc 1 5, ∀ n ∈ Icc 1 22, coeff n (T i) = coeff n (G.L i)) :
    coeff 0 (T 0) = coeff 0 (G.L 0) := by
  let τ := truncation K
  let p := fun i => if i = 0 then 0 else coeff 0 (T i - G.L i)
  let w := fun i => ∑ k ∈ range (i+1), a k * b (i-k)
  have hw : w 1 = 0 := by simp [w,sum_range_succ,ha,hb]
  have ht : TaylorTest (G.ι.comp G.σ) φ.range τ := by
    rw [hC]
    exact taylor_test D j φ hh τ JetUnit.test
  have hσ (c : K) : G.ι (G.σ c) = C c := DFunLike.congr_fun hC c
  have hct (i) (hi : i ∈ Icc 1 5) :
      squares (τ ∘ T) i = τ (G.ι (G.σ (b i))) * τ (A 0) +
      τ (G.ι (G.σ (a i))) * τ (B 0) + τ (G.ι (G.σ (w i))) := by
    have he : τ (squares T i) = τ (coefficients A B i) := trunc_eq (hc i hi)
    rw [coefficients,JetRange.affine C A B a b ha hb ha' hb' i hi] at he
    simpa only [squares,map_sum,map_add,map_mul,Function.comp_apply,hσ,w] using he
  have he (i) (hi : i ∈ Icc 1 5) :
      (τ ∘ T) i = τ (G.L i) + τ (G.ι (G.σ (p i))) := by
    rw [Function.comp_apply,hσ,← map_add]
    apply trunc_eq
    intro n hn
    obtain ⟨hi',_⟩ := mem_Icc.mp hi
    by_cases hz : n = 0
    · subst n
      simp [p,show i ≠ 0 by omega]
    rw [map_add,coeff_C_of_ne_zero hz,add_zero]
    exact hm i hi n (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hn := G.compare τ φ ht hx hz hl p b a w (τ (A 0)) (τ (B 0)) (τ ∘ T)
    hct hw (by simp [p]) (JetUnit.unit_of_constant τ _ (T 0) rfl ht0) he
  by_contra hne
  apply hn
  apply JetUnit.unit_of_constant τ _ (T 0 - G.L 0) (map_sub τ _ _)
  rw [map_sub]
  exact sub_ne_zero.mpr hne

end Billiards.Jet
