-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetFiber
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open scoped TensorProduct
variable {C M K F : Type} [Field C] [Field M] [Field K] [Field F]
    [Algebra C M] [Algebra C K] [CharZero M] [CharZero K]

namespace Fiber
variable (B : Fiber C M K)

/-- The 5 by 22 comparison from two embeddings of the moving field.
The first coordinate pair and the entire competing jet may be taken
over any common field of characteristic zero. -/
theorem compare
    (D : Derivation ℤ F F) (e : M →+* F) (j : F →+* K) (s : F)
    (hs : s ≠ 0) (he : ∀ z, D (e z) = s * e (B.D z))
    (hj : ∀ t : C, j (e (algebraMap C M t)) = algebraMap C K t)
    (φ : F →+* PowerSeries K)
    (hh : ∀ x n, PowerSeries.coeff n (φ x) = j ((D : F → F)^[n] x / (n.factorial : F)))
    (ha : PowerSeries.C B.a ∈ φ.range) (hb : PowerSeries.C B.b ∈ φ.range)
    (L : ℕ → PowerSeries K) (hL : ∀ n ≤ 5, L n ∈ φ.range)
    (hn : PowerSeries.coeff 0 (L 0) ≠ 0)
    (hd : L 0 ^ 2 = (φ (e B.x) - PowerSeries.C B.a) * (φ (e B.z) - PowerSeries.C B.b))
    (u t c : ℕ → K) (hu : u 1 ≠ 0) (ht : t 1 ≠ 0) (hc : c 1 = 0)
    (hQ : ∀ n ∈ Icc 1 5, squares L n =
      PowerSeries.C (t n)*(φ (e B.x) - PowerSeries.C B.a) +
      PowerSeries.C (u n)*(φ (e B.z) - PowerSeries.C B.b) + PowerSeries.C (c n))
    (T A Z : ℕ → PowerSeries K) (a b : ℕ → K)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha' : ∀ i ∈ Icc 1 5, A i = PowerSeries.C (a i))
    (hb' : ∀ i ∈ Icc 1 5, Z i = PowerSeries.C (b i))
    (ht0 : PowerSeries.coeff 0 (T 0) ≠ 0)
    (hsq : ∀ i ∈ Icc 1 5, ∀ n < 23,
      PowerSeries.coeff n (squares T i) = PowerSeries.coeff n (coefficients A Z i))
    (hm : ∀ i ∈ Icc 1 5, ∀ n ∈ Icc 1 22,
      PowerSeries.coeff n (T i) = PowerSeries.coeff n (L i)) :
    PowerSeries.coeff 0 (T 0) = PowerSeries.coeff 0 (L 0) := by
  obtain ⟨ι,inj,hC,hx,hz⟩ := B.expand D e j s hs he hj φ hh
  letI : IsDomain (M ⊗[C] K) := Function.Injective.isDomain ι inj
  obtain ⟨v,hv,hvx,hvz⟩ := B.point B.v
  obtain ⟨w,hw,hwx,hwz⟩ := B.point B.w
  obtain ⟨ψ,hψ,h1⟩ := B.simple
  have hconst (q : K) : ι (scalar q) = PowerSeries.C q := DFunLike.congr_fun hC q
  have hvx' : v B.first = 0 := hvx.trans (sub_eq_zero.mpr B.vx)
  have hwz' : w B.second = 0 := hwz.trans (sub_eq_zero.mpr B.wz)
  have hd' : L 0 ^ 2 = ι (B.first * B.second) := by rw [map_mul,hx,hz,hd]
  have hq (n : ℕ) (h : n ∈ Icc 1 5) :
      squares L n = ι (scalar (t n)*B.first + scalar (u n)*B.second + scalar (c n)) := by
    simp only [map_add,map_mul,hconst,hx,hz,hQ n h]
  have hn' : IsUnit (L 0) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at hn
    exact PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
  let G : Chart K (M ⊗[C] K) (PowerSeries K) :=
    ⟨scalar,ι,inj,B.first,B.second,v,w,hv,hw,hvx',
      hvz.trans_ne (sub_ne_zero.mpr B.vz),hwx.trans_ne (sub_ne_zero.mpr B.wx),hwz',
      ψ,hψ,h1,L,hn',hd',u,t,hu,ht,c,hc,hq⟩
  have hx' : ι B.first ∈ φ.range := hx.symm ▸ φ.range.sub_mem ⟨_,rfl⟩ ha
  have hz' : ι B.second ∈ φ.range := hz.symm ▸ φ.range.sub_mem ⟨_,rfl⟩ hb
  exact series_comparison G D j φ hh hC hx' hz' hL T A Z a b ha0 hb0 ha' hb' ht0 hsq hm

end Fiber

end Billiards.Jet
