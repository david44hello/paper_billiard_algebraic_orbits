-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetExtension
public import Billiards.JetQuotient
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open scoped TensorProduct
variable {C M K F : Type} [Field C] [Field M] [Field K] [Field F]
    [Algebra C M] [Algebra C K] [CharZero M] [CharZero K]

/-- Work over the field of meromorphic functions on the parametrized
oval. Two embeddings over the two isotropic coordinates replace the
fibers of the smooth projective model. -/
structure Fiber (C M K : Type) [Field C] [Field M] [Field K]
    [Algebra C M] [Algebra C K] where
  x : M
  z : M
  a : K
  b : K
  v : M →ₐ[C] K
  w : M →ₐ[C] K
  vx : v x = a
  vz : v z ≠ b
  wx : w x ≠ a
  wz : w z = b
  D : Derivation ℤ M M
  dx : D x ≠ 0
  kills : ∀ t : C, D (algebraMap C M t) = 0
  constants : ∀ u : M, D u = 0 → ∃ t : C, algebraMap C M t = u

namespace Fiber
variable (B : Fiber C M K)

def scalar : K →+* M ⊗[C] K :=
  (Algebra.TensorProduct.includeRight : K →ₐ[C] M ⊗[C] K).toRingHom

def first (B : Fiber C M K) := B.x ⊗ₜ[C] (1 : K) - scalar B.a
def second (B : Fiber C M K) := B.z ⊗ₜ[C] (1 : K) - scalar B.b

theorem point (u : M →ₐ[C] K) :
    ∃ h : M ⊗[C] K →+* K, (∀ t : K, h (scalar t) = t) ∧
      h B.first = u B.x - B.a ∧ h B.second = u B.z - B.b := by
  obtain ⟨h,hh⟩ := pair_map u.toRingHom (RingHom.id K) (C := C) u.commutes
  have hf (t : K) : h (scalar t) = t := by
    change h ((1:M) ⊗ₜ[C] t) = t
    rw [hh,map_one,one_mul]
    rfl
  refine ⟨h,hf,?_,?_⟩
  · rw [first,map_sub,hh,hf,map_one,mul_one]; rfl
  · rw [second,map_sub,hh,hf,map_one,mul_one]; rfl

theorem expand (D : Derivation ℤ F F) (e : M →+* F) (j : F →+* K) (s : F)
    (hs : s ≠ 0) (he : ∀ z, D (e z) = s * e (B.D z))
    (hj : ∀ t : C, j (e (algebraMap C M t)) = algebraMap C K t)
    (φ : F →+* PowerSeries K)
    (hh : ∀ x n, PowerSeries.coeff n (φ x) = j ((D : F → F)^[n] x / (n.factorial : F))) :
    ∃ h : M ⊗[C] K →+* PowerSeries K, Function.Injective h ∧
      h.comp scalar = PowerSeries.C ∧
      h B.first = φ (e B.x) - PowerSeries.C B.a ∧
      h B.second = φ (e B.z) - PowerSeries.C B.b := by
  have hc (t : C) : φ (e (algebraMap C M t)) = PowerSeries.C (algebraMap C K t) := by
    rw [constant_expansion D j φ hh (show D (e (algebraMap C M t)) = 0 by
      rw [he,B.kills,map_zero,mul_zero]),hj]
  obtain ⟨h,hin,ht⟩ := tensor_taylor B.D D e j s hs he B.constants φ hh hc
  have hf (t : K) : h (scalar t) = PowerSeries.C t := by
    change h ((1:M) ⊗ₜ[C] t) = _
    rw [ht,map_one,map_one,one_mul]
  refine ⟨h,hin,RingHom.ext hf,?_,?_⟩
  · rw [first,map_sub,ht,hf,map_one,mul_one]
  · rw [second,map_sub,ht,hf,map_one,mul_one]

theorem simple :
    ∃ h : M ⊗[C] K →+* PowerSeries K, Function.Injective h ∧
      (h (B.first * B.second)).order = 1 := by
  obtain ⟨φ,hh⟩ := taylor_exists B.D B.v.toRingHom
  obtain ⟨h,hi,_,hx,hz⟩ := B.expand B.D (RingHom.id M) B.v.toRingHom 1 one_ne_zero
    (by simp) B.v.commutes φ hh
  have hx0 : PowerSeries.coeff 0 (h B.first) = 0 := by
    rw [hx,map_sub,hh,PowerSeries.coeff_zero_C]
    simp [B.vx]
  have hx1 : PowerSeries.coeff 1 (h B.first) ≠ 0 := by
    simp [hx,hh,B.dx]
  have hz0 : PowerSeries.coeff 0 (h B.second) ≠ 0 := by
    rw [hz,map_sub,hh,PowerSeries.coeff_zero_C]
    simpa using sub_ne_zero.mpr B.vz
  have h1 : (h B.first).order = ↑(1:ℕ) := by
    apply PowerSeries.order_eq_nat.mpr
    exact ⟨hx1,fun i hi => by rw [show i = 0 by omega]; exact hx0⟩
  have h0 : (h B.second).order = ↑(0:ℕ) :=
    PowerSeries.order_eq_nat.mpr ⟨hz0,fun i hi => by omega⟩
  refine ⟨h,hi,?_⟩
  rw [map_mul,PowerSeries.order_mul,h1,h0]
  simp

end Fiber

end Billiards.Jet
