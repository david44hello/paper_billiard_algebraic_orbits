-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetDiffSeries
public import Billiards.JetConstants
public import Billiards.JetTensor
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open scoped TensorProduct
variable {C M K E F : Type} [Field C] [Field M] [Field K] [CommRing E] [Field F]
    [Algebra C M] [Algebra C K]

/-- Extend a pair of compatible ring maps to their tensor product. -/
theorem pair_map (j : M →+* E) (c : K →+* E)
    (hc : ∀ t, j (algebraMap C M t) = c (algebraMap C K t)) :
    ∃ T : M ⊗[C] K →+* E, ∀ x y, T (x ⊗ₜ[C] y) = j x * c y := by
  letI : Algebra C E := (c.comp (algebraMap C K)).toAlgebra
  let g : M →ₐ[C] E := { toRingHom := j, commutes' := hc }
  let f : K →ₐ[C] E := { toRingHom := c, commutes' := fun _ => rfl }
  let T := Algebra.TensorProduct.lift g f (fun _ _ => mul_comm _ _)
  exact ⟨T.toRingHom,fun _ _ => rfl⟩

/-- Formal substitution of the moving arc remains faithful after adding
arbitrary constants. The parameter speed may change. -/
theorem tensor_taylor [CharZero K]
    (D : Derivation ℤ M M) (D' : Derivation ℤ F F)
    (e : M →+* F) (j : F →+* K) (s : F) (hs : s ≠ 0)
    (h : ∀ z, D' (e z) = s * e (D z))
    (hd : ∀ z : M, D z = 0 → ∃ t : C, algebraMap C M t = z)
    (φ : F →+* PowerSeries K)
    (hh : ∀ x n, PowerSeries.coeff n (φ x) = j ((D' : F → F)^[n] x / (n.factorial : F)))
    (hc : ∀ t, φ (e (algebraMap C M t)) = PowerSeries.C (algebraMap C K t)) :
    ∃ T : M ⊗[C] K →+* PowerSeries K, Function.Injective T ∧
      ∀ x y, T (x ⊗ₜ[C] y) = φ (e x) * PowerSeries.C y := by
  obtain ⟨Δ,he,hk⟩ := JetDiffSeries.chain D D' e j s hs h φ hh
  obtain ⟨T,ht⟩ := pair_map (φ.comp e) PowerSeries.C hc
  refine ⟨T,JetTensor.injective T (φ.comp e) PowerSeries.C ht ?_,ht⟩
  intro I b hb S a ha
  exact JetConstants.independent (φ.comp e) PowerSeries.C hc D Δ.toLinearMap.toAddMonoidHom
    (fun x y => Δ.leibniz x y) (φ s)
    (fun hh => hs (φ.injective (hh.trans (map_zero _).symm))) hd he hk b hb S a ha

theorem constant_expansion [CharZero K] (D : Derivation ℤ M M) (j : M →+* K)
    (φ : M →+* PowerSeries K)
    (hh : ∀ x n, PowerSeries.coeff n (φ x) = j ((D : M → M)^[n] x / (n.factorial : M)))
    {x : M} (h : D x = 0) : φ x = PowerSeries.C (j x) := by
  ext n
  rw [hh]
  cases n with
  | zero => simp
  | succ n =>
    have hz : (D : M → M)^[n] 0 = 0 :=
      Function.iterate_fixed (map_zero D) _
    rw [Function.iterate_succ_apply,h,hz]
    simp

end Billiards.Jet
