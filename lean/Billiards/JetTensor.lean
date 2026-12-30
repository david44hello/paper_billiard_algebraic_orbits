-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetTensor

open scoped TensorProduct
/-- Injectivity of a tensor product map when independent scalars
stay independent against the first field. -/
theorem injective {C M K E : Type} [Field C] [Field M] [Field K] [CommRing E]
    [Algebra C M] [Algebra C K] (T : M ⊗[C] K →+* E) (φ : M →+* E) (c : K →+* E)
    (ht : ∀ x y, T (x ⊗ₜ[C] y) = φ x * c y)
    (hi : ∀ (I : Type) (b : I → K), LinearIndependent C b →
      ∀ (s : Finset I) (f : I → M), (∑ i ∈ s, φ (f i) * c (b i)) = 0 → ∀ i ∈ s, f i = 0) :
    Function.Injective T := by
  classical
  let b := Module.Free.chooseBasis C K
  let B := b.baseChange M
  have hker : ∀ z : M ⊗[C] K, T z = 0 → z = 0 := by
    intro z hz
    let s := (B.repr z).support
    have hrep : (∑ i ∈ s, (B.repr z i) ⊗ₜ[C] (b i)) = z := by
      calc
        _ = ∑ i ∈ s, B.repr z i • B i := by
          apply Finset.sum_congr rfl
          intro i _
          have hb : B i = (1 : M) ⊗ₜ[C] (b i) := by
            simp [B]
          rw [hb, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        _ = z := by
          simpa only [Finsupp.linearCombination_apply, Finsupp.sum, s] using
            B.linearCombination_repr z
    have hsum : (∑ i ∈ s, φ (B.repr z i) * c (b i)) = 0 := by
      rw [← hrep, map_sum] at hz
      simpa only [ht] using hz
    have hf := hi _ b b.linearIndependent s (B.repr z) hsum
    rw [← hrep]
    apply Finset.sum_eq_zero
    intro i his
    rw [hf i his, TensorProduct.zero_tmul]
  intro x y hxy
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, hxy, sub_self]

end Billiards.JetTensor
