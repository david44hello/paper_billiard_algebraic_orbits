-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetLinearChoice

/-- A transcendental coordinate has another value after extending the
ground field if its paired coordinate does not lie in its simple field.
Use equalizer descent only as supplied. -/
theorem select_pair {C M : Type} [Field C] [Field M] [Algebra C M] (x z : M)
    (hn : z ∉ IntermediateField.adjoin C ({x} : Set M))
    (desc : ∀ (B : IntermediateField C M) (y : M),
      (∀ (L : Type) [Field L] [Algebra B L] (f g : M →ₐ[B] L), f y = g y) → y ∈ B) :
    ∃ (L : Type) (_ : Field L) (f g : M →+* L),
      (∀ a : C, f (algebraMap C M a) = g (algebraMap C M a)) ∧ f x = g x ∧ f z ≠ g z := by
  classical
  let B : IntermediateField C M := IntermediateField.adjoin C ({x} : Set M)
  by_contra h
  apply hn
  apply desc B z
  intro L iL iA f g
  by_contra hne
  apply h
  have agree (y : M) (hy : y ∈ B) : f y = g y := by
    let b : B := ⟨y, hy⟩
    exact (f.commutes b).trans (g.commutes b).symm
  refine ⟨L, iL, f.toRingHom, g.toRingHom, ?_, ?_, hne⟩
  · intro a
    exact agree (algebraMap C M a) (B.algebraMap_mem a)
  · apply agree x
    change x ∈ IntermediateField.adjoin C ({x} : Set M)
    apply IntermediateField.subset_adjoin
    exact Set.mem_singleton x

end Billiards.JetLinearChoice
