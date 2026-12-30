-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetAmalgam

open scoped TensorProduct
/-- Two fields above an embedded common subfield map compatibly
to a larger field. -/
theorem join {M K L : Type} [Field M] [Field K] [Field L]
    (f : M →+* K) (g : M →+* L) :
    ∃ (N : Type) (_ : Field N) (h : K →+* N) (j : L →+* N),
      ∀ t, h (f t) = j (g t) := by
  letI : Algebra M K := f.toAlgebra
  letI : Algebra M L := g.toAlgebra
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (K ⊗[M] L)
  letI : I.IsMaximal := hI
  letI : Field ((K ⊗[M] L) ⧸ I) := Ideal.Quotient.field I
  let q := Ideal.Quotient.mk I
  let a : K →ₐ[M] K ⊗[M] L := Algebra.TensorProduct.includeLeft
  let b : L →ₐ[M] K ⊗[M] L := Algebra.TensorProduct.includeRight
  refine ⟨(K ⊗[M] L) ⧸ I, inferInstance,
    q.comp a.toRingHom, q.comp b.toRingHom, ?_⟩
  intro t
  exact congrArg q ((a.commutes t).trans (b.commutes t).symm)

end Billiards.JetAmalgam
