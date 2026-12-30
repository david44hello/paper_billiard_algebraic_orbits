-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

namespace Billiards.FractionShift
/-- Extend an analytic translation isomorphism to the meromorphic field. -/
theorem extend_shift {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (u : R ≃+* R) :
    ∃ σ : K ≃+* K, ∀ a, σ (algebraMap R K a) = algebraMap R K (u a) := by
  refine ⟨(IsFractionRing.ringEquivOfRingEquiv u : K ≃+* K), ?_⟩
  intro a
  simp

end Billiards.FractionShift
