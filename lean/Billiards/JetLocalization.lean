-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetLocalization

/-- Extend a chain rule from an integral subring to its fraction field. -/
theorem chain {A M F : Type} [CommRing A] [IsDomain A] [Field M] [Field F]
    [Algebra A M] [IsFractionRing A M]
    (D : Derivation ℤ M M) (D' : Derivation ℤ F F) (e : M →+* F) (s : F)
    (h : ∀ a, D' (e (algebraMap A M a)) = s * e (D (algebraMap A M a))) :
    ∀ x, D' (e x) = s * e (D x) := by
  intro x
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  change x * algebraMap A M (b : A) = algebraMap A M a at hab
  have hb : e (algebraMap A M (b : A)) ≠ 0 :=
    ((IsLocalization.map_units M b).map e).ne_zero
  have ha := h a
  rw [← hab] at ha
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h (b : A)] at ha
  apply mul_left_cancel₀ hb
  linear_combination ha

end Billiards.JetLocalization
