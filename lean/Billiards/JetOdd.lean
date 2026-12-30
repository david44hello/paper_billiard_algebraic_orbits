-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetOdd

open PowerSeries
/-- Radical separation by a simple zero under a series substitution. -/
theorem odd {R K : Type} [CommRing R] [IsDomain R] [Field K]
    (φ : R →+* PowerSeries K) (hφ : Function.Injective φ)
    (d A B : R) (hd : (φ d).order = 1)
    (h : A^2 = d * B^2) : A = 0 ∧ B = 0 := by
  by_cases hB : B = 0
  · exact ⟨by simpa [hB] using h, hB⟩
  have hb : (φ B).order ≠ ⊤ := by
    intro htop
    apply hB
    apply hφ
    rw [map_zero]
    exact PowerSeries.order_eq_top.mp htop
  have ho := congrArg PowerSeries.order (congrArg φ h)
  simp only [pow_two, map_mul, PowerSeries.order_mul, hd] at ho
  generalize (φ B).order = b at hb ho
  lift b to ℕ using hb
  generalize (φ A).order = a at ho
  have ha : a ≠ ⊤ := by
    intro htop
    rw [htop] at ho
    simpa using ho.symm
  lift a to ℕ using ha
  norm_cast at ho
  omega

end Billiards.JetOdd
