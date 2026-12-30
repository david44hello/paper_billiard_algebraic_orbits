-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetUltra

open Filter
/-- Scalar evaluation at an ultrafilter takes values in a domain. -/
theorem domain {X : Type} (U : Ultrafilter X) :
    IsDomain (Germ U.toFilter ℂ) := by
  haveI : Nontrivial (Germ U.toFilter ℂ) := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h
    change (↑(fun _ : X => (0 : ℂ)) : Germ U.toFilter ℂ) =
      ↑(fun _ : X => (1 : ℂ)) at h
    have he : ∀ᶠ x in U.toFilter, (0 : ℂ) = 1 := Germ.coe_eq.mp h
    obtain ⟨_, hx⟩ := he.exists
    exact zero_ne_one hx
  haveI : NoZeroDivisors (Germ U.toFilter ℂ) := by
    constructor
    intro a b
    refine Germ.inductionOn₂ a b ?_
    intro f g
    change (↑(fun x : X => f x * g x) : Germ U.toFilter ℂ) =
        ↑(fun _ : X => (0 : ℂ)) →
      (↑f : Germ U.toFilter ℂ) = ↑(fun _ : X => (0 : ℂ)) ∨
      (↑g : Germ U.toFilter ℂ) = ↑(fun _ : X => (0 : ℂ))
    simp only [Germ.coe_eq]
    change (∀ᶠ x in U.toFilter, f x * g x = 0) →
      (∀ᶠ x in U.toFilter, f x = 0) ∨ (∀ᶠ x in U.toFilter, g x = 0)
    intro h
    simpa only [mul_eq_zero, Ultrafilter.eventually_or] using h
  exact NoZeroDivisors.to_isDomain _

end Billiards.JetUltra
