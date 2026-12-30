-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetFiberDegree

open Polynomial
/-- A polynomial over an algebraically closed field with one root
and nonzero derivative at that root is linear. -/
theorem degree {K : Type} [Field K] [IsAlgClosed K] (p : K[X]) (x : K)
    (h : p.eval x = 0) (hd : p.derivative.eval x ≠ 0)
    (hu : ∀ y, p.eval y = 0 → y = x) : p.natDegree = 1 := by
  have hdiv : X - C x ∣ p := dvd_iff_isRoot.mpr h
  obtain ⟨q, hq⟩ := hdiv
  have hx : q.eval x ≠ 0 := by
    intro he
    apply hd
    simp [hq, derivative_mul, he]
  have hq0 : q ≠ 0 := by
    intro hz
    apply hx
    simp [hz]
  have hdeg : q.natDegree = 0 := by
    by_contra hpos
    have hdeg' : q.degree ≠ 0 := by
      intro hz
      apply hpos
      unfold Polynomial.natDegree
      rw [hz] <;> rfl
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg'
    have hy' : q.eval y = 0 := hy
    have hyx : y = x := hu y (by simp [hq, hy'])
    apply hx
    rw [← hyx]
    exact hy'
  rw [hq, natDegree_mul (X_sub_C_ne_zero x) hq0, natDegree_X_sub_C,
    hdeg, add_zero]

end Billiards.JetFiberDegree
