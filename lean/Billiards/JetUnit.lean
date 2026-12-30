-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetUnit

open PowerSeries

/-- The length of a competing jet with nonzero base distance is
a unit in the truncated series ring. -/
theorem unit_of_constant {K S : Type} [Field K] [CommRing S] (τ : PowerSeries K →+* S)
    (u : S) (f : PowerSeries K) (hf : τ f = u) (hne : coeff 0 f ≠ 0) : IsUnit u := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at hne
  have hu : IsUnit f := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr hne
  rw [← hf]
  exact hu.map τ

/-- Injection of the initial 23 coefficients into a truncation. -/
theorem test {K : Type} [Field K] (f : PowerSeries K)
    (h : Ideal.Quotient.mk (Ideal.span ({(X:PowerSeries K)^23} : Set (PowerSeries K))) f = 0) :
    ∀ i < 23, coeff i f = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff] at h
  exact h

end Billiards.JetUnit
