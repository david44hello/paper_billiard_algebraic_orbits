-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetNoncritical

open Polynomial

private theorem derivative_zero_of_dvd {K : Type} [Field K]
    {p : K[X]} (hdvd : p ∣ p.derivative) : p.derivative = 0 := by
  by_contra hd
  have hp : p ≠ 0 := by
    intro h
    apply hd
    rw [h, map_zero]
  have hlt : p.derivative.degree < p.degree := by
    apply Polynomial.degree_derivative_lt
    exact hp
  exact (not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd hd)) hlt

private theorem constant_of_derivative_zero {K : Type} [Field K] [CharZero K]
    {p : K[X]} (hd : p.derivative = 0) :
    p = Polynomial.C (p.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hn : (n : K) + 1 ≠ 0 := by
      exact_mod_cast (show n + 1 ≠ 0 by omega)
    have h := congrArg (fun r : K[X] => r.coeff n) hd
    simpa [coeff_derivative, coeff_C, mul_eq_zero, hn, Nat.succ_eq_add_one] using h

private theorem derivative_zero_of_cross_mul {K : Type} [Field K]
    {p q : K[X]} (hc : IsCoprime p q)
    (h : p.derivative * q = p * q.derivative) :
    p.derivative = 0 := by
  apply derivative_zero_of_dvd
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨a * p.derivative + b * q.derivative, ?_⟩
  calc
    p.derivative = (a * p + b * q) * p.derivative := by
      rw [hab, one_mul]
    _ = a * p * p.derivative + b * (p.derivative * q) := by ring
    _ = p * (a * p.derivative + b * q.derivative) := by
      rw [h]
      ring

/-- A reduced nonconstant rational function in characteristic zero
has nonzero Wronskian of its numerator and denominator. -/
theorem wronskian {C M : Type} [Field C] [Field M] [Algebra C M] [CharZero C]
    (x y : M) (hx : Transcendental C x) (hy : Transcendental C y)
    (p q : C[X]) (hc : IsCoprime p q)
    (hn : aeval x q ≠ 0) (he : y * aeval x q = aeval x p) :
    aeval x p.derivative - y * aeval x q.derivative ≠ 0 := by
  intro h
  have hw : p.derivative * q = p * q.derivative := by
    by_contra hne
    apply hx
    refine ⟨p.derivative * q - p * q.derivative, sub_ne_zero.mpr hne, ?_⟩
    rw [map_sub, map_mul, map_mul, sub_eq_zero.mp h, ← he]
    ring
  have hdp : p.derivative = 0 :=
    derivative_zero_of_cross_mul hc hw
  have hdq : q.derivative = 0 := by
    apply derivative_zero_of_cross_mul hc.symm
    rw [mul_comm q.derivative, ← hw, mul_comm q]
  have hp : p = Polynomial.C (p.coeff 0) :=
    constant_of_derivative_zero hdp
  have hq : q = Polynomial.C (q.coeff 0) :=
    constant_of_derivative_zero hdq
  have hq0 : q.coeff 0 ≠ 0 := by
    intro hz
    apply hn
    rw [hq, hz, map_zero, map_zero]
  apply hy
  refine ⟨X * q - p, ?_, ?_⟩
  · intro hz
    rw [hq, hp] at hz
    have h1 := congrArg (fun r : C[X] => r.coeff 1) hz
    apply hq0
    simpa [coeff_mul_C, coeff_C] using h1
  · rw [map_sub, map_mul, aeval_X, sub_eq_zero]
    rw [hq, hp] at he
    rw [hq, hp]
    simpa only [aeval_C] using he

end Billiards.JetNoncritical
