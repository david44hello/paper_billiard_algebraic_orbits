-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetFiberCompare
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open JetLeibniz
variable (F : Type) [Field F]

/-- Distance in the two-label field before any change of coefficient
field. Coordinates a,b belong to the first endpoint and x,z to the second. -/
structure Length where
  D : Derivation ℤ F F
  Δ : Derivation ℤ F F
  x : F
  z : F
  a : F
  b : F
  l : F
  hn : l ≠ 0
  distance : l*l = (x-a)*(z-b)
  fixedX : D x = 0
  fixedZ : D z = 0
  da : D a ≠ 0
  db : D b ≠ 0
  pureA : ∀ n, Δ ((D : F → F)^[n] a) = 0
  pureB : ∀ n, Δ ((D : F → F)^[n] b) = 0

variable {F} [CharZero F] {K : Type} [Field K] [CharZero K]

namespace Length
variable (d : Length F) (j : F →+* K) (φ : F →+* PowerSeries K)
    (hh : ∀ x n, PowerSeries.coeff n (φ x) = j ((d.Δ : F → F)^[n] x / (n.factorial : F)))

def sample (i k : ℕ) := (d.Δ : F → F)^[k] ((d.D : F → F)^[i] d.l)
def row (y : F) (n : ℕ) := φ (coefficient d.D y n)
def shift (y : F) (n : ℕ) := if n = 0 then 0 else -j (coefficient d.D y n)

theorem row_zero (y : F) : d.row φ y 0 = φ y := by
  simp [row,coefficient]

theorem first_shift (y : F) (hy : d.D y ≠ 0) : d.shift j y 1 ≠ 0 := by
  simp [shift,coefficient,hy]

theorem row_square (i : ℕ) : squares (d.row φ d.l) i =
    coefficients (d.row φ (d.x-d.a)) (d.row φ (d.z-d.b)) i := by
  have he := congrArg (fun v => φ (coefficient d.D v i)) d.distance
  simp only [conv,map_sum,map_mul] at he
  exact he

include hh

theorem row_coeff (i k : ℕ) : PowerSeries.coeff k (d.row φ d.l i) =
    j (d.sample i k) / (i.factorial : K) / (k.factorial : K) := by
  have hi : (i.factorial : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have ht : d.Δ (i.factorial : F) = 0 := by simp
  have hdiv (a : F) : d.Δ (a / i.factorial) = d.Δ a / i.factorial := by
    apply (eq_div_iff hi).mpr
    have h := d.Δ.leibniz (a / (i.factorial : F)) (i.factorial : F)
    rw [div_mul_cancel₀ _ hi,ht,smul_zero,zero_add,smul_eq_mul,mul_comm] at h
    exact h.symm
  have hiter (k : ℕ) : (d.Δ : F → F)^[k] (coefficient d.D d.l i) =
      d.sample i k / i.factorial := by
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold sample at *
      rw [Function.iterate_succ_apply',ih,hdiv,Function.iterate_succ_apply']
  rw [row,hh,hiter,map_div₀,map_div₀,map_natCast,map_natCast]

theorem row_initial : PowerSeries.coeff 0 (d.row φ d.l 0) = j d.l := by
  simp [row_zero,hh]

theorem row_shift {x a : F} (hx : d.D x = 0)
    (ha : ∀ n, d.Δ ((d.D : F → F)^[n] a) = 0) (n : ℕ) (hn : n ≠ 0) :
    d.row φ (x-a) n = PowerSeries.C (d.shift j a n) := by
  have he (m : ℕ) : (d.D : F → F)^[m] (x-a) =
      (d.D : F → F)^[m] x - (d.D : F → F)^[m] a := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply',ih,map_sub]
  have hv : (d.D : F → F)^[n] x = 0 := by
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Function.iterate_succ_apply,hx]
      exact Function.iterate_fixed (map_zero d.D) _
  have hr := constant_expansion d.Δ j φ hh (ha n)
  have hi : (n.factorial : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [row,coefficient,he,hv,zero_sub,shift,ite_eq_right hn,coefficient]
  rw [neg_div,map_neg,map_neg PowerSeries.C,map_div₀ j]
  have hq : φ (((d.D : F → F)^[n] a) / n.factorial) =
        PowerSeries.C (j ((d.D : F → F)^[n] a) / j (n.factorial : F)) := by
    apply mul_right_cancel₀ (show φ (n.factorial:F) ≠ 0 from
      fun hh => hi (φ.injective (hh.trans (map_zero _).symm)))
    rw [← map_mul,div_mul_cancel₀ _ hi,hr,map_natCast,map_natCast]
    rw [← map_natCast (PowerSeries.C : K →+* PowerSeries K) n.factorial,← map_mul,div_mul_cancel₀ _ (by positivity)]
  exact congrArg Neg.neg hq

end Length

end Billiards.Jet
