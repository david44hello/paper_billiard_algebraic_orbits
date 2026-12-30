-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetPowerSeries

open PowerSeries
/-- A ring map into a series ring for testing simple zeros. -/
theorem series_map {K L : Type} [Field K] [Field L] [CharZero L] (j : K →+* L)
    (D : Derivation ℤ K K)
    (h : ∀ x y : K, ∀ n : ℕ,
      (D : K → K)^[n] (x*y) / (n.factorial : K) =
        ∑ i ∈ Finset.range (n+1), ((D : K → K)^[i] x / (i.factorial : K)) *
          ((D : K → K)^[n-i] y / ((n-i).factorial : K))) :
    ∃ φ : K →+* PowerSeries L, ∀ x n,
      coeff n (φ x) = j ((D : K → K)^[n] x / (n.factorial : K)) := by
  let f : K → PowerSeries L := fun x =>
    PowerSeries.mk fun n => j ((D : K → K)^[n] x / (n.factorial : K))
  have hf (x : K) (n : ℕ) :
      coeff n (f x) = j ((D : K → K)^[n] x / (n.factorial : K)) := by
    simp [f, PowerSeries.coeff_mk]
  have hzero (n : ℕ) : (D : K → K)^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_zero]
  have hone : D 1 = 0 := by
    have e : D 1 = D 1 + D 1 := by
      simpa only [one_mul, one_smul] using D.leibniz (1 : K) 1
    exact add_left_cancel (e.symm.trans (add_zero (D 1)).symm)
  have hadd (x y : K) (n : ℕ) :
      (D : K → K)^[n] (x + y) =
        (D : K → K)^[n] x + (D : K → K)^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ih, map_add]
  have f_zero : f 0 = 0 := by
    apply PowerSeries.ext
    intro n
    rw [hf, hzero, zero_div, map_zero, map_zero]
  have f_one : f 1 = 1 := by
    apply PowerSeries.ext
    intro n
    rw [hf, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply, hone, hzero]
      simp
  have f_add (x y : K) : f (x + y) = f x + f y := by
    apply PowerSeries.ext
    intro n
    rw [hf, hadd, add_div, map_add, map_add, hf, hf]
  have f_mul (x y : K) : f (x * y) = f x * f y := by
    apply PowerSeries.ext
    intro n
    rw [hf, h x y n, map_sum, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun a b : ℕ => coeff a (f x) * coeff b (f y))]
    simp only [map_mul, hf]
  exact ⟨{
    toFun := f
    map_one' := f_one
    map_mul' := f_mul
    map_zero' := f_zero
    map_add' := f_add
  }, hf⟩

end Billiards.JetPowerSeries
