-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetLeibniz

open Finset
/-- Factorial-normalized iterates of a derivation multiply by
convolution. -/
def coefficient {K : Type} [Field K] (D : Derivation ℤ K K) (x : K) (n : ℕ) :=
  (D : K → K)^[n] x / (n.factorial : K)

private lemma iterate_add {K : Type} [Field K] (D : Derivation ℤ K K)
    (x y : K) (n : ℕ) :
    (D : K → K)^[n] (x + y) =
      (D : K → K)^[n] x + (D : K → K)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, map_add]

private lemma pascal_sum {K : Type} [Field K] (f : ℕ → K) (n : ℕ) :
    (∑ i ∈ range (n + 1), (n.choose i : K) * f i) +
      (∑ i ∈ range (n + 1), (n.choose i : K) * f (i + 1)) =
      ∑ i ∈ range (n + 2), ((n + 1).choose i : K) * f i := by
  have hstep :
      (∑ i ∈ range n, ((n + 1).choose (i + 1) : K) * f (i + 1)) =
        (∑ i ∈ range n, (n.choose i : K) * f (i + 1)) +
        (∑ i ∈ range n, (n.choose (i + 1) : K) * f (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [Finset.sum_range_succ' (fun i => (n.choose i : K) * f i) n,
      Finset.sum_range_succ (fun i => (n.choose i : K) * f (i + 1)) n,
      Finset.sum_range_succ' (fun i => ((n + 1).choose i : K) * f i) (n + 1),
      Finset.sum_range_succ
        (fun i => ((n + 1).choose (i + 1) : K) * f (i + 1)) n,
      hstep]
  simp only [Nat.choose_self, Nat.choose_zero_right]
  ring

private lemma iterate_mul {K : Type} [Field K] (D : Derivation ℤ K K)
    (x y : K) (n : ℕ) :
    (D : K → K)^[n] (x * y) =
      ∑ i ∈ range (n + 1), (n.choose i : K) *
        ((D : K → K)^[i] x * (D : K → K)^[n - i] y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have h : D (x * y) = x * D y + D x * y := by
      rw [D.leibniz]
      change x * D y + y * D x = _
      rw [mul_comm y (D x)]
    rw [Function.iterate_succ_apply, h, iterate_add,
        ih x (D y), ih (D x) y]
    rw [← pascal_sum
      (fun i => (D : K → K)^[i] x * (D : K → K)^[n + 1 - i] y) n]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [show n + 1 - i = n - i + 1 by omega,
          Function.iterate_succ_apply]
    · refine Finset.sum_congr rfl ?_
      intro i _
      rw [show n + 1 - (i + 1) = n - i by omega,
          Function.iterate_succ_apply]

theorem conv {K : Type} [Field K] [CharZero K] (D : Derivation ℤ K K) (x y : K) (n : ℕ) :
    coefficient D (x*y) n =
      ∑ i ∈ range (n+1), coefficient D x i * coefficient D y (n-i) := by
  unfold coefficient
  rw [iterate_mul, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hnat : n.choose i * i.factorial * (n - i).factorial = n.factorial := by
    simpa only [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hi'
  have hfac : (n.choose i : K) * (i.factorial : K) *
      ((n - i).factorial : K) = (n.factorial : K) := by
    exact_mod_cast hnat
  have hn : (n.factorial : K) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hi0 : (i.factorial : K) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero i
  have hni : ((n - i).factorial : K) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - i)
  rw [div_mul_div_comm, div_eq_div_iff hn (mul_ne_zero hi0 hni), ← hfac]
  ring

end Billiards.JetLeibniz
