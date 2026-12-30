-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetSquares

open Finset
/-- Squaring a truncated distance jet in isotropic coordinates gives
the same bivariate convolution as the Euclidean bilinear product. -/
theorem isotropic {K : Type} [Field K] (I : K) (hi : I^2 = -1)
    (D X Y : ℕ → ℕ → K) (m n : ℕ)
    (h : (∑ i ∈ range (m+1), ∑ j ∈ range (n+1), D i j * D (m-i) (n-j)) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
        (X i j * X (m-i) (n-j) + Y i j * Y (m-i) (n-j))) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (n+1), D i j * D (m-i) (n-j)) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
        (X i j + I * Y i j) * (X (m-i) (n-j) - I * Y (m-i) (n-j)) := by
  have hxy :
      (∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
        X i j * Y (m-i) (n-j)) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
        Y i j * X (m-i) (n-j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl ?_
    intro i him
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl ?_
    intro j hjn
    have hmi : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp him)
    have hnj : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hjn)
    rw [mul_comm]
    congr 2 <;> omega
  have hexpand (i j : ℕ) :
      (X i j + I * Y i j) * (X (m-i) (n-j) - I * Y (m-i) (n-j)) =
        (X i j * X (m-i) (n-j) + Y i j * Y (m-i) (n-j)) +
        I * (Y i j * X (m-i) (n-j) - X i j * Y (m-i) (n-j)) := by
    linear_combination -(Y i j * Y (m-i) (n-j)) * hi
  rw [h]
  simp only [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [hxy, sub_self, mul_zero, add_zero]

end Billiards.JetSquares
