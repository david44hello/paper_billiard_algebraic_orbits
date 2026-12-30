-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetShift

open Finset

/-- A change p in the pure first label and r in the pure second label. -/
theorem shift {S : Type} [CommRing S] (D p T : ℕ → S) (r : S)
    (hp : p 0 = 0) (h0 : T 0 = D 0 + r)
    (h : ∀ j ∈ Icc 1 5, T j = D j + p j) (n : ℕ) (hn : n ∈ Icc 1 5) :
    (∑ j ∈ range (n+1), T j * T (n-j)) =
      (∑ j ∈ range (n+1), D j * D (n-j)) +
      (∑ j ∈ range (n+1), p j * p (n-j)) +
      2 * ((∑ i ∈ Icc 1 n, p i * D (n-i)) + r * D n + r * p n) := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have hi1 : Icc 1 (1 : ℕ) = {1} := by decide
  have hi2 : Icc 1 (2 : ℕ) = {1, 2} := by decide
  have hi3 : Icc 1 (3 : ℕ) = {1, 2, 3} := by decide
  have hi4 : Icc 1 (4 : ℕ) = {1, 2, 3, 4} := by decide
  have hi5 : Icc 1 (5 : ℕ) = {1, 2, 3, 4, 5} := by decide
  obtain ⟨hn₁, hn₅⟩ := mem_Icc.mp hn
  interval_cases n <;>
    norm_num [sum_range_succ, hi1, hi2, hi3, hi4, hi5,
      hp, h0, h1, h2, h3, h4, h5] <;>
    ring

end Billiards.JetShift
