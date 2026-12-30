-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetConvolve

open PowerSeries Finset
theorem coeff_conv {K : Type} [Field K] (f g : ℕ → PowerSeries K) (m n : ℕ) :
    coeff n (∑ i ∈ range (m+1), f i*g (m-i)) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1), coeff j (f i)*coeff (n-j) (g (m-i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun a b => coeff a (f i) * coeff b (g (m - i))) (n := n)

/-- Realize arbitrary finite row data as coefficients; use full
sequences since the tail entries will be set to zero. -/
theorem realize {K : Type} [Field K] (f : ℕ → ℕ → K) :
    ∃ g : ℕ → PowerSeries K, ∀ i j, coeff j (g i) = f i j := by
  refine ⟨fun i => PowerSeries.mk (f i), ?_⟩
  intro i j
  exact PowerSeries.coeff_mk _ _

end Billiards.JetConvolve
