-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetRange

open Finset
/-- Squared separation in isotropic coordinates is the product
of two difference series. Each positive row is affine in the two
base differences because the positive rows are scalar coefficients. -/
theorem affine {K S : Type} [Field K] [CommRing S]
    (c : K →+* S) (X Y : ℕ → S) (a b : ℕ → K) (ha : a 0 = 0) (hb : b 0 = 0)
    (hx : ∀ i ∈ Icc 1 5, X i = c (a i)) (hy : ∀ i ∈ Icc 1 5, Y i = c (b i))
    (n : ℕ) (hn : n ∈ Icc 1 5) :
    (∑ j ∈ range (n+1), X j * Y (n-j)) =
      c (b n) * X 0 + c (a n) * Y 0 +
        c (∑ j ∈ range (n+1), a j * b (n-j)) := by
  have hn1 := (mem_Icc.mp hn).1
  have hn5 := (mem_Icc.mp hn).2
  have h0 : 0 ∈ range n := mem_range.mpr (by omega)
  have hsplit {R : Type} [CommRing R] (f : ℕ → R) :
      (∑ j ∈ range (n+1), f j) =
        f 0 + (∑ j ∈ (range n).erase 0, f j) + f n := by
    rw [sum_range_succ, add_sum_erase _ f h0]
  have hmid :
      (∑ j ∈ (range n).erase 0, X j * Y (n-j)) =
        ∑ j ∈ (range n).erase 0, c (a j * b (n-j)) := by
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨hj0, hjn⟩ := mem_erase.mp hj
    have hjlt := mem_range.mp hjn
    have hj₁ : j ∈ Icc 1 5 := mem_Icc.mpr (by omega)
    have hj₂ : n-j ∈ Icc 1 5 := mem_Icc.mpr (by omega)
    rw [hx j hj₁, hy (n-j) hj₂, map_mul]
  rw [hsplit (fun j => X j * Y (n-j)),
      hsplit (fun j => a j * b (n-j))]
  simp only [Nat.sub_zero, Nat.sub_self, ha, hb, zero_mul, mul_zero,
    zero_add, add_zero, map_sum]
  rw [hmid, hx n hn, hy n hn]
  ring

end Billiards.JetRange
