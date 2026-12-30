-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcNormalize
open Set
/-- A positive continuous periodic density has a bijective real primitive. -/
theorem monotone_primitive (L : ℝ) (hl : 0 < L) (f : ℝ → ℝ)
    (hc : Continuous f) (hp : Function.Periodic f L) (hf : ∀ x, 0 < f x) :
    ∃ F : ℝ → ℝ, Function.Bijective F ∧ ∀ x, HasDerivAt F (f x) x := by
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hF (x : ℝ) : HasDerivAt F (f x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hc.intervalIntegrable 0 x
    · exact hc.stronglyMeasurable.stronglyMeasurableAtFilter
    · exact hc.continuousAt
  have hmono : StrictMono F := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hF x).deriv]
    exact hf x
  have hcont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hzero : F 0 = 0 := by
    simp [F]
  have hpos : 0 < F L := by
    simpa only [hzero] using hmono hl
  have hper (t : ℝ) : f (t + L) = f t := hp t
  have hstep (x : ℝ) : F (x + L) = F L + F x := by
    have htranslate : (∫ t in (0 : ℝ)..x, f (t + L)) = F x := by
      simp only [F, hper]
    rw [intervalIntegral.integral_comp_add_right, zero_add] at htranslate
    rw [← htranslate]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 L) (hc.intervalIntegrable L (x + L))).symm
  have hiter (n : ℕ) (x : ℝ) :
      F (x + (n : ℝ) * L) = F x + (n : ℝ) * F L := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hstep, ih]
      ring
  refine ⟨F, ⟨hmono.injective, ?_⟩, hF⟩
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt (|y| / F L)
  have hbound : |y| < (n : ℝ) * F L := (div_lt_iff₀ hpos).mp hn
  have hright : F ((n : ℝ) * L) = (n : ℝ) * F L := by
    simpa only [zero_add, hzero] using hiter n 0
  have hleft := hiter n (-((n : ℝ) * L))
  rw [neg_add_cancel, hzero] at hleft
  have hlower : F (-((n : ℝ) * L)) ≤ y := by
    linarith only [hleft, (abs_lt.mp hbound).1]
  have hupper : y ≤ F ((n : ℝ) * L) := by
    linarith only [hright, (abs_lt.mp hbound).2]
  have hab : -((n : ℝ) * L) ≤ (n : ℝ) * L :=
    hmono.le_iff_le.mp (hlower.trans hupper)
  have hy : y ∈ Icc (F (-((n : ℝ) * L))) (F ((n : ℝ) * L)) :=
    ⟨hlower, hupper⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hcont.continuousOn hy
  exact ⟨x, hx⟩

end Billiards.ArcNormalize
