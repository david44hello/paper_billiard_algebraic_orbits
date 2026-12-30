-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcAnchor
open Set Filter Topology

private lemma eventually_anchor (L : ℝ) (hl : 0 < L) (f : ℝ → ℝ) (a : ℝ)
    (hf : deriv f a ≠ 0) :
    ∀ᶠ b in 𝓝[≠] a, f a ≠ f b ∧ |f a - f b| < L := by
  have hd : DifferentiableAt ℝ f a := by
    by_contra h
    exact hf (deriv_zero_of_not_differentiableAt h)
  have hs : Tendsto (slope f a) (𝓝[≠] a) (𝓝 (deriv f a)) :=
    hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hn : ∀ᶠ b in 𝓝[≠] a, slope f a b ≠ 0 :=
    hs.eventually (eventually_ne_nhds hf)
  have hc : ∀ᶠ b in 𝓝 a, dist (f b) (f a) < L :=
    (Metric.tendsto_nhds.mp hd.continuousAt.tendsto) L hl
  have hc' : ∀ᶠ b in 𝓝[≠] a, dist (f b) (f a) < L :=
    hc.filter_mono nhdsWithin_le_nhds
  filter_upwards [hn, hc'] with b hb hdist
  constructor
  · intro he
    apply hb
    simp [slope, he]
  · rw [dist_comm, Real.dist_eq] at hdist
    exact hdist

/-- Two nearby anchors can be chosen distinct modulo L in both coordinates. -/
theorem anchors (L : ℝ) (hl : 0 < L) (I : Set ℝ) (ho : IsOpen I) (hi : I.Nonempty)
    (p q : ℝ → ℝ)
    (hp : ∀ x ∈ I, deriv p x ≠ 0) (hq : ∀ x ∈ I, deriv q x ≠ 0) :
    ∃ a ∈ I, ∃ b ∈ I, (p a ≠ p b ∧ |p a - p b| < L) ∧
      (q a ≠ q b ∧ |q a - q b| < L) := by
  obtain ⟨a, ha⟩ := hi
  have hI : ∀ᶠ b in 𝓝[≠] a, b ∈ I :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha)
  have hp' := eventually_anchor L hl p a (hp a ha)
  have hq' := eventually_anchor L hl q a (hq a ha)
  obtain ⟨b, hb, hpb, hqb⟩ := (hI.and (hp'.and hq')).exists
  exact ⟨a, ha, b, hb, hpb, hqb⟩

end Billiards.ArcAnchor
