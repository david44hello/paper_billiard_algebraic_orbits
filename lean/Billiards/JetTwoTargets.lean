-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetTwoTargets

open Set Filter Topology
abbrev Pt := ℝ × ℝ
/-- An ultrafilter containing every dense open test sees equality
of analytic functions exactly when they agree everywhere. -/
theorem detect (I : Set Pt) (ho : IsOpen I) (hc : IsPreconnected I)
    (U : Ultrafilter Pt)
    (hu : ∀ V : Set Pt, IsOpen V → V ⊆ I → I ⊆ closure V → ∀ᶠ x in U.toFilter, x ∈ V)
    (f g : Pt → ℂ) (hf : AnalyticOnNhd ℝ f I) (hg : AnalyticOnNhd ℝ g I) :
    (f =ᶠ[U.toFilter] g) ↔ EqOn f g I := by
  constructor
  · intro heq
    by_contra hnot
    let V := I ∩ {x | f x - g x ≠ 0}
    have hv : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hcont : ContinuousAt (fun y => f y - g y) x :=
        (hf x hx.1).continuousAt.sub (hg x hx.1).continuousAt
      have hzero : ({0} : Set ℂ)ᶜ ∈ 𝓝 (f x - g x) :=
        isOpen_compl_singleton.mem_nhds hx.2
      exact inter_mem (ho.mem_nhds hx.1) (hcont hzero)
    have hd : I ⊆ closure V := by
      intro x hx
      by_contra hn
      have hN : (closure V)ᶜ ∈ 𝓝 x :=
        isClosed_closure.isOpen_compl.mem_nhds hn
      apply hnot
      apply hf.eqOn_of_preconnected_of_eventuallyEq hg hc hx
      filter_upwards [ho.mem_nhds hx, hN] with y hy hny
      by_contra hne
      have hyV : y ∈ V := ⟨hy, sub_ne_zero.mpr hne⟩
      exact hny (subset_closure hyV)
    obtain ⟨x, hxV, hxfg⟩ :=
      ((hu V hv inter_subset_left hd).and heq).exists
    exact hxV.2 (sub_eq_zero.mpr hxfg)
  · intro heq
    filter_upwards [hu I ho (fun _ hx => hx) subset_closure] with x hx
    exact heq hx

end Billiards.JetTwoTargets
