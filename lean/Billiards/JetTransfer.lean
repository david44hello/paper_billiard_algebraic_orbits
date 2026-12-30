-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetActual
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Filter Set Topology Chords
namespace Generic
variable {I J : ParamInterval} (G : Generic I J) (A : ArcPair I J)
local instance alg : Algebra ℂ G.F := G.constant.toAlgebra

/-- Recover one rational function over the complex constants, independent
of the point where the germ is read. -/
theorem eval_grid (P : JetPolynomial 5 22) :
    ∃ h : AnalyticOnNhd ℝ (fun z => MvPolynomial.eval (A.ab 5 22 z) P) (rectangle I J),
      MvPolynomial.aeval (G.length A).grid P = G.coeff _ h := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C,MvPolynomial.aeval_C]
    exact ⟨fun _ _ => analyticAt_const,rfl⟩
  | add p q hp hq =>
    obtain ⟨ha,ha'⟩ := hp
    obtain ⟨hb,hb'⟩ := hq
    simp only [map_add,ha',hb']
    exact ⟨fun z hz => (ha z hz).add (hb z hz),(G.add _ _ ha hb).symm⟩
  | mul_X p i hp =>
    obtain ⟨ha,ha'⟩ := hp
    obtain ⟨hb,hb'⟩ := G.grid_at A i
    simp only [map_mul,MvPolynomial.eval_X,MvPolynomial.aeval_X,ha',hb']
    exact ⟨fun z hz => (ha z hz).mul (hb z hz),(G.mul _ _ ha hb).symm⟩

include G in
theorem rational (hg : ¬ IsCircle A.curve) :
    RationalOn (rectangle I J) A.D (A.ab 5 22) := by
  have hr := (G.length A).rational (k := ℂ) (fun _ _ _ j => G.unique A hg j)
  obtain ⟨P,Q,hQ,he⟩ := JetProject.present (G.length A).grid _ hr
  obtain ⟨hp,hp'⟩ := G.eval_grid A P
  obtain ⟨hq,hq'⟩ := G.eval_grid A Q
  rw [hq'] at hQ he
  rw [hp'] at he
  have ha : AnalyticOnNhd ℝ (fun z => (A.D z : ℂ)) (rectangle I J) :=
    fun z hz => (Complex.ofRealCLM.analyticAt _).comp (f := A.D) (A.analytic_D z hz)
  change G.coeff _ ha * _ = _ at he
  rw [← G.mul _ _ ha hq] at he
  have hf := G.same_coeff.mp he
  refine ⟨P,Q,?_⟩
  intro z hz
  constructor
  · intro h
    apply hQ
    have h0 : AnalyticOnNhd ℝ (fun _ : Params => (0:ℂ)) (rectangle I J) :=
      fun _ _ => analyticAt_const
    have h' := hq.eqOn_of_preconnected_of_eventuallyEq h0
      (I.connected.isPreconnected.prod J.connected.isPreconnected) hz h
    exact ((G.same_coeff (hg := h0)).mpr h').trans (map_zero G.inc)
  · filter_upwards [(open_rect I J).mem_nhds hz] with v hv
    exact (hf hv).symm

theorem exists_generic (I J : ParamInterval) : Nonempty (Generic I J) := by
  have hn : ¬Generically (rectangle I J) (fun _ => False) := by
    rintro ⟨V,_,_,h,he⟩
    have hv : V = ∅ := Set.eq_empty_of_forall_notMem he
    rw [hv,closure_empty] at h
    exact (box_nonempty I J).not_subset_empty h
  obtain ⟨U,_,hd⟩ := JetBadPoint.failure _ (open_rect I J) (fun _ => False) hn
  exact ⟨U,hd⟩

end Generic

end Billiards.Jet
