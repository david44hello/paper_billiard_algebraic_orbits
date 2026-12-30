-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetDerivation
public import Billiards.Periodic
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Phase Filter Set Topology Chords
namespace Generic
variable {I J : ParamInterval} (G : Generic I J)

def onAxis (q : Bool) (f : ℝ → ℝ) (z : Params) := f (axis q z)

theorem axAnalytic (q : Bool) (z : Params) : AnalyticAt ℝ (axis q) z := by
  cases q
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt z
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt z

structure Label (I J : ParamInterval) (q : Bool) where
  f : ℝ → ℝ
  analytic : ∀ z ∈ rectangle I J, AnalyticAt ℝ f (axis q z)
  regular : ∀ z ∈ rectangle I J, deriv f (axis q z) ≠ 0

variable {q : Bool} (p : Label I J q)

def Label.arg {q : Bool} (p : Label I J q) (z : Params) := p.f (axis q z)

theorem Label.an {q : Bool} (p : Label I J q) :
    AnalyticOnNhd ℝ p.arg (rectangle I J) :=
  fun z hz => (p.analytic z hz).comp (f := axis q) (axAnalytic q z)

theorem Label.rate {q : Bool} (p : Label I J q) :
    AnalyticOnNhd ℝ (fun z => ((deriv p.f (axis q z) : ℝ) : ℂ)) (rectangle I J) :=
  fun z hz => (Complex.ofRealCLM.analyticAt _).comp (f := fun z => deriv p.f (axis q z))
    ((p.analytic z hz).deriv.comp (f := axis q) (axAnalytic q z))

def pullA : Phase.A →+* G.A where
  toFun x := G.of (x.val ∘ p.arg) (fun z hz => (Phase.analytic x _).comp
    (f := p.arg) (p.an z hz))
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem varying (z : Params) : axis q (line q z (axis q z)) = axis q z := by rw [origin]
theorem ax_line (q : Bool) (z : Params) (t : ℝ) : axis q (line q z t) = t := by cases q <;> rfl
theorem ax_const (q : Bool) (z : Params) (t : ℝ) :
    axis q (line (!q) z t) = axis q z := by cases q <;> rfl

theorem box_nonempty (I J : ParamInterval) : (rectangle I J).Nonempty :=
  I.connected.nonempty.prod J.connected.nonempty

theorem pull_inj : Function.Injective (G.pullA p) := by
  intro x y h
  have he : EqOn (x.val ∘ p.arg) (y.val ∘ p.arg) (rectangle I J) := by
    apply (G.same (fun z hz => (Phase.analytic x _).comp (f := p.arg) (p.an z hz))
      (fun z hz => (Phase.analytic y _).comp (f := p.arg) (p.an z hz))).mp
    exact congrArg Subtype.val h
  obtain ⟨z,hz⟩ := box_nonempty I J
  have hf : ∃ᶠ u in 𝓝[≠] (p.f (axis q z)), x.val u = y.val u := by
    intro hn
    have hp := (p.analytic z hz).continuousAt
    have hb : line q z (axis q z) ∈ rectangle I J := by rwa [origin]
    have hc : p.f =ᶠ[𝓝 (axis q z)] fun _ => p.f (axis q z) := by
      filter_upwards [(line_analytic q z _).continuousAt.preimage_mem_nhds
        ((open_rect I J).mem_nhds hb), hp.eventually (eventually_nhdsWithin_iff.mp hn)]
        with t ht hne
      by_contra hnt
      apply hne hnt
      have hh := he (show line q z t ∈ rectangle I J from ht)
      simpa only [Function.comp_apply,Label.arg,ax_line] using hh
    have hder : HasDerivAt p.f 0 (axis q z) :=
      (hasDerivAt_const _ _).congr_of_eventuallyEq hc
    exact p.regular z hz hder.deriv
  exact Subtype.ext (x.property.1.eq_of_frequently_eq y.property.1 hf)

def pull : Phase.F →+* G.F :=
  IsFractionRing.lift (g := G.inc.comp (G.pullA p)) ((IsFractionRing.injective G.A G.F).comp (G.pull_inj p))

theorem pull_inc (x : Phase.A) :
    G.pull p (Phase.inc x) = G.inc (G.pullA p x) := by
  unfold pull Phase.inc
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem pull_const (c : ℂ) :
    G.pull p (scalarHom c) = G.constant c := G.pull_inc p (Phase.const c)

def speed := G.coeff _ p.rate

theorem speed_ne : G.speed p ≠ 0 := by
  intro h
  have he : G.coeff (fun z => ((deriv p.f (axis q z) : ℝ) : ℂ)) p.rate =
      G.coeff (fun _ => 0) (fun _ _ => analyticAt_const) :=
    h.trans (map_zero G.inc).symm
  obtain ⟨z,hz⟩ := box_nonempty I J
  exact Complex.ofReal_ne_zero.mpr (p.regular z hz) (G.same_coeff.mp he hz)

theorem pull_chain (x : Phase.A) :
    G.D q (G.pull p (Phase.inc x)) = G.speed p * G.pull p (Phase.D (Phase.inc x)) := by
  rw [Phase.D_inc,pull_inc,pull_inc]
  let hv : AnalyticOnNhd ℝ (x.val ∘ p.arg) (rectangle I J) :=
    fun z hz => (Phase.analytic x _).comp (f := p.arg) (p.an z hz)
  change G.D q (G.coeff _ hv) = _
  rw [G.D_coeff]
  have hx : AnalyticOnNhd ℝ ((Phase.diff x).val ∘ p.arg) (rectangle I J) :=
    fun z hz => (Phase.analytic (Phase.diff x) _).comp (f := p.arg) (p.an z hz)
  change _ = G.coeff _ p.rate * G.coeff _ hx
  rw [← G.mul _ _ p.rate hx]
  apply G.same_coeff.mpr
  intro z hz
  have hd := (Phase.analytic x (p.arg z)).differentiableAt.hasDerivAt.scomp (axis q z)
    (p.analytic z hz).differentiableAt.hasDerivAt
  have hle : (x.val ∘ p.arg) ∘ line q z = x.val ∘ p.f := by
    funext t
    simp only [Function.comp_apply,Label.arg,ax_line]
  change deriv ((x.val ∘ p.arg) ∘ line q z) (axis q z) =
    ((deriv p.f (axis q z) : ℝ) : ℂ) * deriv x.val (p.arg z)
  rw [hle]
  simpa [Complex.real_smul] using hd.deriv

end Generic

end Billiards.Jet
