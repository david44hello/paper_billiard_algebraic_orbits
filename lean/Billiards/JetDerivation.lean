-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetGerms
public import Billiards.DiffField
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Filter Set Topology Chords

namespace Generic
variable {I J : ParamInterval} (G : Generic I J)

def axis (q : Bool) (z : Params) := if q then z.1 else z.2
def line (q : Bool) (z : Params) (s : ℝ) := if q then (s,z.2) else (z.1,s)
def part (q : Bool) (f : Params → ℂ) (z : Params) :=
  deriv (f ∘ line q z) (axis q z)

theorem origin (q : Bool) (z : Params) : line q z (axis q z) = z := by
  cases q <;> rfl

theorem line_analytic (q : Bool) (z : Params) (s : ℝ) : AnalyticAt ℝ (line q z) s := by
  cases q
  · exact analyticAt_const.prod analyticAt_id
  · exact analyticAt_id.prod analyticAt_const

theorem along (q : Bool) {z : Params} {f : Params → ℂ}
    (hf : AnalyticAt ℝ f z) : DifferentiableAt ℝ (f ∘ line q z) (axis q z) := by
  have h : AnalyticAt ℝ f (line q z (axis q z)) := by rwa [origin]
  exact (h.comp (line_analytic _ _ _)).differentiableAt

theorem analytic_part (q : Bool) {f : Params → ℂ} (hf : AnalyticOnNhd ℝ f (rectangle I J)) :
    AnalyticOnNhd ℝ (part q f) (rectangle I J) := by
  intro z hz
  cases q
  · exact (JetPartial.analytic f z (hf z hz)).2
  · exact (JetPartial.analytic f z (hf z hz)).1

def diff (q : Bool) (a : G.A) : G.A :=
  G.of _ (analytic_part q (G.rep a).choose_spec.choose)

theorem diff_of (q : Bool) (f : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J)) :
    G.diff q (G.of f hf) = G.of _ (analytic_part q hf) := by
  unfold diff
  apply G.same_of.mpr
  have he := G.same_of.mp (G.rep (G.of f hf)).choose_spec.choose_spec
  intro z hz
  have hh : ((G.rep (G.of f hf)).choose ∘ line q z) =ᶠ[𝓝 (axis q z)] f ∘ line q z := by
    have hn : line q z (axis q z) ∈ rectangle I J := by rwa [origin]
    filter_upwards [(line_analytic q z _).continuousAt.preimage_mem_nhds
      ((open_rect I J).mem_nhds hn)] with s hs
    exact he hs
  exact hh.deriv_eq

theorem diff_add (q : Bool) (a b : G.A) :
    G.diff q (a+b) = G.diff q a + G.diff q b := by
  obtain ⟨f,hf,rfl⟩ := G.rep a
  obtain ⟨g,hg,rfl⟩ := G.rep b
  have hp : AnalyticOnNhd ℝ (f+g) (rectangle I J) := fun z hz => (hf z hz).add (hg z hz)
  change G.diff q (G.of (f+g) hp) = _
  rw [diff_of,diff_of,diff_of]
  apply (G.same_of (g := part q f + part q g)
    (hg := fun z hz => (analytic_part q hf z hz).add (analytic_part q hg z hz))).mpr
  intro z hz
  exact deriv_add (along q (hf z hz)) (along q (hg z hz))

theorem diff_mul (q : Bool) (a b : G.A) :
    G.diff q (a*b) = a * G.diff q b + b * G.diff q a := by
  obtain ⟨f,hf,rfl⟩ := G.rep a
  obtain ⟨g,hg,rfl⟩ := G.rep b
  have hp : AnalyticOnNhd ℝ (f*g) (rectangle I J) := fun z hz => (hf z hz).mul (hg z hz)
  change G.diff q (G.of (f*g) hp) = _
  rw [diff_of,diff_of,diff_of]
  apply (G.same_of (g := f*part q g + g*part q f)
    (hg := fun z hz => ((hf z hz).mul (analytic_part q hg z hz)).add
      ((hg z hz).mul (analytic_part q hf z hz)))).mpr
  intro z hz
  have hh := deriv_mul (along q (hf z hz)) (along q (hg z hz))
  change deriv ((f ∘ line q z) * (g ∘ line q z)) (axis q z) =
    f z * part q g z + g z * part q f z
  rw [hh]
  unfold part
  simp only [Function.comp_apply,origin]
  ring

def derivA (q : Bool) : Derivation ℤ G.A G.A where
  toLinearMap := AddMonoidHom.toIntLinearMap
    { toFun := G.diff q
      map_zero' := by
        have h := G.diff_add q 0 0
        simpa using h.symm
      map_add' := G.diff_add q }
  map_one_eq_zero' := by
    have h := G.diff_mul q 1 1
    simpa using h.symm
  leibniz' := G.diff_mul q

def D (q : Bool) := (DiffField.fraction_derivation (K := G.F) (G.derivA q)).choose

theorem D_coeff (q : Bool) (f : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J)) :
    G.D q (G.coeff f hf) = G.coeff _ (analytic_part q hf) := by
  have h := (DiffField.fraction_derivation (K := G.F) (G.derivA q)).choose_spec (G.of f hf)
  change G.D q (G.coeff f hf) = G.inc (G.diff q (G.of f hf)) at h
  rw [h,diff_of]
  rfl

end Generic

end Billiards.Jet
