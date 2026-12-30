-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
@[expose] public section

noncomputable section
namespace Billiards.JetPartial

open Filter Topology

abbrev Pt := ℝ × ℝ
def dx (f : Pt → ℂ) (z : Pt) := deriv (fun a : ℝ => f (a,z.2)) z.1
def dy (f : Pt → ℂ) (z : Pt) := deriv (fun b : ℝ => f (z.1,b)) z.2

private theorem dx_eq (f : Pt → ℂ) (z : Pt)
    (h : DifferentiableAt ℝ f z) :
    dx f z = fderiv ℝ f z (1, 0) := by
  have hc : HasDerivAt (fun _ : ℝ => z.2) 0 z.1 := by
    apply hasDerivAt_const
  have hp : HasDerivAt (fun a : ℝ => (a, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id' z.1).prodMk hc
  exact (h.hasFDerivAt.comp_hasDerivAt z.1 hp).deriv

private theorem dy_eq (f : Pt → ℂ) (z : Pt)
    (h : DifferentiableAt ℝ f z) :
    dy f z = fderiv ℝ f z (0, 1) := by
  have hc : HasDerivAt (fun _ : ℝ => z.1) 0 z.2 := by
    apply hasDerivAt_const
  have hp : HasDerivAt (fun b : ℝ => (z.1, b)) (0, 1) z.2 :=
    hc.prodMk (hasDerivAt_id' z.2)
  exact (h.hasFDerivAt.comp_hasDerivAt z.2 hp).deriv

private theorem dx_eventually (f : Pt → ℂ) (z : Pt)
    (h : AnalyticAt ℝ f z) :
    dx f =ᶠ[𝓝 z] (fun p => fderiv ℝ f p (1, 0)) := by
  filter_upwards [h.eventually_analyticAt] with p hp
  exact dx_eq f p hp.differentiableAt

private theorem dy_eventually (f : Pt → ℂ) (z : Pt)
    (h : AnalyticAt ℝ f z) :
    dy f =ᶠ[𝓝 z] (fun p => fderiv ℝ f p (0, 1)) := by
  filter_upwards [h.eventually_analyticAt] with p hp
  exact dy_eq f p hp.differentiableAt

private theorem analytic_direction (f : Pt → ℂ) (z v : Pt)
    (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun p => fderiv ℝ f p v) z := by
  let L : (Pt →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
  have ha : AnalyticAt ℝ L (fderiv ℝ f z) := by
    apply ContinuousLinearMap.analyticAt
  exact ha.comp h.fderiv

theorem analytic (f : Pt → ℂ) (z : Pt) (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (dx f) z ∧ AnalyticAt ℝ (dy f) z := by
  constructor
  · apply (analytic_direction f z (1, 0) h).congr
    first
    | exact (dx_eventually f z h).symm
    | exact dx_eventually f z h
  · apply (analytic_direction f z (0, 1) h).congr
    first
    | exact (dy_eventually f z h).symm
    | exact dy_eventually f z h

private theorem fderiv_direction (f g : Pt → ℂ) (z v w : Pt)
    (h : AnalyticAt ℝ f z)
    (hg : g =ᶠ[𝓝 z] (fun p => fderiv ℝ f p v)) :
    fderiv ℝ g z w = fderiv ℝ (fderiv ℝ f) z w v := by
  have hc : HasFDerivAt (fun _ : Pt => v) (0 : Pt →L[ℝ] Pt) z := by
    apply hasFDerivAt_const
  have hd := h.fderiv.differentiableAt.hasFDerivAt.clm_apply hc
  have heq : fderiv ℝ g z = fderiv ℝ (fun p => fderiv ℝ f p v) z := by
    apply hg.fderiv_eq
  rw [heq, hd.fderiv]
  simp

theorem commute (f : Pt → ℂ) (z : Pt) (h : AnalyticAt ℝ f z) :
    dx (dy f) z = dy (dx f) z := by
  obtain ⟨hx, hy⟩ := analytic f z h
  have h₂ : ContDiffAt ℝ (minSmoothness ℝ 2) f z := by
    apply h.contDiffAt
  have hsymm : IsSymmSndFDerivAt ℝ f z :=
    h₂.isSymmSndFDerivAt le_rfl
  rw [dx_eq (dy f) z hy.differentiableAt,
      dy_eq (dx f) z hx.differentiableAt,
      fderiv_direction f (dy f) z (0, 1) (1, 0) h (dy_eventually f z h),
      fderiv_direction f (dx f) z (1, 0) (0, 1) h (dx_eventually f z h)]
  exact hsymm (1, 0) (0, 1)

end Billiards.JetPartial
