-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetRealPartial

abbrev Pt := ℝ × ℝ
def dx (f : Pt → ℂ) (z : Pt) := deriv (fun a : ℝ => f (a,z.2)) z.1
def dy (f : Pt → ℂ) (z : Pt) := deriv (fun b : ℝ => f (z.1,b)) z.2

private theorem dx_iterate (n : ℕ) (g : Pt → ℂ) (z : Pt) :
    (dx^[n] g) z = iteratedDeriv n (fun a => g (a,z.2)) z.1 := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    change deriv (fun a : ℝ => (dx^[n] g) (a,z.2)) z.1 = _
    simp only [ih]

private theorem dy_iterate (n : ℕ) (g : Pt → ℂ) (z : Pt) :
    (dy^[n] g) z = iteratedDeriv n (fun b => g (z.1,b)) z.2 := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    change deriv (fun b : ℝ => (dy^[n] g) (z.1,b)) z.2 = _
    simp only [ih]

private theorem deriv_ofReal_aux (u : ℝ → ℝ) (x : ℝ) :
    deriv (fun t => (u t : ℂ)) x = Complex.ofReal (deriv u x) := by
  by_cases hu : DifferentiableAt ℝ u x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hu.hasDerivAt).deriv
  · have hn : ¬ DifferentiableAt ℝ (fun t => (u t : ℂ)) x := by
      intro hd
      apply hu
      have hc := Complex.reCLM.differentiableAt.comp x hd
      exact hc
    rw [deriv_zero_of_not_differentiableAt hn,
      deriv_zero_of_not_differentiableAt hu, Complex.ofReal_zero]

private theorem iteratedDeriv_ofReal_aux (n : ℕ) (u : ℝ → ℝ) :
    iteratedDeriv n (fun t => (u t : ℂ)) =
      fun x => Complex.ofReal (iteratedDeriv n u x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext x
    simp only [iteratedDeriv_succ, ih]
    exact deriv_ofReal_aux (iteratedDeriv n u) x

theorem lifted (f : Pt → ℝ) (z : Pt) (h : AnalyticAt ℝ f z) (i j : ℕ) :
    (dx^[i] (dy^[j] (fun p => (f p : ℂ)))) z =
    Complex.ofReal (iteratedDeriv i (fun a => iteratedDeriv j (fun b => f (a,b)) z.2) z.1) := by
  simp only [dx_iterate, dy_iterate, iteratedDeriv_ofReal_aux]

end Billiards.JetRealPartial
