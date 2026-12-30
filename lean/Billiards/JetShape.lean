-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.MotionSurj
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Phase Motion
variable (g : Curve)

theorem independent_xy (a b c : ℝ)
    (h : ∀ t, g.x t * a + g.y t * b + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hn : (small 0).Nonempty := ⟨0, by constructor <;> linarith [period_pos]⟩
  exact coord_indep g isOpen_Ioo hn (subset_refl (small 0)) a b c (fun t _ => h t)

theorem complex_xy (a b c : ℂ)
    (h : ∀ t, (g.x t : ℂ) * a + (g.y t : ℂ) * b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨ha,hb,hc⟩ := independent_xy g a.re b.re c.re (fun t => by
    simpa using congrArg Complex.re (h t))
  obtain ⟨ha',hb',hc'⟩ := independent_xy g a.im b.im c.im (fun t => by
    simpa using congrArg Complex.im (h t))
  exact ⟨Complex.ext ha ha',Complex.ext hb hb',Complex.ext hc hc'⟩

theorem quadratic_circle (a b c : ℂ)
    (h : ∀ t, (g.x t : ℂ)^2 + (g.y t : ℂ)^2 +
      (g.x t : ℂ) * a + (g.y t : ℂ) * b + c = 0) :
    OnCircle g := by
  refine ⟨-a.re/2,-b.re/2,(a.re^2+b.re^2)/4-c.re,?_⟩
  intro t
  have hr := congrArg Complex.re (h t)
  simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.zero_re] at hr
  linear_combination hr

theorem fractional_circle (a b c d : ℂ) (hn : c ≠ 0 ∨ d ≠ 0)
    (h : ∀ t, ((g.x t:ℂ) - Complex.I*g.y t) *
      (c*((g.x t:ℂ) + Complex.I*g.y t) + d) =
      a*((g.x t:ℂ) + Complex.I*g.y t) + b) :
    OnCircle g := by
  have he (t) : c*((g.x t:ℂ)^2+(g.y t:ℂ)^2) +
      (g.x t:ℂ)*(d-a) + (g.y t:ℂ)*(-Complex.I*(d+a)) + (-b) = 0 := by
    linear_combination h t + c*(g.y t:ℂ)^2 * Complex.I_sq
  by_cases hz : c = 0
  · have ha := complex_xy g (d-a) (-Complex.I*(d+a)) (-b) (by simpa [hz] using he)
    have h1 := sub_eq_zero.mp ha.1
    have h2 := (mul_eq_zero.mp ha.2.1).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    exfalso
    apply hn.resolve_left (not_not.mpr hz)
    linear_combination (h2 + ha.1) / 2
  apply quadratic_circle g ((d-a)/c) ((-Complex.I*(d+a))/c) ((-b)/c)
  intro t
  field_simp
  linear_combination he t

end Billiards.Jet
