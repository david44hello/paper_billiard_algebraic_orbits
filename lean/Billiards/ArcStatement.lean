-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Defs
@[expose] public section

noncomputable section
namespace Billiards.Phase
open Set

theorem period_pos : 0 < period := by unfold period; positivity

namespace Curve
variable (g : Curve)

def u := deriv g.x
def v := deriv g.y
def proj (s t : ℝ) := -((g.x t-g.x s)*g.u s + (g.y t-g.y s)*g.v s)
def first (s t : ℝ) := g.proj s t / g.d s t
def mixed (s t : ℝ) := -(g.u s*g.u t+g.v s*g.v t) / g.d s t -
  g.proj s t * g.proj t s / g.d s t ^ 3

theorem dx (s : ℝ) : HasDerivAt g.x (g.u s) s := (g.xa s).differentiableAt.hasDerivAt
theorem dy (s : ℝ) : HasDerivAt g.y (g.v s) s := (g.ya s).differentiableAt.hasDerivAt
theorem xc : Continuous g.x := continuous_iff_continuousAt.mpr fun s => (g.xa s).continuousAt
theorem yc : Continuous g.y := continuous_iff_continuousAt.mpr fun s => (g.ya s).continuousAt

theorem periodic_derivative {f w : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (w t) t) (hp : Function.Periodic f period) :
    Function.Periodic w period := by
  intro t
  have h := (hd (t+period)).comp t ((hasDerivAt_id' t).add_const period)
  rw [show (f ∘ fun z => z+period) = f from funext hp, mul_one] at h
  exact h.unique (hd t)

theorem up : Function.Periodic g.u period := periodic_derivative g.dx g.xp
theorem vp : Function.Periodic g.v period := periodic_derivative g.dy g.yp


theorem dsq (s t : ℝ) : g.d s t ^ 2 = g.q s t :=
  Real.sq_sqrt (by unfold q; positivity)

theorem dflip (s t : ℝ) : g.d s t = g.d t s := by
  unfold d q
  congr 1
  ring

theorem mixed_flip (s t : ℝ) : g.mixed s t = g.mixed t s := by
  unfold mixed
  rw [g.dflip s t]
  ring


end Curve
end Billiards.Phase

namespace Billiards.Arc
open Set Phase

/-- Congruence of lifted labels, in turns of the curve's parameter. -/
def Same (x y : ℝ) := ∃ n : ℤ, y = x + n • period

theorem same_refl (x : ℝ) : Same x x := ⟨0, by simp⟩
theorem same_symm {x y : ℝ} : Same x y → Same y x := by
  rintro ⟨n,rfl⟩
  exact ⟨-n,by simp⟩

theorem same_trans {x y z : ℝ} : Same x y → Same y z → Same x z := by
  rintro ⟨n,rfl⟩ ⟨m,rfl⟩
  exact ⟨n+m, by rw [add_smul,add_assoc]⟩

theorem periodic_eq {α : Type*} {f : ℝ → α} {x y : ℝ} (hf : Function.Periodic f period)
    (h : Same x y) : f y = f x := by
  obtain ⟨n,rfl⟩ := h
  exact hf.zsmul n x

theorem same_point (g : Curve) {x y : ℝ} (h : Same x y) : point g y = point g x :=
  Prod.ext (periodic_eq g.xp h) (periodic_eq g.yp h)

theorem apart_ne {g : Curve} {I J : Set ℝ} {p q : ℝ → ℝ} (h : Apart g I J p q)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) : ¬ Same (p x) (q y) :=
  fun hs => h x hx y hy (same_point g hs).symm

end Billiards.Arc
