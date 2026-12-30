-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

/-! A counterclockwise regular real analytic parametrization of a closed
strictly convex oval. The strict supporting tangent inequality is stated
for one turn. The period is a normalization of the lift. -/
noncomputable section
namespace Billiards.Phase
open Set

def period : ℝ := 2 * Real.pi

structure Curve where
  x : ℝ → ℝ
  y : ℝ → ℝ
  xa : ∀ t, AnalyticAt ℝ x t
  ya : ∀ t, AnalyticAt ℝ y t
  xp : Function.Periodic x period
  yp : Function.Periodic y period
  regular : ∀ t, deriv x t ^ 2 + deriv y t ^ 2 ≠ 0
  support : ∀ a b, a < b → b < a + period →
    0 < deriv x a * (y b-y a) - deriv y a * (x b-x a)

namespace Curve
variable (g : Curve)

def q (s t : ℝ) := (g.x t - g.x s)^2 + (g.y t - g.y s)^2
def d (s t : ℝ) := Real.sqrt (g.q s t)

end Curve
end Billiards.Phase
end

/-! The signed mixed distance derivative on two arcs. The lifts may
be increasing or decreasing, independently at each end. -/
noncomputable section
namespace Billiards.Arc
open Set Phase

def Regular (I : Set ℝ) (p : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℝ p I ∧ ∀ x ∈ I, deriv p x ≠ 0

def Apart (g : Curve) (I J : Set ℝ) (p q : ℝ → ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ J, (g.x (p a),g.y (p a)) ≠ (g.x (q b),g.y (q b))

/-- Euclidean distance differentiated once in each supplied label.
The theorem uses this signed derivative only at distinct endpoints. -/
def density (g : Curve) (p q : ℝ → ℝ) (a b : ℝ) :=
  deriv (fun t => deriv (fun s => g.d (p s) (q t)) a) b

def point (g : Curve) (t : ℝ) := (g.x t, g.y t)

/-- A real orthogonal matrix and a translation, allowing either orientation. -/
def Isometry (M : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ a b c d p q : ℝ, a^2+c^2=1 ∧ b^2+d^2=1 ∧ a*b+c*d=0 ∧
    ∀ x y, M (x,y) = (a*x+b*y+p, c*x+d*y+q)

def Matches (g h : Curve) (I J : Set ℝ) (p q r s : ℝ → ℝ) : Prop :=
  ∃ M, Isometry M ∧ (∀ x ∈ I, M (point g (p x)) = point h (r x)) ∧
    (∀ y ∈ J, M (point g (q y)) = point h (s y)) ∧
    M '' Set.range (point g) = Set.range (point h)

end Billiards.Arc
end
