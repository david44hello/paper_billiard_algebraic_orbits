-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Defs
public import Billiards.DiffField
public import Billiards.FractionShift
@[expose] public section

/-! Periodic real analytic phase functions with complex values. -/
noncomputable section

namespace Billiards.Phase
open Filter Set
open scoped Topology


def functions : Subring (ℝ → ℂ) where
  carrier := {f | AnalyticOnNhd ℝ f univ ∧ Function.Periodic f period}
  zero_mem' := ⟨fun _ _ => analyticAt_const, fun _ => rfl⟩
  one_mem' := ⟨fun _ _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, pf⟩ ⟨hg, pg⟩
    exact ⟨fun x hx => (hf x hx).add (hg x hx), pf.add pg⟩
  mul_mem' := by
    rintro f g ⟨hf, pf⟩ ⟨hg, pg⟩
    exact ⟨fun x hx => (hf x hx).mul (hg x hx), pf.mul pg⟩
  neg_mem' := by
    rintro f ⟨hf,pf⟩
    exact ⟨fun x hx => (hf x hx).neg, fun x => congrArg Neg.neg (pf x)⟩

abbrev A := ↥functions

theorem analytic (f : A) (x : ℝ) : AnalyticAt ℝ f.val x :=
  f.property.1 x (mem_univ x)

theorem periodic (f : A) : Function.Periodic f.val period := f.property.2

/-- A germ on any real arc determines the analytic function. -/
theorem identity {f g : A} {x : ℝ} (h : f.val =ᶠ[𝓝 x] g.val) : f = g :=
  Subtype.ext (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ) f.property.1 g.property.1 h)

instance analyticDomain : IsDomain A := by
  let _ : NoZeroDivisors A := ⟨by
    intro f g h
    by_cases hf : f = 0
    · exact Or.inl hf
    right
    have hn : ∃ x, f.val x ≠ 0 := by
      by_contra! h0
      exact hf (Subtype.ext (funext h0))
    obtain ⟨x,hx⟩ := hn
    apply identity (x := x)
    filter_upwards [(analytic f x).continuousAt.eventually_ne hx] with y hy
    have hprod : f.val y * g.val y = 0 := congrArg (fun a : A => a.val y) h
    exact (mul_eq_zero.mp hprod).resolve_left hy⟩
  exact NoZeroDivisors.to_isDomain _

/-- A common fraction field for periodic meromorphic data of the phase circle. -/
abbrev F := FractionRing A

abbrev inc : A →+* F := algebraMap A F

theorem inc_injective : Function.Injective inc := IsFractionRing.injective A F

def const (z : ℂ) : A := ⟨fun _ => z, fun _ _ => analyticAt_const, fun _ => rfl⟩

def shift (t : ℝ) (f : A) : A :=
  ⟨fun x => f.val (x + t), fun x _ =>
    AnalyticAt.comp (f := fun y : ℝ => y+t) (analytic f (x+t))
      (analyticAt_id.add analyticAt_const),
   fun x => by dsimp only; rw [add_right_comm, periodic f (x+t)]⟩


theorem deriv_shift (f : A) (t x : ℝ) :
    deriv (shift t f).val x = deriv f.val (x+t) := by
  have hd := (analytic f (x+t)).differentiableAt.hasDerivAt
  change deriv (f.val ∘ fun y => y + t) x = _
  simpa using (hd.scomp x ((hasDerivAt_id' x).add_const t)).deriv

def diff (f : A) : A :=
  ⟨deriv f.val, fun x _ => (analytic f x).deriv,
   fun x => by
     have h : (shift period f).val = f.val := funext (periodic f)
     exact (deriv_shift f period x).symm.trans (congrArg (fun g => deriv g x) h)⟩

def diffAdd : A →+ A where
  toFun := diff
  map_zero' := by
    apply Subtype.ext
    funext x
    exact deriv_const x (0 : ℂ)
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact deriv_add (analytic f x).differentiableAt (analytic g x).differentiableAt

def derivative : Derivation ℤ A A where
  toLinearMap := diffAdd.toIntLinearMap
  map_one_eq_zero' := by
    apply Subtype.ext
    funext x
    exact deriv_const x (1 : ℂ)
  leibniz' f g := by
    apply Subtype.ext
    funext x
    change deriv (f.val * g.val) x = f.val x * deriv g.val x + g.val x * deriv f.val x
    rw [deriv_mul (analytic f x).differentiableAt (analytic g x).differentiableAt]
    ring

abbrev Operator (K : Type*) [Field K] := Derivation ℤ K K

def D : Operator F :=
  Classical.choose (DiffField.fraction_derivation (K := F) derivative)

theorem D_inc (f : A) : D (inc f) = inc (diff f) :=
  Classical.choose_spec (DiffField.fraction_derivation (K := F) derivative) f


theorem inc_nonzero {f : A} (x : ℝ) (h : f.val x ≠ 0) : inc f ≠ 0 := by
  intro e
  exact h (congrArg (fun a : A => a.val x) (inc_injective (e.trans (map_zero inc).symm)))

theorem D_const (z : ℂ) : D (inc (const z)) = 0 := by
  rw [D_inc, ← map_zero inc]
  exact congrArg inc (Subtype.ext (funext fun x => deriv_const x z))


def scalarHom : ℂ →+* F :=
  inc.comp
    { toFun := const
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }

def Curve.X (g : Curve) : A :=
  ⟨fun t => (g.x t : ℂ),fun t _ => (Complex.ofRealCLM.analyticAt _).comp (f := g.x) (g.xa t),
   fun t => congrArg Complex.ofReal (g.xp t)⟩
def Curve.Y (g : Curve) : A :=
  ⟨fun t => (g.y t : ℂ),fun t _ => (Complex.ofRealCLM.analyticAt _).comp (f := g.y) (g.ya t),
   fun t => congrArg Complex.ofReal (g.yp t)⟩
end Billiards.Phase

namespace Billiards.Ovals
open Phase
def Z (b : Curve) : A := b.X + Phase.const Complex.I * b.Y

def W (b : Curve) : A := b.X - Phase.const Complex.I * b.Y


/-- The reflected conjugate collar germ. On the unit circle
`1 / conj w = w`, so the restriction of `Q(w) = conj(P(1 / conj w))`
is pointwise conjugation of the analytic label function. -/
def Q (P : A) : A :=
  ⟨fun s => star (P.val s),
    fun s _ => (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
      (f := P.val) (analytic P s),
    fun s => congrArg (fun u : ℂ => star u) (periodic P s)⟩

end Billiards.Ovals
