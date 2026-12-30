-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetArcData
public import Billiards.JetDConstants
public import Billiards.JetMixed
public import Billiards.JetMirror
public import Billiards.JetPair
public import Billiards.JetRationalField
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Chords
namespace Generic
variable {I J : ParamInterval} (G : Generic I J) (A : ArcPair I J)

instance char_zero : CharZero G.F :=
  charZero_of_injective_ringHom G.constant.injective

theorem pure (a : Phase.A) (n : ℕ) :
    G.D false (G.iter true n (G.pull (leftLabel A) (Phase.inc a))) = 0 := by
  have hg : G.Good (G.pull (leftLabel A) (Phase.inc a)) := by
    rw [pull_inc]
    obtain ⟨f,hf,he⟩ := G.rep (G.pullA (leftLabel A) a)
    exact ⟨f,hf,congrArg G.inc he⟩
  have he : G.D false (G.pull (leftLabel A) (Phase.inc a)) = 0 := G.other_axis (leftLabel A) a
  rw [G.iter_comm _ hg,he]
  exact Function.iterate_fixed (map_zero (G.D true)) _

theorem moving (a : Phase.A) (h : Phase.D (Phase.inc a) ≠ 0) :
    G.D true (G.pull (leftLabel A) (Phase.inc a)) ≠ 0 := by
  rw [G.full_chain]
  exact mul_ne_zero (G.speed_ne _) (fun he => h ((G.pull _).injective (he.trans (map_zero _).symm)))

def length : Length G.F where
  D := G.D true
  Δ := G.D false
  x := G.pull (rightLabel A) (Phase.inc (Ovals.Z A.curve))
  z := G.pull (rightLabel A) (Phase.inc (Ovals.W A.curve))
  a := G.pull (leftLabel A) (Phase.inc (Ovals.Z A.curve))
  b := G.pull (leftLabel A) (Phase.inc (Ovals.W A.curve))
  l := G.len A
  hn := G.len_ne A
  distance := by rw [← sq]; exact G.squared_length A
  fixedX := G.other_axis (rightLabel A) _
  fixedZ := G.other_axis (rightLabel A) _
  da := G.moving A _ (coord_derivs _).1
  db := G.moving A _ (coord_derivs _).2
  pureA := G.pure A _
  pureB := G.pure A _

theorem grid_at (k : Grid 5 22) :
    ∃ h : AnalyticOnNhd ℝ (fun z => A.ab 5 22 z k) (rectangle I J),
      (G.length A).grid k = G.coeff _ h :=
  G.mixed A.D A.analytic_D (k.1.val+1) (k.2.val+1)

local instance : Algebra ℂ Phase.F := Phase.scalarHom.toAlgebra

/-- The point of each isotropic fiber different from the marked point
gives the hypothesis of the algebraic comparison. -/
theorem unique (hg : ¬IsCircle A.curve)
    {K : Type} [Field K] [CharZero K] (j : G.F →+* K) :
    (G.length A).Unique j := by
  have : CharZero Phase.F := charZero_of_injective_ringHom Phase.scalarHom.injective
  let e := G.pull (leftLabel A)
  let q := G.pull (rightLabel A)
  obtain ⟨hz,hx⟩ := independent_fibers A.curve hg
  obtain ⟨N,iN,u,v,w,hv,hw,hvx,hvz,hwx,hwz⟩ := two_points (j.comp e) hz hx
  let r := u.comp j
  have hchar : CharZero N := charZero_of_injective_ringHom u.injective
  letI : Algebra ℂ N := (r.comp G.constant).toAlgebra
  have hcomp (t : ℂ) : r (e (algebraMap ℂ Phase.F t)) = algebraMap ℂ N t :=
    congrArg r (G.pull_const (leftLabel A) t)
  let V : Phase.F →ₐ[ℂ] N := {toRingHom := v, commutes' := fun t => (hv t).trans (hcomp t)}
  let W : Phase.F →ₐ[ℂ] N := {toRingHom := w, commutes' := fun t => (hw t).trans (hcomp t)}
  let H : Fiber ℂ Phase.F N :=
    ⟨Phase.inc (Ovals.Z A.curve),Phase.inc (Ovals.W A.curve),
      r (G.length A).a,r (G.length A).b,V,W,hvx,hvz,hwx,hwz,Phase.D,
      (coord_derivs _).1,Phase.D_const,constants_field⟩
  apply (G.length A).lift_down j u
  exact (G.length A).unique_fiber r H q (G.speed (rightLabel A)) (G.speed_ne _)
    (G.full_chain (rightLabel A)) (fun t => congrArg r (G.pull_const (rightLabel A) t))
    rfl rfl rfl rfl

end Generic

end Billiards.Jet
