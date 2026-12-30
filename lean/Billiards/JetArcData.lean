-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetLift
public import Billiards.JetLocalization
public import Billiards.Periodic
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Phase Filter Set Topology Chords
namespace Generic
variable {I J : ParamInterval}

def leftLabel (A : ArcPair I J) : Label I J true where
  f := A.left.lift
  analytic z hz := A.left.analytic z.1 hz.1
  regular z hz := A.left.regular z.1 hz.1

def rightLabel (A : ArcPair I J) : Label I J false where
  f := A.right.lift
  analytic z hz := A.right.analytic z.2 hz.2
  regular z hz := A.right.regular z.2 hz.2

variable (G : Generic I J) (A : ArcPair I J)

theorem full_chain {q : Bool} (p : Label I J q) (x : Phase.F) :
    G.D q (G.pull p x) = G.speed p * G.pull p (Phase.D x) :=
  JetLocalization.chain (A := Phase.A) Phase.D (G.D q) _ _ (G.pull_chain p) x

theorem other_axis {q : Bool} (p : Label I J q) (x : Phase.A) :
    G.D (!q) (G.pull p (Phase.inc x)) = 0 := by
  rw [pull_inc]
  have hf : AnalyticOnNhd ℝ (x.val ∘ p.arg) (rectangle I J) :=
    fun z hz => (Phase.analytic x _).comp (f := p.arg) (p.an z hz)
  change G.D (!q) (G.coeff _ hf) = _
  rw [G.D_coeff]
  refine ((G.same_coeff (g := fun _ => (0:ℂ)) (hg := fun _ _ => analyticAt_const)).mpr ?_).trans (map_zero G.inc)
  intro z hz
  have he : (x.val ∘ p.arg) ∘ line (!q) z = fun _ => x.val (p.arg z) := by
    ext1 s
    simp only [Function.comp_apply,Label.arg,ax_const]
  change deriv ((x.val ∘ p.arg) ∘ line (!q) z) (axis (!q) z) = (0 : ℂ)
  rw [he,deriv_const]

def len := G.coeff (fun z => (A.D z : ℂ))
  (fun z hz => (Complex.ofRealCLM.analyticAt _).comp (f := A.D) (A.analytic_D z hz))

theorem len_ne : G.len A ≠ 0 := by
  intro h
  have he : G.len A = G.coeff (fun _ => 0) (fun _ _ => analyticAt_const) :=
    h.trans (map_zero G.inc).symm
  obtain ⟨z,hz⟩ := box_nonempty I J
  unfold len at he
  exact Complex.ofReal_ne_zero.mpr (A.D_pos hz).ne' (G.same_coeff.mp he hz)

theorem squared_length :
    G.len A ^ 2 =
      (G.pull (rightLabel A) (Phase.inc (Ovals.Z A.curve)) -
        G.pull (leftLabel A) (Phase.inc (Ovals.Z A.curve))) *
      (G.pull (rightLabel A) (Phase.inc (Ovals.W A.curve)) -
        G.pull (leftLabel A) (Phase.inc (Ovals.W A.curve))) := by
  simp only [pull_inc,len,coeff,← map_sub,← map_mul,← map_pow]
  apply congrArg G.inc
  apply Subtype.ext
  change (↑(fun z => (A.D z : ℂ) ^ 2) : G.Ambient) =
    ↑(fun z => ((Ovals.Z A.curve).val ((rightLabel A).arg z) -
      (Ovals.Z A.curve).val ((leftLabel A).arg z)) *
      ((Ovals.W A.curve).val ((rightLabel A).arg z) -
      (Ovals.W A.curve).val ((leftLabel A).arg z)))
  apply Germ.coe_eq.mpr
  filter_upwards [G.in_rect] with z hz
  let b := A.curve
  have hZ (t) : (Ovals.Z b).val t = (b.x t : ℂ) + Complex.I * (b.y t : ℂ) := by
    rfl
  have hW (t) : (Ovals.W b).val t = (b.x t : ℂ) - Complex.I * (b.y t : ℂ) := by
    rfl
  have hd : A.D z ^ 2 = A.squared z := by
    rw [A.D_eq_sqrt]
    exact Real.sq_sqrt (by unfold ArcPair.squared; positivity)
  rw [← Complex.ofReal_pow,hd,hZ,hZ,hW,hW]
  unfold ArcPair.squared
  simp only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_sub]
  let s := (leftLabel A).arg z
  let t := (rightLabel A).arg z
  change ((b.x s : ℂ) - b.x t)^2 + ((b.y s : ℂ) - b.y t)^2 = _
  linear_combination ((b.y t : ℂ)-b.y s)^2 * Complex.I_sq

end Generic

end Billiards.Jet
