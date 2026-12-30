-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Chords
public import Billiards.JetUltra
public import Billiards.JetTwoTargets
public import Billiards.JetPartial
public import Billiards.JetBadPoint
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Filter Set Topology Chords JetPartial

/-- A point of the rectangle that avoids the zero set of every
nonzero analytic function. Used also for arbitrary competing jets. -/
structure Generic (I J : ParamInterval) where
  U : Ultrafilter Params
  dense : ∀ V : Set Params, IsOpen V → V ⊆ rectangle I J →
    rectangle I J ⊆ closure V → ∀ᶠ x in U.toFilter, x ∈ V

namespace Generic
variable {I J : ParamInterval} (G : Generic I J)

abbrev Ambient := Germ G.U.toFilter ℂ
instance domain : IsDomain G.Ambient := JetUltra.domain G.U

def value := (Germ.coeRingHom G.U.toFilter : (Params → ℂ) →+* G.Ambient)

theorem open_rect (I J : ParamInterval) : IsOpen (rectangle I J) := I.isOpen.prod J.isOpen

theorem in_rect : ∀ᶠ z in G.U.toFilter, z ∈ rectangle I J :=
  G.dense _ (open_rect I J) (subset_refl _) subset_closure

theorem same {f g : Params → ℂ} (hf : AnalyticOnNhd ℝ f (rectangle I J))
    (hg : AnalyticOnNhd ℝ g (rectangle I J)) :
    G.value f = G.value g ↔ EqOn f g (rectangle I J) :=
  Germ.coe_eq.trans (JetTwoTargets.detect _ (open_rect I J)
    (I.connected.isPreconnected.prod J.connected.isPreconnected) G.U G.dense f g hf hg)

def ring : Subring G.Ambient where
  carrier := {x | ∃ f : Params → ℂ, AnalyticOnNhd ℝ f (rectangle I J) ∧ G.value f = x}
  zero_mem' := ⟨0,fun _ _ => analyticAt_const,map_zero _⟩
  one_mem' := ⟨1,fun _ _ => analyticAt_const,map_one _⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,fun z hz => (hf z hz).add (hg z hz),map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨-f,fun z hz => (hf z hz).neg,map_neg _ _⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f*g,fun z hz => (hf z hz).mul (hg z hz),map_mul _ _ _⟩

abbrev A := ↥G.ring
abbrev F := FractionRing G.A
abbrev inc : G.A →+* G.F := algebraMap G.A G.F

def of (f : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J)) : G.A :=
  ⟨G.value f, f, hf, rfl⟩

theorem rep (x : G.A) : ∃ (f : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J)),
    G.of f hf = x := by
  obtain ⟨f,hf,he⟩ := x.property
  exact ⟨f,hf,Subtype.ext he⟩

theorem same_of {f g : Params → ℂ} {hf : AnalyticOnNhd ℝ f (rectangle I J)}
    {hg : AnalyticOnNhd ℝ g (rectangle I J)} :
    G.of f hf = G.of g hg ↔ EqOn f g (rectangle I J) :=
  Subtype.ext_iff.trans (G.same hf hg)

def coeff (f : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J)) := G.inc (G.of f hf)

theorem same_coeff {f g : Params → ℂ} {hf : AnalyticOnNhd ℝ f (rectangle I J)}
    {hg : AnalyticOnNhd ℝ g (rectangle I J)} :
    G.coeff f hf = G.coeff g hg ↔ EqOn f g (rectangle I J) :=
  (IsFractionRing.injective G.A G.F).eq_iff.trans G.same_of

def constantA : ℂ →+* G.A where
  toFun c := G.of (fun _ => c) (fun _ _ => analyticAt_const)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def constant : ℂ →+* G.F := G.inc.comp G.constantA

theorem add (f g : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J))
    (hg : AnalyticOnNhd ℝ g (rectangle I J)) :
    G.coeff (f+g) (fun z hz => (hf z hz).add (hg z hz)) = G.coeff f hf + G.coeff g hg :=
  map_add G.inc (G.of f hf) (G.of g hg)

theorem mul (f g : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J))
    (hg : AnalyticOnNhd ℝ g (rectangle I J)) :
    G.coeff (f*g) (fun z hz => (hf z hz).mul (hg z hz)) = G.coeff f hf * G.coeff g hg :=
  map_mul G.inc (G.of f hf) (G.of g hg)

end Generic

end Billiards.Jet
