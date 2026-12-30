-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetDerivation
public import Billiards.JetRealPartial
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Filter Set Topology Chords JetRealPartial
namespace Generic
variable {I J : ParamInterval} (G : Generic I J)

def Good (x : G.F) : Prop :=
  ∃ (f : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J)), G.coeff f hf = x

theorem good_D {x : G.F} (q : Bool) (hx : G.Good x) : G.Good (G.D q x) := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨_,_,(G.D_coeff q f hf).symm⟩

theorem comm {x : G.F} (hx : G.Good x) :
    G.D false (G.D true x) = G.D true (G.D false x) := by
  obtain ⟨f,hf,rfl⟩ := hx
  rw [D_coeff,D_coeff,D_coeff,D_coeff]
  exact G.same_coeff.mpr fun z hz => (JetPartial.commute _ _ (hf z hz)).symm

def iter (q : Bool) (n : ℕ) (x : G.F) := (G.D q : G.F → G.F)^[n] x

theorem iter_succ (q : Bool) (n : ℕ) (x : G.F) :
    G.iter q (n+1) x = G.D q (G.iter q n x) := Function.iterate_succ_apply' _ _ _

theorem iter_good (q : Bool) (n : ℕ) {x : G.F} (hx : G.Good x) :
    G.Good (G.iter q n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [G.iter_succ]; exact G.good_D q ih

theorem iter_comm (n : ℕ) {x : G.F} (hx : G.Good x) :
    G.D false (G.iter true n x) = G.iter true n (G.D false x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [G.iter_succ,G.comm (G.iter_good true n hx),ih,G.iter_succ]

theorem commute_iter (n m : ℕ) {x : G.F} (hx : G.Good x) :
    G.iter false m (G.iter true n x) = G.iter true n (G.iter false m x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [G.iter_succ,ih,G.iter_comm n (G.iter_good false m hx),G.iter_succ false]

theorem iter_an (q : Bool) (n : ℕ) (f : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J)) :
    AnalyticOnNhd ℝ ((part q)^[n] f) (rectangle I J) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact analytic_part q ih

theorem iter_coeff (q : Bool) (n : ℕ) (f : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J)) :
    G.iter q n (G.coeff f hf) = G.coeff _ (iter_an q n f hf) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [G.iter_succ,ih,D_coeff]
    exact G.same_coeff.mpr (by rw [Function.iterate_succ_apply']; exact Set.eqOn_refl _ _)

theorem mixed (f : Params → ℝ) (hf : AnalyticOnNhd ℝ f (rectangle I J)) (n m : ℕ) :
    ∃ h : AnalyticOnNhd ℝ (fun z => (mixedAB f n m z : ℂ)) (rectangle I J),
      G.iter false m (G.iter true n (G.coeff (fun z => (f z : ℂ))
        (fun z hz => (Complex.ofRealCLM.analyticAt _).comp (f := f) (hf z hz)))) =
      G.coeff _ h := by
  let u (z : Params) : ℂ := f z
  have hu : AnalyticOnNhd ℝ u (rectangle I J) :=
    fun z hz => (Complex.ofRealCLM.analyticAt _).comp (f := f) (hf z hz)
  have he : EqOn ((part true)^[n] ((part false)^[m] u))
      (fun z => (mixedAB f n m z : ℂ)) (rectangle I J) :=
    fun z hz => JetRealPartial.lifted f z (hf z hz) n m
  have ha := iter_an true n _ (iter_an false m _ hu)
  have hv : AnalyticOnNhd ℝ (fun z => (mixedAB f n m z : ℂ)) (rectangle I J) := by
    intro z hz
    refine (ha z hz).congr ?_
    filter_upwards [(open_rect I J).mem_nhds hz] with t ht
    exact he ht
  refine ⟨hv,?_⟩
  rw [G.commute_iter n m (show G.Good (G.coeff u hu) from ⟨u,hu,rfl⟩),iter_coeff,iter_coeff]
  exact G.same_coeff.mpr he

end Generic

end Billiards.Jet
