-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetAmalgam
public import Billiards.JetLinearChoice
public import Billiards.FieldDescent
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

variable {C M K : Type} [Field C] [Field M] [Field K] [Algebra C M] [CharZero M]

theorem other_point (e : M →+* K) {x z : M}
    (hn : z ∉ IntermediateField.adjoin C ({x} : Set M)) :
    ∃ (N : Type) (_ : Field N) (h : K →+* N) (v : M →+* N),
      (∀ t : C, v (algebraMap C M t) = h (e (algebraMap C M t))) ∧
      v x = h (e x) ∧ v z ≠ h (e z) := by
  obtain ⟨L,inst,f,g,hh,hx,hz⟩ := JetLinearChoice.select_pair x z hn (by
    intro B y he
    obtain ⟨p,hp⟩ := FieldDescent.descend y he
    exact hp ▸ (show algebraMap B M p ∈ B from p.property))
  obtain ⟨N,iN,h,j,hj⟩ := JetAmalgam.join e f
  refine ⟨N,iN,h,j.comp g,?_,?_,?_⟩
  · intro t
    rw [RingHom.comp_apply,hj,hh]
  · rw [RingHom.comp_apply,hj,hx]
  · rw [RingHom.comp_apply,hj]
    exact fun he => hz (j.injective he).symm

/-- Enlarge the given target just once to contain both conjugate
choices, preserving its original elements and the common constants. -/
theorem two_points (e : M →+* K) {x z : M}
    (hz : z ∉ IntermediateField.adjoin C ({x} : Set M))
    (hx : x ∉ IntermediateField.adjoin C ({z} : Set M)) :
    ∃ (N : Type) (_ : Field N) (h : K →+* N) (v w : M →+* N),
      (∀ t : C, v (algebraMap C M t) = h (e (algebraMap C M t))) ∧
      (∀ t : C, w (algebraMap C M t) = h (e (algebraMap C M t))) ∧
      v x = h (e x) ∧ v z ≠ h (e z) ∧ w x ≠ h (e x) ∧ w z = h (e z) := by
  obtain ⟨L,iL,f,v,hv,hvx,hvz⟩ := other_point e hz
  obtain ⟨N,iN,g,w,hw,hwz,hwx⟩ := other_point (f.comp e) hx
  refine ⟨N,iN,g.comp f,g.comp v,w,?_,hw,?_,?_,hwx,hwz⟩
  · exact fun t => congrArg g (hv t)
  · exact congrArg g hvx
  · exact fun he => hvz (g.injective he)

end Billiards.Jet
