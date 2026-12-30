-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetMobius
public import Billiards.JetShape
public import Billiards.Periodic
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Phase Ovals
local instance cf : Algebra ℂ Phase.F := scalarHom.toAlgebra

def mirrorA : Phase.A ≃+* Phase.A where
  toFun := Q
  invFun := Q
  left_inv f := Subtype.ext (funext fun t => star_star (f.val t))
  right_inv f := Subtype.ext (funext fun t => star_star (f.val t))
  map_add' f g := Subtype.ext (funext fun t => star_add (f.val t) (g.val t))
  map_mul' f g := Subtype.ext (funext fun t => (star_mul (f.val t) (g.val t)).trans (mul_comm _ _))

def mirror : Phase.F ≃+* Phase.F := (FractionShift.extend_shift (K := Phase.F) mirrorA).choose

theorem reflected (f : Phase.A) : mirror (inc f) = inc (Q f) :=
  (FractionShift.extend_shift (K := Phase.F) mirrorA).choose_spec f

theorem swap_coordinates (b : Curve) :
    mirror (inc (Z b)) = inc (W b) ∧ mirror (inc (W b)) = inc (Z b) := by
  have hX (t : ℝ) : star (b.X.val t) = b.X.val t := by
    apply Complex.ext <;> simp [Curve.X]
  have hY (t : ℝ) : star (b.Y.val t) = b.Y.val t := by
    apply Complex.ext <;> simp [Curve.Y]
  rw [reflected,reflected]
  constructor <;> apply congrArg inc <;> apply Subtype.ext <;> funext t
  · change star (b.X.val t + Complex.I * b.Y.val t) = b.X.val t - Complex.I * b.Y.val t
    rw [star_add,star_mul,hX,hY]
    simp [sub_eq_add_neg,mul_comm]
  · change star (b.X.val t - Complex.I * b.Y.val t) = b.X.val t + Complex.I * b.Y.val t
    rw [star_sub,star_mul,hX,hY]
    simp [mul_comm]

theorem mirrored {x z : Phase.F}
    (h : z ∈ IntermediateField.adjoin ℂ ({x} : Set Phase.F)) :
    mirror z ∈ IntermediateField.adjoin ℂ ({mirror x} : Set Phase.F) := by
  let B := IntermediateField.adjoin ℂ ({mirror x} : Set Phase.F)
  let A : IntermediateField ℂ Phase.F :=
    { B.toSubfield.comap mirror.toRingHom with
      algebraMap_mem' := by
        intro t
        change mirror (inc (Phase.const t)) ∈ B
        rw [reflected]
        exact B.algebraMap_mem (star t) }
  have hsub : IntermediateField.adjoin ℂ ({x} : Set Phase.F) ≤ A := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro t ht
    have hh : t = x := ht
    subst t
    exact IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton (mirror x))
  exact hsub h

theorem coord_derivs (b : Curve) : D (inc (Z b)) ≠ 0 ∧ D (inc (W b)) ≠ 0 := by
  rw [D_inc,D_inc]
  have hx := (b.dx 0).ofReal_comp
  have hy := (b.dy 0).ofReal_comp
  have hn (c : ℂ) (hc : c = Complex.I ∨ c = -Complex.I) :
      (b.u 0 : ℂ) + c * (b.v 0 : ℂ) ≠ 0 := by
    intro he
    apply Arc.velocity_norm b 0
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    rcases hc with rfl|rfl <;> simp at hr hi <;> simp [hr,hi]
  constructor
  · apply inc_nonzero 0
    exact (hx.add (hy.const_mul Complex.I)).deriv.trans_ne (hn _ (.inl rfl))
  · apply inc_nonzero 0
    exact (hx.sub (hy.const_mul Complex.I)).deriv.trans_ne
      (by simpa [sub_eq_add_neg] using hn _ (.inr rfl))

theorem transcendental_of_D {x : Phase.F} (hx : D x ≠ 0) : Transcendental ℂ x := by
  intro h
  let B := IntermediateField.adjoin ℂ ({x} : Set Phase.F)
  haveI : FiniteDimensional ℂ B := IntermediateField.adjoin.finiteDimensional h.isIntegral
  have he : B = ⊥ := B.eq_bot_of_isAlgClosed_of_isAlgebraic
  have hx' : x ∈ B := IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton x)
  rw [he] at hx'
  obtain ⟨a,ha⟩ := hx'
  exact hx (ha ▸ D_const a)

theorem independent_fibers (g : Curve) (hg : ¬Chords.IsCircle g) :
    inc (W g) ∉ IntermediateField.adjoin ℂ ({inc (Z g)} : Set Phase.F) ∧
    inc (Z g) ∉ IntermediateField.adjoin ℂ ({inc (W g)} : Set Phase.F) := by
  obtain ⟨hs,ht⟩ := swap_coordinates g
  have hn : inc (W g) ∉ IntermediateField.adjoin ℂ ({inc (Z g)} : Set Phase.F) := by
    intro h
    have h' := mirrored h
    rw [ht,hs] at h'
    obtain ⟨a,b,c,d,hn,he⟩ := mobius _ _ (transcendental_of_D (coord_derivs g).1)
      (transcendental_of_D (coord_derivs g).2) h h'
    apply hg
    apply Motion.isCircle (g := g)
    apply fractional_circle g a b c d
    · by_contra! hz
      exact hn (by simp [hz.1,hz.2])
    change inc (W g) * (inc (Phase.const c)*inc (Z g) + inc (Phase.const d)) =
      inc (Phase.const a)*inc (Z g) + inc (Phase.const b) at he
    simp only [← map_mul, ← map_add] at he
    intro t
    have hh := congrArg (fun f : Phase.A => f.val t) (inc_injective he)
    exact hh
  refine ⟨hn,fun h => hn ?_⟩
  simpa only [hs,ht] using mirrored h

end Billiards.Jet
