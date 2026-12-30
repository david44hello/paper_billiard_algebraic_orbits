-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetConstRatio
public import Billiards.Periodic
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Phase
local instance : Algebra ℂ Phase.F := scalarHom.toAlgebra

private theorem leibniz {K : Type} [Field K] (D : Derivation ℤ K K) (a b : K) :
    D (a*b) = a*D b + b*D a := D.leibniz _ _

/-- The constant field for differentiation of periodic meromorphic
functions is exactly the complex numbers. -/
theorem constants_field (x : Phase.F) (hx : D x = 0) :
    ∃ c : ℂ, algebraMap ℂ Phase.F c = x := by
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors Phase.A) x
  change x * inc b.val = inc a at he
  have hn : inc b.val ≠ 0 := (IsLocalization.map_units Phase.F b).ne_zero
  have hb : ∃ t : ℝ, b.val.val t ≠ 0 := by
    by_contra! h
    have h' : b.val = 0 := Subtype.ext (funext h)
    exact hn (by rw [h',map_zero])
  have hd := congrArg D he
  rw [leibniz D,hx,D_inc,D_inc,mul_zero,add_zero] at hd
  have hv : diff a * b.val = a * diff b.val := by
    apply inc_injective
    rw [map_mul,map_mul,← hd,← he]
    ring
  have hr (t : ℝ) : deriv a.val t * b.val.val t = a.val t * deriv b.val.val t :=
    congrArg (fun f : Phase.A => f.val t) hv
  obtain ⟨c,hc⟩ := JetConstRatio.ratio a.val b.val.val a.property.1 b.val.property.1 hb hr
  refine ⟨c,?_⟩
  apply mul_right_cancel₀ hn
  rw [he]
  change inc (Phase.const c) * inc b.val = inc a
  rw [← map_mul]
  exact congrArg inc (Subtype.ext (funext hc)).symm

end Billiards.Jet
