-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetRational
public import Billiards.JetLinearCoeff
public import Billiards.JetNoncritical
public import Billiards.JetFiberDegree
public import Billiards.JetSecondValue
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Polynomial
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M] [CharZero k]

theorem degree_one [IsAlgClosed L] (x y : L)
    (hx : Transcendental k x) (hy : Transcendental k y)
    (p q r s : k[X]) (hc : IsCoprime p q) (hn : aeval x q ≠ 0) (hm : aeval y s ≠ 0)
    (he : y * aeval x q = aeval x p) (hf : x * aeval y s = aeval y r) :
    p.natDegree ≤ 1 ∧ q.natDegree ≤ 1 := by
  let f := p.map (algebraMap k L) - C y * q.map (algebraMap k L)
  have ev (t : L) : f.eval t = aeval t p - y * aeval t q := by
    simp only [f,eval_sub,eval_mul,eval_C,eval_map,aeval_def]
  have hz : f.eval x = 0 := by rw [ev,he,sub_self]
  have hder : f.derivative.eval x ≠ 0 := by
    have h := JetNoncritical.wronskian x y hx hy p q hc hn he
    simpa only [f,derivative_sub,derivative_C_mul,derivative_map,eval_sub,eval_mul,
      eval_C,eval_map,aeval_def] using h
  have hu (t : L) (ht : f.eval t = 0) : t = x := by
    rw [ev,sub_eq_zero] at ht
    have hh : aeval t q ≠ 0 := by
      intro hh
      rw [hh,mul_zero] at ht
      obtain ⟨a,b,hb⟩ := hc
      have h' := congrArg (aeval t) hb
      simp [hh,ht] at h'
    have hv := JetSecondValue.transport x y hx p q r s hn he hf t hh ht.symm
    exact mul_right_cancel₀ hm (hv.trans hf.symm)
  exact JetLinearCoeff.coeffs y hy p q (JetFiberDegree.degree f x hz hder hu).le

theorem trans_map (i : M →ₐ[k] L) {x : M} (hx : Transcendental k x) :
    Transcendental k (i x) := by
  rintro ⟨p,hp,hz⟩
  rw [aeval_algHom,AlgHom.comp_apply] at hz
  exact hx ⟨p,hp,i.injective (hz.trans (map_zero _).symm)⟩

/-- Two transcendental coordinates that each lie in the other's
rational field satisfy a fractional linear relation. -/
theorem mobius (x y : M) (hx : Transcendental k x) (hy : Transcendental k y)
    (hu : y ∈ IntermediateField.adjoin k ({x} : Set M))
    (hv : x ∈ IntermediateField.adjoin k ({y} : Set M)) :
    ∃ a b c d : k, algebraMap k M c * x + algebraMap k M d ≠ 0 ∧
      y * (algebraMap k M c * x + algebraMap k M d) =
        algebraMap k M a * x + algebraMap k M b := by
  obtain ⟨p,q,hc,hn,he⟩ := JetRational.reduce x y hx hy.ne_zero hu
  obtain ⟨r,s,_,hm,hf⟩ := JetRational.reduce y x hy hx.ne_zero hv
  let i : M →ₐ[k] AlgebraicClosure M := IsScalarTower.toAlgHom k M _
  have haa (t : M) (P : k[X]) : aeval (i t) P = i (aeval t P) := by
    rw [aeval_algHom,AlgHom.comp_apply]
  obtain ⟨hp,hq⟩ := degree_one (i x) (i y) (trans_map i hx) (trans_map i hy)
    p q r s hc (by rw [haa]; exact (map_ne_zero i).mpr hn)
    (by rw [haa]; exact (map_ne_zero i).mpr hm)
    (by rw [haa,haa,← map_mul,he]) (by rw [haa,haa,← map_mul,hf])
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp
  obtain ⟨c,d,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hq
  exact ⟨a,b,c,d,by simpa using hn,by simpa using he⟩

end Billiards.Jet
