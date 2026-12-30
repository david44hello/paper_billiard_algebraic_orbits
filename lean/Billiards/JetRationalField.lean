-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetUniversal
public import Billiards.JetProject
public import Billiards.FieldDescent
public import Billiards.Chords
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open PowerSeries Chords
namespace Length
variable {F : Type} [Field F] [CharZero F] (d : Length F)

def grid (ij : Grid 5 22) := d.sample (ij.1.val+1) (ij.2.val+1)

/-- The analytic radial data also supply competing jets under any
second embedding. Thus length lies in the field of mixed derivatives. -/
theorem agreement {K : Type} [Field K] [CharZero K] (f g : F →+* K)
    (hu : d.Unique f) (he : ∀ ij, f (d.grid ij) = g (d.grid ij)) :
    f d.l = g d.l := by
  obtain ⟨φ,hφ⟩ := taylor_exists d.Δ g
  have hn : coeff 0 (d.row φ d.l 0) ≠ 0 := by
    rw [row_initial d g φ hφ]
    exact fun hh => d.hn (g.injective (hh.trans (map_zero _).symm))
  symm
  rw [← d.row_initial g φ hφ]
  refine hu (d.row φ d.l) (d.row φ (d.x-d.a)) (d.row φ (d.z-d.b))
    (d.shift g d.a) (d.shift g d.b) (by simp [shift]) (by simp [shift])
    (fun i hi => d.row_shift g φ hφ d.fixedX d.pureA i (Nat.ne_of_gt (mem_Icc.mp hi).1))
    (fun i hi => d.row_shift g φ hφ d.fixedZ d.pureB i (Nat.ne_of_gt (mem_Icc.mp hi).1)) hn ?_ ?_
  · intro i hi n hn; rw [d.row_square]
  · intro i hi n hn
    obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
    obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
    have hem := he (⟨i-1,by omega⟩,⟨n-1,by omega⟩)
    simp only [grid,Nat.sub_add_cancel hi,Nat.sub_add_cancel hn] at hem
    rw [d.row_coeff g φ hφ,hem]

theorem rational {k : Type} [Field k] [Algebra k F]
    (hu : ∀ (K : Type) [Field K] [CharZero K] (j : F →+* K), d.Unique j) :
    d.l ∈ IntermediateField.adjoin k (Set.range d.grid) := by
  let B := IntermediateField.adjoin k (Set.range d.grid)
  suffices h : ∀ (L : Type) [Field L] [Algebra B L] (f g : F →ₐ[B] L), f d.l = g d.l by
    obtain ⟨a,ha⟩ := FieldDescent.descend d.l h
    exact ha ▸ (show algebraMap B F a ∈ B from a.property)
  intro L inst iA f g
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap B L).injective
  apply d.agreement f.toRingHom g.toRingHom (hu _ _)
  intro ij
  let z : B := ⟨d.grid ij, IntermediateField.subset_adjoin _ _ (Set.mem_range_self ij)⟩
  exact (f.commutes z).trans (g.commutes z).symm

end Length

end Billiards.Jet
