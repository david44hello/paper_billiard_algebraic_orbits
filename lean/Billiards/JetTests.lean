-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetLists
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

/-! The second list uses the eight rational products with both indices
positive, the three affine columns and twelve radical columns. The
third list needs only two positive products and fifteen radical columns
apart from the affine ones. -/
def secondPairs : Fin 8 → ℕ × ℕ :=
  ![(1,1),(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,3)]
def thirdPairs : Fin 2 → ℕ × ℕ := ![(1,1),(1,2)]

theorem pairs2 (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 4) (hs : i+j ≤ 6) :
    ∃ t, secondPairs t = (i,j) := by
  have hi' : i ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | decide

theorem pairs3 (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3) (hs : i+j ≤ 3) :
    ∃ t, thirdPairs t = (i,j) := by
  have hi' : i = 1 := by omega
  subst i
  interval_cases j <;> first | omega | decide

namespace Data
variable {K R E S : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [CommRing S] (D : Data K R E)

/-- The 23-column bound suffices simultaneously for both comparison
identities and for nonvanishing of the first row. -/
theorem tests_of_taylor {L : Subring E} {τ : E →+* S}
    (hd : D.SquaredAffine) (hl : D.fromRing L) (ht : TaylorTest (D.ι.comp D.σ) L τ) :
    D.Tests τ := by
  obtain ⟨M₁,W₁,t₁⟩ := D.build_columns (h := 4) (n := 6) (r := 4) hd hl ht
    secondPairs (by decide) (by decide) (by decide) (by decide) pairs2
  obtain ⟨M₂,W₂,t₂⟩ := D.build_columns (h := 3) (n := 3) (r := 5) hd hl ht
    thirdPairs (by decide) (by decide) (by decide) (by decide) pairs3
  obtain ⟨M,t,hf,hs⟩ := ht (Fin 5) (by decide) (fun i => D.P (i.val+1))
    (fun i => hl.2.2.2 _ i.isLt)
  refine make_tests t ?_ W₁ t₁ W₂ t₂
  intro i hi hj c
  apply hs
  have h := hf ⟨i-1,by omega⟩
  simpa only [show i-1+1 = i by omega] using h

theorem tests_series {F : Type} [Field F] (H : Data K R (PowerSeries K))
    (D : Derivation ℤ F F) (j : F →+* K) (φ : F →+* PowerSeries K)
    (hh : ∀ x n, PowerSeries.coeff n (φ x) = j ((D : F → F)^[n] x / (n.factorial : F)))
    (τ : PowerSeries K →+* S)
    (hτ : ∀ f, τ f = 0 → ∀ n < 23, PowerSeries.coeff n f = 0)
    (hC : H.ι.comp H.σ = PowerSeries.C)
    (hd : H.SquaredAffine) (hl : H.fromRing φ.range) : H.Tests τ := by
  apply H.tests_of_taylor hd hl
  rw [hC]
  exact taylor_test D j φ hh τ hτ

end Data

end Billiards.Jet
