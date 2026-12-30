-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetChart
public import Billiards.JetPivot
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

namespace Data
variable {K R E S : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [CommRing S] (D : Data K R E)

/-- By the same Taylor test and odd zero the first length row cannot
become constant after truncation. No regularity of the competing jet
is needed. -/
theorem not_constant {τ : E →+* S} {L : Subring E}
    (hl : D.fromRing L) (ht : TaylorTest (D.ι.comp D.σ) L τ)
    (c : K) : τ (D.root * D.P 1) ≠ D.constMap τ c := by
  intro h
  let f : Fin 2 → E := ![1, D.root * D.P 1]
  have hf (i : Fin 2) : f i ∈ L := by
    fin_cases i
    · exact L.one_mem
    · exact L.mul_mem hl.1 (hl.2.2.2 1 (by decide))
  obtain ⟨M,hm,hf',hs⟩ := ht _ (by decide : Fintype.card (Fin 2) ≤ 23) f hf
  have hz : D.ι (D.σ c) * 1 ∈ M := hs c _ (hf' 0)
  rw [mul_one] at hz
  have he : D.ι (D.σ c) = D.root * D.P 1 := by
    apply sub_eq_zero.mp
    apply hm _ (M.sub_mem hz (show D.root * D.P 1 ∈ M from hf' 1))
    rw [map_sub,h]; exact sub_self _
  have hp : clears D.ι D.d (D.P 1) := ⟨1,D.Q 1,(D.scale 1 (by decide)).symm⟩
  have hzero := (clears.separate D.inj D.hd D.curve D.faithful D.simple D.sq
    (clears.of_base _ _ _) hp he).2
  have heq := D.scale 1 (by decide)
  rw [hzero,mul_zero] at heq
  exact D.vn 1 (by decide) (by rw [D.inj (heq.trans (map_zero _).symm),map_zero])

theorem first_nonzero {τ : E →+* S} {L : Subring E}
    (hl : D.fromRing L) (ht : TaylorTest (D.ι.comp D.σ) L τ)
    (T : ℕ → S) (p : K) (h0 : IsUnit (T 0))
    (he : T 1 = τ (D.root * D.P 1) + D.constMap τ p) :
    squares T 1 ≠ 0 := by
  intro hz
  have h2 : IsUnit (2 : S) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : K) ≠ 0)).map (D.constMap τ)
  have heq : 2 * (T 0 * T 1) = 0 := by
    simpa [squares,sum_range_succ,two_mul,mul_comm] using hz
  have hh : T 1 = 0 := h0.mul_left_cancel (h2.mul_left_cancel (by simpa using heq))
  apply D.not_constant hl ht (-p)
  rw [map_neg,← add_eq_zero_iff_eq_neg,← he,hh]

end Data

end Billiards.Jet
