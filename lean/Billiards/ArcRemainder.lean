-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcRemainder
/-- Reduce any noncongruent endpoint to the proper one-turn interval. -/
theorem proper_gap (L : ℝ) (hL : 0 < L) (x y : ℝ) (hn : ¬∃ n : ℤ, y = x + n • L) :
    ∃ n : ℤ, x < y+n • L ∧ y+n • L < x+L := by
  obtain ⟨n, hmem, _⟩ := existsUnique_sub_zsmul_mem_Ico hL y x
  refine ⟨-n, ?_⟩
  rw [neg_smul, ← sub_eq_add_neg]
  refine ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
  intro heq
  exact hn ⟨n, sub_eq_iff_eq_add.mp heq.symm⟩

end Billiards.ArcRemainder
