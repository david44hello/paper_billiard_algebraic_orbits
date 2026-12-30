-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetRows
public import Billiards.JetLeading
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open JetLeading

variable {R E K : Type} [CommRing R] [CommRing E] [Field K]

/-- After multiplying the first pivot comparison by a power of Δ, both
top coefficients can be tested at a zero of Δ. -/
theorem scaled_cross (ι : R →+* E) (a b Q p : ℕ → R) (P : ℕ → E)
    (d c : R) (i j l : ℕ) (hi : 2 ≤ i) (hij : i < j) (hl : 1 ≤ l) (hlj : l ≤ j)
    (hs : ∀ n, n ≤ j → ι (Q n) = (ι d)^n * P n)
    (hz : ∀ k, 1 ≤ k → k < l → p k = 0)
    (he : ι d * (A (ι ∘ a) P (ι ∘ p) i * B (ι ∘ b) P j -
          A (ι ∘ b) P (ι ∘ p) j * B (ι ∘ a) P i) = ι c) :
    ι (conv a Q p d i l * row b Q d j - conv b Q p d j l * row a Q d i) =
      ι (d^(i+j-l-1) * c) := by
  have hm : ∀ k, 1 ≤ k → k < l → (ι ∘ p) k = 0 :=
    fun k h h' => by simp [hz k h h']
  have hs' := fun n (hn : n ≤ i) => hs n (hn.trans hij.le)
  rw [cut _ _ _ _ _ hl hm, cut (ι ∘ b) _ _ _ _ hl hm] at he
  rw [map_sub,map_mul,map_mul,map_mul ι (d^_),map_pow,← he]
  rw [show ι (conv a Q p d i l) = _ from conv_scale ι a Q p P d i l hs',
    show ι (conv b Q p d j l) = _ from conv_scale ι b Q p P d j l hs,
    show ι (row a Q d i) = _ from row_scale ι a Q P d i hs',
    show ι (row b Q d j) = _ from row_scale ι b Q P d j hs]
  have h2 : (ι d)^(j-l) * (ι d)^i = (ι d)^(i+j-l-1) * ι d := by
    rw [← pow_add, ← pow_succ, show j-l+i = i+j-l-1+1 by omega]
  by_cases hli : l ≤ i
  · have h1 : (ι d)^(i-l) * (ι d)^j = (ι d)^(i+j-l-1) * ι d := by
      rw [← pow_add, ← pow_succ, show i-l+j = i+j-l-1+1 by omega]
    linear_combination
      tailA (ι ∘ a) P (ι ∘ p) i l * B (ι ∘ b) P j * h1 -
      tailA (ι ∘ b) P (ι ∘ p) j l * B (ι ∘ a) P i * h2
  · have h0 : tailA (ι ∘ a) P (ι ∘ p) i l = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [Icc_eq_empty_of_lt (lt_of_le_of_lt (mem_Icc.mp hk).2 (not_le.mp hli)),sum_empty]
    rw [h0]
    linear_combination -tailA (ι ∘ b) P (ι ∘ p) j l * B (ι ∘ a) P i * h2

/-- One simple zero with the distinct binomial ratios already forces
the competing pure coefficients to vanish through the second pivot. -/
theorem vanish_through_second (ι : R →+* E) (hin : Function.Injective ι)
    (v : R →+* K) (a b Q p : ℕ → R) (P : ℕ → E) (d c : R) (i j : ℕ)
    (hi : 2 ≤ i) (hij : i < j) (ha : a i = 1) (hb : b j = 1)
    (hs : ∀ n, n ≤ j → ι (Q n) = (ι d)^n * P n)
    (hd : v d = 0) (hn : ∀ n ≤ j, v (Q n) ≠ 0)
    (hp : ∀ n ∈ Icc 1 j, p n ≠ 0 → v (p n) ≠ 0)
    (hr : ∀ l ∈ Icc 1 i, v (Q (i-l)) * v (Q j) ≠ v (Q (j-l)) * v (Q i))
    (he : ι d * (A (ι ∘ a) P (ι ∘ p) i * B (ι ∘ b) P j -
      A (ι ∘ b) P (ι ∘ p) j * B (ι ∘ a) P i) = ι c) :
    ∀ n ∈ Icc 1 j, p n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind l ih =>
    intro h
    obtain ⟨hl,hlj⟩ := mem_Icc.mp h
    by_contra hne
    have hv := hp l h hne
    have hz : ∀ k, 1 ≤ k → k < l → p k = 0 :=
      fun k hk hk' => ih k hk' (mem_Icc.mpr ⟨hk,hk'.le.trans hlj⟩)
    have hv' := congrArg v (hin (scaled_cross ι a b Q p P d c i j l hi hij hl hlj hs hz he))
    rw [map_sub,map_mul,map_mul,map_mul,map_pow,hd,zero_pow (show i+j-l-1 ≠ 0 by omega),
      zero_mul,leading v b Q d j hd (by omega) hb, leading v a Q d i hd (by omega) ha,
      leading_conv v b Q p d j l hd hl hlj hb] at hv'
    by_cases hli : l ≤ i
    · rw [leading_conv v a Q p d i l hd hl hli ha] at hv'
      apply hr l (mem_Icc.mpr ⟨hl,hli⟩)
      apply mul_left_cancel₀ hv
      linear_combination hv'
    · have h0 : conv a Q p d i l = 0 := by
        apply sum_eq_zero
        intro k hk
        rw [Icc_eq_empty_of_lt (lt_of_le_of_lt (mem_Icc.mp hk).2 (not_le.mp hli)),sum_empty]
      rw [h0,map_zero,zero_mul,zero_sub,neg_eq_zero] at hv'
      exact mul_ne_zero (mul_ne_zero hv (hn _ (Nat.sub_le _ _))) (hn _ hij.le) hv'

end Billiards.Jet
