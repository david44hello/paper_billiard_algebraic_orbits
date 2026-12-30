-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetRows
public import Billiards.JetBinomial
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

variable {K R E : Type} [Field K] [CharZero K] [CommRing R] [CommRing E]

def squares {L : Type} [CommRing L] (P : ℕ → L) (n : ℕ) :=
  ∑ i ∈ range (n+1), P i * P (n-i)

/-- Normalized coefficients have poles of at most the corresponding
order. We clear these poles before evaluating at a zero of Δ. -/
theorem scaled_exists (σ : K →+* R) (ι : R →+* E) (d : R) (P : ℕ → E)
    (h0 : P 0 = 1) (H : ℕ → R)
    (he : ∀ n ∈ Icc 1 5, ι d * squares P n = ι (H n)) :
    ∃ Q : ℕ → R, ∀ n ≤ 5, ι (Q n) = ι d ^ n * P n := by
  classical
  have all (n : ℕ) (hn : n ≤ 5) : ι d ^ n * P n ∈ ι.range := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hz : n = 0
      · simp [hz,h0]
      have hn1 : 1 ≤ n := by omega
      let f (i : ℕ) := (ι d ^ i * P i) * (ι d ^ (n-i) * P (n-i))
      have hsum : (∑ i ∈ range (n+1), f i) ∈ ι.range := by
        have hh : (∑ i ∈ range (n+1), f i) = ι d ^ n * squares P n := by
          rw [squares,mul_sum]
          apply sum_congr rfl
          intro i hi
          have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
          unfold f
          rw [mul_entry (ι d) i n hi']
          ring
        refine ⟨d^(n-1)*H n,?_⟩
        rw [hh,map_mul,map_pow,← he n (mem_Icc.mpr ⟨hn1,hn⟩),
          ← mul_assoc,← pow_succ,Nat.sub_add_cancel hn1]
      have ht : n ∈ (range (n+1)).erase 0 := mem_erase.mpr ⟨hz,mem_range.mpr (by omega)⟩
      have hr : (∑ i ∈ ((range (n+1)).erase 0).erase n, f i) ∈ ι.range := by
        apply ι.range.sum_mem
        intro i hi
        simp only [mem_erase,mem_range] at hi
        exact ι.range.mul_mem (ih i (by omega) (by omega)) (ih (n-i) (by omega) (by omega))
      rw [← add_sum_erase _ f (show 0 ∈ range (n+1) by simp),
        ← add_sum_erase _ f ht,← add_assoc] at hsum
      have hm := ι.range.sub_mem hsum hr
      rw [add_sub_cancel_right] at hm
      have hh : f 0 + f n = 2*(ι d^n * P n) := by simp [f,h0,two_mul]
      rw [hh] at hm
      have hinv : ι (σ ((2 : K)⁻¹)) * 2 = 1 := by
        have hh' := congrArg (ι.comp σ) (inv_mul_cancel₀ (by norm_num : (2:K) ≠ 0))
        simpa only [map_mul,map_ofNat,map_one,RingHom.comp_apply] using hh'
      have h := ι.range.mul_mem (show ι (σ ((2:K)⁻¹)) ∈ ι.range from ⟨_,rfl⟩) hm
      rw [← mul_assoc,hinv,one_mul] at h
      exact h
  have aux (n : ℕ) : ∃ q : R, n ≤ 5 → ι q = ι d ^ n * P n := by
    by_cases hn : n ≤ 5
    · obtain ⟨q,hq⟩ := all n hn
      exact ⟨q,fun _ => hq⟩
    exact ⟨0,fun h => False.elim (hn h)⟩
  choose Q hQ using aux
  exact ⟨Q,hQ⟩

theorem scaled_eq (ι : R →+* E) (hi : Function.Injective ι) (d : R)
    (P : ℕ → E) (Q H : ℕ → R)
    (hq : ∀ n ≤ 5, ι (Q n) = ι d ^ n * P n)
    (he : ∀ n ∈ Icc 1 5, ι d * squares P n = ι (H n))
    {n : ℕ} (hn : n ∈ Icc 1 5) : squares Q n = d^(n-1)*H n := by
  apply hi
  obtain ⟨hn1,hn5⟩ := mem_Icc.mp hn
  rw [map_mul,map_pow,← he n hn,← mul_assoc,← pow_succ,Nat.sub_add_cancel hn1]
  rw [squares,squares,map_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [map_mul,hq i (by omega),hq (n-i) (by omega),mul_entry (ι d) i n hi']
  ring

theorem leading_at (v : R →+* K) (d : R) (Q H : ℕ → R)
    (h0 : Q 0 = 1) (hd : v d = 0) (h1 : v (H 1) ≠ 0)
    (he : ∀ n ∈ Icc 1 5, squares Q n = d^(n-1)*H n) :
    (∀ n ≤ 5, v (Q n) ≠ 0) ∧ (∀ i j, 2 ≤ i → i < j → j ≤ 4 →
      ∀ l ∈ Icc 1 i, v (Q (i-l))*v (Q j) ≠ v (Q (j-l))*v (Q i)) := by
  refine JetBinomial.half (v ∘ Q) (by simp [h0]) ?_ ?_
  · intro hz
    have h := congrArg v (he 1 (by decide))
    change v (Q 1) = 0 at hz
    apply h1
    simpa [squares,Finset.sum_range_succ,h0,hz] using h.symm
  · intro n hn
    have hn' := mem_Icc.mp hn
    have h := congrArg v (he n (mem_Icc.mpr ⟨by omega,hn'.2⟩))
    simpa only [squares,Function.comp_apply,map_sum,map_mul,map_pow,hd,
      zero_pow (show n-1 ≠ 0 by omega),zero_mul] using h

end Billiards.Jet
