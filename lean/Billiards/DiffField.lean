-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

namespace Billiards.DiffField
/-- Extension of the analytic derivation to a field of fractions. -/
theorem fraction_derivation {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (d : Derivation ℤ R R) :
    ∃ D : Derivation ℤ K K, ∀ a, D (algebraMap R K a) = algebraMap R K (d a) := by
  classical
  let i : R →+* K := algebraMap R K
  let δ : R → K := fun a => i (d a)
  have hadd (a b : R) : δ (a + b) = δ a + δ b := by
    simp only [δ, map_add]
  have hmul (a b : R) : δ (a * b) = i a * δ b + i b * δ a := by
    simp only [δ, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  have hd1 : δ 1 = 0 := by
    have h := hmul 1 1
    simp only [mul_one, map_one, one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hrepr (x : K) : ∃ a b : R, i b ≠ 0 ∧ x * i b = i a := by
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
    exact ⟨a, b.val, (IsLocalization.map_units K b).ne_zero, h⟩
  have hex (x : K) : ∃ u : K, ∀ a b : R, x * i b = i a →
      δ a = u * i b + x * δ b := by
    obtain ⟨p, q, hq, hp⟩ := hrepr x
    refine ⟨(δ p - x * δ q) / i q, ?_⟩
    intro a b ha
    have he : p * b = a * q := by
      apply IsFractionRing.injective R K
      change i (p * b) = i (a * q)
      rw [map_mul, map_mul, ← hp, ← ha]
      ring
    have hd := congrArg δ he
    rw [hmul, hmul, ← hp, ← ha] at hd
    apply sub_eq_iff_eq_add.mp
    symm
    apply mul_right_cancel₀ hq
    rw [mul_right_comm _ (i b) (i q), div_mul_cancel₀ _ hq]
    linear_combination hd
  choose F hF using hex
  have hext (a : R) : F (i a) = δ a := by
    have h := hF (i a) a 1 (by rw [map_one, mul_one])
    simpa only [map_one, mul_one, hd1, mul_zero, add_zero] using h.symm
  have hlaws (x y : K) :
      F (x + y) = F x + F y ∧ F (x * y) = x * F y + y * F x := by
    obtain ⟨a, b, hb, hx⟩ := hrepr x
    obtain ⟨c, e, he, hy⟩ := hrepr y
    have hbe : i (b * e) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hb he
    have criterion (z u : K) (n : R) (hz : z * i (b * e) = i n)
        (hu : δ n = u * i (b * e) + z * δ (b * e)) : F z = u := by
      apply mul_right_cancel₀ hbe
      exact add_right_cancel ((hF z n (b * e) hz).symm.trans hu)
    constructor
    · refine criterion _ _ (a * e + c * b) ?_ ?_
      · simp only [map_mul, map_add, ← hx, ← hy]
        ring
      · rw [hadd, hmul, hmul, hmul, hF x a b hx, hF y c e hy,
            ← hx, ← hy, map_mul]
        ring
    · refine criterion _ _ (a * c) ?_ ?_
      · simp only [map_mul, ← hx, ← hy]
        ring
      · rw [hmul, hmul, hF x a b hx, hF y c e hy, ← hx, ← hy, map_mul]
        ring
  let f : K →+ K :=
    { toFun := F
      map_zero' := by
        simpa only [δ, map_zero] using hext 0
      map_add' := fun x y => (hlaws x y).1 }
  let L : K →ₗ[ℤ] K :=
    { toFun := f
      map_add' := fun x y => f.map_add x y
      map_smul' := by
        intro n x
        change f (n • x) = n • f x
        apply map_zsmul }
  let D : Derivation ℤ K K :=
    { toLinearMap := L
      map_one_eq_zero' := by
        change F 1 = 0
        simpa only [map_one, hd1] using hext 1
      leibniz' := by
        intro x y
        change F (x * y) = x • F y + y • F x
        simp only [smul_eq_mul]
        exact (hlaws x y).2 }
  exact ⟨D, fun a => hext a⟩

end Billiards.DiffField
