-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetRanges
public import Billiards.JetLeibniz
public import Billiards.JetPowerSeries
public import Billiards.JetDiffRow
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open PowerSeries
variable {K F S E : Type} [Field K] [Field F] [CommRing S] [CommRing E]

/-- Truncation loses no information on the scalar span of each family
of at most 23 elements from the field of translated functions. -/
def TaylorTest (c : K →+* E) (L : Subring E) (τ : E →+* S) : Prop :=
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ 23 → ∀ f : I → E, (∀ i, f i ∈ L) →
    ∃ M : AddSubgroup E, Data.Tested τ M ∧ (∀ i, f i ∈ M) ∧
      ∀ a : K, ∀ z ∈ M, c a * z ∈ M

/-- A linear relation on the initial derivative rows propagates over
any extension of the coefficient field. -/
theorem all_rows (D : Derivation ℤ F F) (j : F →+* K) {I : Type} [Fintype I]
    (a : I → K) (f : I → F) (hsize : Fintype.card I ≤ 23)
    (h : ∀ n < 23, (∑ i, a i * j ((D : F → F)^[n] (f i))) = 0) (n : ℕ) :
    (∑ i, a i * j ((D : F → F)^[n] (f i))) = 0 := by
  let e := Fintype.equivFin I
  let p (v : Fin (Fintype.card I) → F) := ∑ i, a i * j (v (e i))
  have ht := JetDiffRow.finite_rows D (f ∘ e.symm) n
  have hz : p (fun i => (D : F → F)^[n] ((f ∘ e.symm) i)) = 0 := by
    refine Submodule.span_induction (p := fun v _ => p v = 0) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨r,rfl⟩
      simpa only [p,Function.comp_apply,Equiv.symm_apply_apply] using h r.val (r.isLt.trans_le hsize)
    · simp [p]
    · intro x y _ _ hx hy
      simpa only [p,Pi.add_apply,map_add,mul_add,sum_add_distrib,add_zero] using
        congrArg₂ (· + ·) hx hy
    · intro b x _ hx
      have he : p (b • x) = j b * p x := by
        simp only [p,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      rw [he,hx,mul_zero]
  simpa [p] using hz

theorem taylor_test [CharZero K] (D : Derivation ℤ F F) (j : F →+* K)
    (φ : F →+* PowerSeries K)
    (hh : ∀ x n, coeff n (φ x) = j ((D : F → F)^[n] x / (n.factorial : F)))
    (τ : PowerSeries K →+* S)
    (hτ : ∀ f, τ f = 0 → ∀ n < 23, coeff n f = 0) :
    TaylorTest (C : K →+* PowerSeries K) φ.range τ := by
  intro I inst hi f h
  choose g hg using (show ∀ i, ∃ x, φ x = f i from h)
  let V := Submodule.span K (Set.range f)
  refine ⟨V.toAddSubgroup,?_,fun i => Submodule.subset_span (Set.mem_range_self i),
    fun a z h => by rw [← PowerSeries.smul_eq_C_mul]; exact V.smul_mem a h⟩
  intro z hz ht
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (show z ∈ V from hz)
  have eq (n) : coeff n (∑ i, a i • f i) =
      (∑ i, a i * j ((D : F → F)^[n] (g i))) / (n.factorial : K) := by
    rw [map_sum,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    rw [← hg i,coeff_smul,hh,map_div₀,map_natCast,smul_eq_mul,mul_div_assoc]
  have hrow (n) (hn : n < 23) : (∑ i, a i * j ((D : F → F)^[n] (g i))) = 0 := by
    have ht' := hτ _ ht n hn
    rw [eq] at ht'
    exact (div_eq_zero_iff.mp ht').resolve_right (by exact_mod_cast n.factorial_ne_zero)
  ext n
  rw [eq, all_rows D j a g hi hrow n, zero_div,map_zero]

theorem taylor_exists [CharZero F] [CharZero K] (D : Derivation ℤ F F) (j : F →+* K) :
    ∃ φ : F →+* PowerSeries K,
      ∀ x n, coeff n (φ x) = j ((D : F → F)^[n] x / (n.factorial : F)) :=
  JetPowerSeries.series_map j D (JetLeibniz.conv D)

end Billiards.Jet
