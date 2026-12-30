-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

namespace Billiards.FieldDescent

open scoped TensorProduct

private lemma contraction (K : Type) [Field K] {M : Type}
    [AddCommGroup M] [Module K M] (x : M) (hx : x ≠ 0) :
    ∃ (φ : M →ₗ[K] K) (T : M ⊗[K] M →ₗ[K] M),
      φ x = 1 ∧ ∀ a b : M, T (a ⊗ₜ[K] b) = φ a • b := by
  let b := Module.Free.chooseBasis K M
  have hex : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    apply hx
    apply b.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    exact h i
  obtain ⟨i, hi⟩ := hex
  let φ : M →ₗ[K] K := (b.repr x i)⁻¹ • b.coord i
  refine ⟨φ, TensorProduct.lift (φ.smulRight (LinearMap.id : M →ₗ[K] M)), ?_, ?_⟩
  · exact inv_mul_cancel₀ hi
  · intro a c
    simp

private lemma binomial_remainder {R : Type} [CommRing R] (u v : R) (n : ℕ) :
    ∃ c : R, (u - v) ^ (n + 1) =
      u ^ (n + 1) - ((n : R) + 1) * u ^ n * v + v ^ 2 * c := by
  induction n with
  | zero =>
    exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨((n : R) + 1) * u ^ n + c * (u - v), ?_⟩
    rw [pow_succ (u - v) (n + 1), hc, Nat.cast_succ]
    ring

private lemma product_of_powers_eq_zero (E : Type) [Field E] [CharZero E]
    {R : Type} [CommRing R] [Algebra E R] (u v : R) (n : ℕ)
    (hu : u ^ (n + 1 + 1) = 0) (hv : v ^ (n + 1 + 1) = 0)
    (hd : (u - v) ^ (n + 1 + 1) = 0) :
    u ^ (n + 1) * v ^ (n + 1) = 0 := by
  obtain ⟨c, hc⟩ := binomial_remainder u v (n + 1)
  have he : ((n : R) + 1 + 1) * (u ^ (n + 1) * v ^ (n + 1)) = 0 := by
    calc
      _ = u ^ (n + 1 + 1) * v ^ n + c * v ^ (n + 1 + 1) -
          (u - v) ^ (n + 1 + 1) * v ^ n := by
            rw [hc, Nat.cast_add, Nat.cast_one]
            ring
      _ = 0 := by rw [hu, hv, hd]; ring
  have hs : ((n : E) + 1 + 1) • (u ^ (n + 1) * v ^ (n + 1)) = 0 := by
    simpa only [Algebra.smul_def, map_add, map_one, map_natCast] using he
  have hn : (n : E) + 1 + 1 ≠ 0 := by
    exact_mod_cast (show n + 1 + 1 ≠ 0 by omega)
  exact (smul_eq_zero.mp hs).resolve_left hn

private lemma tensor_power_step (E : Type) [Field E] [CharZero E]
    {A : Type} [CommRing A] [Algebra E A] (z : A) (n : ℕ)
    (hz : z ^ (n + 1 + 1) = 0)
    (hd : ∀ (B : Type) [CommRing B] [Algebra E B] (l r : A →ₐ[E] B),
      (l z - r z) ^ (n + 1 + 1) = 0) :
    z ^ (n + 1) = 0 := by
  let l : A →ₐ[E] A ⊗[E] A := Algebra.TensorProduct.includeLeft
  let r : A →ₐ[E] A ⊗[E] A := Algebra.TensorProduct.includeRight
  have hl : (l z) ^ (n + 1 + 1) = 0 := by
    rw [← map_pow, hz, map_zero]
  have hr : (r z) ^ (n + 1 + 1) = 0 := by
    rw [← map_pow, hz, map_zero]
  have hp := product_of_powers_eq_zero E (l z) (r z) n hl hr (hd _ l r)
  rw [← map_pow, ← map_pow] at hp
  change ((z ^ (n + 1)) ⊗ₜ[E] (1 : A)) *
    ((1 : A) ⊗ₜ[E] (z ^ (n + 1))) = 0 at hp
  have ht : (z ^ (n + 1)) ⊗ₜ[E] (z ^ (n + 1)) = 0 := by
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using hp
  by_contra hne
  obtain ⟨φ, T, hφ, hT⟩ := contraction E (z ^ (n + 1)) hne
  have hzero := congrArg T ht
  rw [hT, hφ, one_smul, map_zero] at hzero
  exact hne hzero

private lemma nilpotent_difference {K E : Type} [Field K] [Field E] [Algebra K E]
    (x : E)
    (h : ∀ (L : Type) [Field L] [Algebra K L] (f g : E →ₐ[K] L), f x = g x)
    {A : Type} [CommRing A] [Algebra K A] (f g : E →ₐ[K] A) :
    IsNilpotent (f x - g x) := by
  have hp : ∀ P : Ideal A, P.IsPrime → f x - g x ∈ P := by
    intro P hP
    let _ : P.IsPrime := hP
    let L := FractionRing (A ⧸ P)
    let _ : Algebra K L :=
      ((algebraMap (A ⧸ P) L).comp (algebraMap K (A ⧸ P))).toAlgebra
    let q : A →ₐ[K] A ⧸ P := Ideal.Quotient.mkₐ K P
    let j : (A ⧸ P) →ₐ[K] L :=
      { toRingHom := algebraMap (A ⧸ P) L
        commutes' := fun _ => rfl }
    have hj : Function.Injective j := IsFractionRing.injective (A ⧸ P) L
    have he := h L ((j.comp q).comp f) ((j.comp q).comp g)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q (f x - g x) = 0
    rw [map_sub, sub_eq_zero]
    exact hj he
  rw [← mem_nilradical, nilradical_eq_sInf]
  rw [Submodule.mem_sInf]
  exact hp

private lemma uniform_exponent {K E : Type} [Field K] [Field E] [Algebra K E]
    (x : E)
    (h : ∀ (L : Type) [Field L] [Algebra K L] (f g : E →ₐ[K] L), f x = g x) :
    ∃ n : ℕ, ∀ (A : Type) [CommRing A] [Algebra K A] (f g : E →ₐ[K] A),
      (f x - g x) ^ (n + 1) = 0 := by
  let i : E →ₐ[K] E ⊗[K] E := Algebra.TensorProduct.includeLeft
  let j : E →ₐ[K] E ⊗[K] E := Algebra.TensorProduct.includeRight
  obtain ⟨n, hn⟩ := nilpotent_difference x h i j
  refine ⟨n, ?_⟩
  intro A _ _ f g
  let F : (E ⊗[K] E) →ₐ[K] A :=
    Algebra.TensorProduct.lift f g (fun a b => mul_comm _ _)
  have hFi : F (i x) = f x := by
    change f x * g 1 = f x
    rw [map_one, mul_one]
  have hFj : F (j x) = g x := by
    change f 1 * g x = g x
    rw [map_one, one_mul]
  have he := congrArg F hn
  rw [map_pow, map_sub, hFi, hFj, map_zero] at he
  rw [pow_succ, he, zero_mul]

private lemma remove_exponent {K E : Type} [Field K] [Field E] [Algebra K E]
    [CharZero E] (x : E) (n : ℕ)
    (h : ∀ (A : Type) [CommRing A] [Algebra K A] (f g : E →ₐ[K] A),
      (f x - g x) ^ (n + 1) = 0) :
    ∀ (A : Type) [CommRing A] [Algebra K A] (f g : E →ₐ[K] A),
      f x = g x := by
  induction n with
  | zero =>
    intro A _ _ f g
    have he := h A f g
    simpa only [zero_add, pow_one, sub_eq_zero] using he
  | succ n ih =>
    refine ih ?_
    intro A _ _ f g
    let _ : Algebra E A := g.toRingHom.toAlgebra
    let _ : IsScalarTower K E A :=
      IsScalarTower.of_algebraMap_eq fun y => (g.commutes y).symm
    apply tensor_power_step E (f x - g x) n (h A f g)
    intro B _ _ l r
    let _ : Algebra K B :=
      ((algebraMap E B).comp (algebraMap K E)).toAlgebra
    let _ : IsScalarTower K E B :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hl : l (g x) = algebraMap E B x := l.commutes x
    have hr : r (g x) = algebraMap E B x := r.commutes x
    have he : l (f x - g x) - r (f x - g x) = l (f x) - r (f x) := by
      rw [map_sub, map_sub, hl, hr]
      ring
    rw [he]
    exact h B ((l.restrictScalars K).comp f) ((r.restrictScalars K).comp f)

/-- If all pairs of embeddings into fields agree on one element in characteristic
zero, the element lies in the ground field. -/
theorem descend {K E : Type} [Field K] [Field E] [Algebra K E] [CharZero K]
    (x : E)
    (h : ∀ (L : Type) [Field L] [Algebra K L] (f g : E →ₐ[K] L), f x = g x) :
    ∃ y : K, algebraMap K E y = x := by
  have : CharZero E := by
    constructor
    intro m n hmn
    apply (Nat.cast_injective (R := K))
    apply (algebraMap K E).injective
    simpa only [map_natCast] using hmn
  obtain ⟨n, hn⟩ := uniform_exponent x h
  let i : E →ₐ[K] E ⊗[K] E := Algebra.TensorProduct.includeLeft
  let j : E →ₐ[K] E ⊗[K] E := Algebra.TensorProduct.includeRight
  have he := remove_exponent (K := K) x n hn _ i j
  change x ⊗ₜ[K] (1 : E) = (1 : E) ⊗ₜ[K] x at he
  obtain ⟨φ, T, hφ, hT⟩ := contraction K (1 : E) one_ne_zero
  refine ⟨φ x, ?_⟩
  have ht := congrArg T he
  rw [hT, hT, hφ, one_smul, Algebra.smul_def, mul_one] at ht
  exact ht

end Billiards.FieldDescent
