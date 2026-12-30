-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetAffine
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

variable {R E K : Type} [CommRing R] [IsDomain R] [CommRing E] [IsDomain E] [Field K]

def Affine (σ : K →+* R) (x z C : R) :=
  ∃ a b c : K, C = σ a * x + σ b * z + σ c

/-- Evaluating at the two different points above the isotropic
coordinates leaves at most one independent affine form. -/
theorem proportional (σ : K →+* R) (v w : R →+* K)
    (hv : ∀ t, v (σ t) = t) (hw : ∀ t, w (σ t) = t)
    (x z C D : R) (hx : v x ≠ w x) (hz : w z ≠ v z)
    (hc : Affine σ x z C) (hd : Affine σ x z D)
    (hn : C ≠ 0)
    (hvc : v C = 0) (hwc : w C = 0) (hvd : v D = 0) (hwd : w D = 0) :
    ∃ t : K, D = σ t * C := by
  obtain ⟨a,b,c,rfl⟩ := hc
  obtain ⟨l,m,n,rfl⟩ := hd
  simp only [map_mul,map_add,hv,hw] at hvc hwc hvd hwd
  have ha : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra! h
    exact hn (by simp [h.1,h.2.1,h.2.2])
  obtain ⟨t,rfl,rfl,rfl⟩ := JetAffine.one_dimension (v x) (w z) (w x) (v z)
    hx hz a b c l m n hvc hwc hvd hwd ha
  refine ⟨t,?_⟩
  simp only [map_mul]
  ring

theorem vanish_at {v : R →+* K} {d A B C D : R} {n : ℕ}
    (hd : v d = 0) (hb : v B ≠ 0) (hn : 0 < n)
    (h : C * B = D * A * d^n) : v C = 0 := by
  have he := congrArg v h
  rw [map_mul,map_mul,map_pow,hd,zero_pow hn.ne',mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hb

/-- The last three pivot rows contradict the survival of a nonzero
first affine form. The B terms are scaled by their respective powers of Δ. -/
theorem impossible (σ : K →+* R) (v w : R →+* K)
    (hv : ∀ t, v (σ t) = t) (hw : ∀ t, w (σ t) = t)
    (x z d F G H U V W : R) (hx : v x ≠ w x) (hz : w z ≠ v z)
    (hF : Affine σ x z F) (hG : Affine σ x z G) (hn : F ≠ 0)
    (hd : v d = 0) (he : w d = 0)
    (hvV : v V ≠ 0) (hwV : w V ≠ 0) (hvW : v W ≠ 0) (hwW : w W ≠ 0)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h1 : F * V = G * U * d^a)
    (h2 : F * W = H * U * d^(a+b)) : False := by
  have h3 : G * W = H * V * d^b := by
    apply mul_left_cancel₀ hn
    rw [pow_add] at h2
    linear_combination G*h2 - H*d^b*h1
  obtain ⟨t,hg⟩ := proportional σ v w hv hw x z F G hx hz hF hG hn
    (vanish_at hd hvV ha h1) (vanish_at he hwV ha h1)
    (vanish_at hd hvW hb h3) (vanish_at he hwW hb h3)
  have heq : V = σ t * U * d^a := by
    apply mul_left_cancel₀ hn
    rw [hg] at h1
    linear_combination h1
  apply hvV
  rw [heq,map_mul,map_pow,hd,zero_pow ha.ne',mul_zero]

/-- Clear denominators in a full-series proportionality identity. -/
theorem scale_pair (ι : R →+* E) (hin : Function.Injective ι)
    (d C D U V : R) (u v : E) (i j : ℕ) (hij : i ≤ j)
    (hu : ι U = (ι d)^i * u) (hv : ι V = (ι d)^j * v)
    (he : ι C * v = ι D * u) : C * V = D * U * d^(j-i) := by
  apply hin
  simp only [map_mul,map_pow,hu,hv]
  rw [show (ι d)^j = (ι d)^i*(ι d)^(j-i) by rw [← pow_add,Nat.add_sub_of_le hij]]
  linear_combination (ι d)^i*(ι d)^(j-i)*he

end Billiards.Jet
