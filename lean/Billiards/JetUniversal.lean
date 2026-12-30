-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetLengthField
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open PowerSeries

variable {F K L M B : Type} [Field F] [CharZero F] [Field K] [CharZero K]
    [Field L] [Field M] [Field B] [Algebra B M]

namespace Length

def Unique (d : Length F) (j : F →+* K) : Prop :=
  ∀ (T A Z : ℕ → PowerSeries K) (a b : ℕ → K),
    a 0 = 0 → b 0 = 0 →
    (∀ i ∈ Icc 1 5, A i = C (a i)) → (∀ i ∈ Icc 1 5, Z i = C (b i)) →
    coeff 0 (T 0) ≠ 0 →
    (∀ i ∈ Icc 1 5, ∀ n < 23, coeff n (squares T i) = coeff n (coefficients A Z i)) →
    (∀ i ∈ Icc 1 5, ∀ n ∈ Icc 1 22,
      coeff n (T i) = j (d.sample i n) / (i.factorial : K) / (n.factorial : K)) →
    coeff 0 (T 0) = j d.l

variable (d : Length F) (j : F →+* K)

theorem lift_down [CharZero L] (u : K →+* L) (hu : d.Unique (u.comp j)) : d.Unique j := by
  intro T A Z a b ha hb hx hz ht hs hm
  let f := PowerSeries.map u
  have hc (x : PowerSeries K) (n) : coeff n (f x) = u (coeff n x) := by
    exact coeff_map _ _ _
  have H : coeff 0 (f (T 0)) = (u.comp j) d.l := by
    refine hu (f ∘ T) (f ∘ A) (f ∘ Z) (u ∘ a) (u ∘ b) (by simp [ha]) (by simp [hb]) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp [hx i hi,f]
    · intro i hi
      simp [hz i hi,f]
    · rw [Function.comp_apply,hc]
      exact fun he => ht (u.injective (he.trans (map_zero _).symm))
    · intro i hi n hn
      have hh := congrArg u (hs i hi n hn)
      rw [← hc,← hc] at hh
      simpa only [squares,coefficients,Function.comp_apply,map_sum,map_mul] using hh
    · intro i hi n hn
      simp only [Function.comp_apply,hc,hm i hi n hn,map_div₀,map_natCast,RingHom.comp_apply]
  rw [hc] at H
  exact u.injective H

theorem unique_fiber [CharZero M] [Algebra B K] (H : Fiber B M K)
    (e : M →+* F) (s : F) (hs : s ≠ 0)
    (he : ∀ z, d.Δ (e z) = s * e (H.D z))
    (hj : ∀ t : B, j (e (algebraMap B M t)) = algebraMap B K t)
    (hx : e H.x = d.x) (hz : e H.z = d.z)
    (ha : j d.a = H.a) (hb : j d.b = H.b) : d.Unique j := by
  obtain ⟨φ,hφ⟩ := taylor_exists d.Δ j
  have hp := constant_expansion d.Δ j φ hφ (d.pureA 0)
  have hq := constant_expansion d.Δ j φ hφ (d.pureB 0)
  change φ d.a = C (j d.a) at hp
  change φ d.b = C (j d.b) at hq
  rw [ha] at hp
  rw [hb] at hq
  let u := d.shift j d.a
  let t := d.shift j d.b
  let c (n : ℕ) := ∑ i ∈ range (n+1), u i * t (n-i)
  have hu : u 0 = 0 := by simp [u,shift]
  have ht : t 0 = 0 := by simp [t,shift]
  have hv : c 1 = 0 := by simp [c,sum_range_succ,hu,ht]
  have hL : ∀ n ≤ 5, d.row φ d.l n ∈ φ.range := fun n _ => ⟨_,rfl⟩
  have hn : coeff 0 (d.row φ d.l 0) ≠ 0 := by
    rw [d.row_initial j φ hφ]
    exact fun hh => d.hn (j.injective (hh.trans (map_zero _).symm))
  have hd : d.row φ d.l 0 ^ 2 = (φ (e H.x)-C H.a)*(φ (e H.z)-C H.b) := by
    rw [hx,hz,← hp,← hq,row_zero,sq,← map_mul,← map_sub,← map_sub,← map_mul,d.distance]
  have hQ (n : ℕ) (hn : n ∈ Icc 1 5) : squares (d.row φ d.l) n =
      C (t n)*(φ (e H.x)-C H.a) + C (u n)*(φ (e H.z)-C H.b) + C (c n) := by
    rw [row_square,coefficients,hx,hz,← hp,← hq]
    rw [JetRange.affine C _ _ u t hu ht
      (fun i hi => d.row_shift j φ hφ d.fixedX d.pureA i (Nat.ne_of_gt (mem_Icc.mp hi).1))
      (fun i hi => d.row_shift j φ hφ d.fixedZ d.pureB i (Nat.ne_of_gt (mem_Icc.mp hi).1)) n hn,
      row_zero,row_zero,map_sub,map_sub]
  intro T A Z a b ha0 hb0 ha' hb' ht0 hsq hm
  rw [← d.row_initial j φ hφ]
  apply H.compare d.Δ e j s hs he hj φ hφ ⟨_,hp⟩ ⟨_,hq⟩ (d.row φ d.l) hL hn hd
    u t c (d.first_shift j d.a d.da) (d.first_shift j d.b d.db) hv hQ
    T A Z a b ha0 hb0 ha' hb' ht0 hsq
  exact fun i hi n hn => (hm i hi n hn).trans (d.row_coeff j φ hφ i n).symm

end Length

end Billiards.Jet
