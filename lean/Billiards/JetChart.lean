-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetTests
public import Billiards.JetScaled
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

/-! The expansions and evaluation maps are separated from the
consequences of taking square roots. -/

structure Chart (K R E : Type) [Field K] [CommRing R] [CommRing E] where
  σ : K →+* R
  ι : R →+* E
  inj : Function.Injective ι
  x : R
  z : R
  v : R →+* K
  w : R →+* K
  vfix : ∀ t, v (σ t) = t
  wfix : ∀ t, w (σ t) = t
  vx : v x = 0
  vz : v z ≠ 0
  wx : w x ≠ 0
  wz : w z = 0
  curve : R →+* PowerSeries K
  faithful : Function.Injective curve
  simple : (curve (x*z)).order = 1
  L : ℕ → E
  nonzero : IsUnit (L 0)
  distance : L 0 ^ 2 = ι (x*z)
  u : ℕ → K
  t : ℕ → K
  hu : u 1 ≠ 0
  ht : t 1 ≠ 0
  c : ℕ → K
  hc : c 1 = 0
  squared : ∀ n ∈ Icc 1 5,
    squares L n = ι (σ (t n)*x + σ (u n)*z + σ (c n))

namespace Chart
variable {K R E : Type} [Field K] [CharZero K] [CommRing R] [CommRing E] [IsDomain E]
    (G : Chart K R E)

def H (n : ℕ) := G.σ (G.t n)*G.x + G.σ (G.u n)*G.z + G.σ (G.c n)
def P (n : ℕ) := (↑(G.nonzero.unit⁻¹) : E) * G.L n

theorem length (n : ℕ) : G.L 0 * G.P n = G.L n := by
  unfold P
  have h : G.L 0 * (↑(G.nonzero.unit⁻¹) : E) = 1 := G.nonzero.unit.mul_inv
  rw [← mul_assoc,h,one_mul]

theorem norm : G.P 0 = 1 := by
  apply G.nonzero.mul_left_cancel
  rw [G.length,mul_one]

theorem coeff {n : ℕ} (hn : n ∈ Icc 1 5) :
    G.ι (G.x * G.z) * squares G.P n = G.ι (G.H n) := by
  rw [← G.distance,show G.ι (G.H n) = _ from (G.squared n hn).symm,squares,squares,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← G.length i,← G.length (n-i)]
  ring

theorem diffs : G.v (G.x*G.z) = 0 ∧ G.w (G.x*G.z) = 0 ∧
    G.v (G.H 1) ≠ 0 ∧ G.w (G.H 1) ≠ 0 := by
  simp only [H,map_mul,map_add,G.vx,G.wz,G.hc,G.vfix,G.wfix,
    zero_mul,mul_zero,zero_add,add_zero,ne_eq]
  exact ⟨trivial,trivial,mul_ne_zero G.hu G.vz,mul_ne_zero G.ht G.wx⟩

theorem data :
    ∃ D : Data K R E, D.σ = G.σ ∧ D.ι = G.ι ∧ D.x = G.x ∧ D.z = G.z ∧
      D.root = G.L 0 ∧ D.P = G.P ∧ D.SquaredAffine := by
  obtain ⟨Q,hQ⟩ := scaled_exists G.σ G.ι (G.x*G.z) G.P G.norm G.H
    (fun _ h => G.coeff h)
  have h0 : Q 0 = 1 := G.inj (by rw [hQ 0 (by decide),G.norm,pow_zero,one_mul,map_one])
  have he (n) (h : n ∈ Icc 1 5) := scaled_eq G.ι G.inj (G.x*G.z) G.P Q G.H hQ (fun _ hh => G.coeff hh) h
  obtain ⟨hv,hw,hv',hw'⟩ := G.diffs
  have hvq := leading_at G.v _ Q G.H h0 hv hv' he
  have hwq := leading_at G.w _ Q G.H h0 hw hw' he
  have hd : G.ι (G.x*G.z) ≠ 0 := by
    rw [← G.distance]
    exact pow_ne_zero _ G.nonzero.ne_zero
  let D : Data K R E := ⟨G.σ,G.ι,G.inj,G.x,G.z,G.x*G.z,hd,G.L 0,G.distance,G.v,G.w,
    G.vfix,G.wfix,G.vx.trans_ne G.wx.symm,G.wz.trans_ne G.vz.symm,hv,hw,
    G.curve,G.faithful,G.simple,G.P,G.norm,Q,hQ,hvq.1,hwq.1,hvq.2⟩
  refine ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j hj hj'
  refine ⟨G.H j,⟨G.t j,G.u j,G.c j,rfl⟩,?_⟩
  change (∑ i ∈ range (j+1), G.L 0^2 * G.P i * G.P (j-i)) = G.ι (G.H j)
  simp only [mul_assoc,← mul_sum]
  rw [G.distance]
  exact G.coeff (mem_Icc.mpr ⟨hj,by omega⟩)

end Chart

end Billiards.Jet
