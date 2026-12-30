-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetArrays
public import Billiards.JetEvaluate
public import Billiards.JetTransfer
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Filter Set Topology Chords PowerSeries
namespace Generic
variable {I J : ParamInterval} (G : Generic I J)
  (A : ArcPair I J)

theorem compare_all (hg : ¬IsCircle A.curve)
    (P : Params → PositionJet 5) (Q : Params → PositionJet 22) (T : Params → Coefficients 5 22)
    (ht : ∀ᶠ z in G.U.toFilter, IsLengthJet (P z) (Q z) (T z))
    (hm : ∀ᶠ z in G.U.toFilter, ∀ k, rawMixed (T z) k = A.ab 5 22 z k) :
    ∀ᶠ z in G.U.toFilter, T z 0 0 = (A.D z : ℂ) := by
  let L z := array (T z)
  let X z := plus (P z) (Q z)
  let Y z := minus (P z) (Q z)
  let a (i : ℕ) := if i = 0 then 0 else G.read (fun z => X z i 0)
  let b (i : ℕ) := if i = 0 then 0 else G.read (fun z => Y z i 0)
  have ha (i) (hi : i ∈ Finset.Icc 1 5) : G.series X i = C (a i) := by
    have h := (Finset.mem_Icc.mp hi).1
    rw [show a i = _ from ite_eq_right (show i ≠ 0 by omega)]
    exact G.pure_series X (fun z i n hu hv => (axes (P z) (Q z) i n hu hv).1) i h
  have hb (i) (hi : i ∈ Finset.Icc 1 5) : G.series Y i = C (b i) := by
    have h := (Finset.mem_Icc.mp hi).1
    rw [show b i = _ from ite_eq_right (show i ≠ 0 by omega)]
    exact G.pure_series Y (fun z i n hu hv => (axes (P z) (Q z) i n hu hv).2) i h
  have hn : PowerSeries.coeff 0 (G.series L 0) ≠ 0 := by
    rw [G.read_series]
    intro hz
    have he := (G.read_eq _ 0).mp (hz.trans (map_zero G.read).symm)
    obtain ⟨z,hz',h0⟩ := (ht.and he).exists
    exact hz'.1 h0
  have hc (i) (hi : i ∈ Finset.Icc 1 5) (n) (hn : n < 23) :
      PowerSeries.coeff n (squares (G.series L) i) = PowerSeries.coeff n (coefficients (G.series X) (G.series Y) i) := by
    change PowerSeries.coeff n (coefficients (G.series L) (G.series L) i) = _
    rw [G.product_series,G.product_series]
    apply (G.read_eq _ _).mpr
    filter_upwards [ht] with z hz
    exact array_eq hz i n (Finset.mem_Icc.mp hi).2 (by omega)
  have hd (i) (hi : i ∈ Finset.Icc 1 5) (n) (hn : n ∈ Finset.Icc 1 22) :
      PowerSeries.coeff n (G.series L i) = G.embed ((G.length A).sample i n) /
        (i.factorial : G.K) / (n.factorial : G.K) := by
    let k : Grid 5 22 := (⟨i-1,by have := Finset.mem_Icc.mp hi; omega⟩,
      ⟨n-1,by have := Finset.mem_Icc.mp hn; omega⟩)
    have h1 : k.1.val+1 = i := Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1
    have h2 : k.2.val+1 = n := Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1
    have h3 : k.1.succ = JetGrid.trim 5 i := Fin.ext (h1.trans (min_eq_left (Finset.mem_Icc.mp hi).2).symm)
    have h4 : k.2.succ = JetGrid.trim 22 n := Fin.ext (h2.trans (min_eq_left (Finset.mem_Icc.mp hn).2).symm)
    have hraw : (i.factorial:G.K) * (n.factorial:G.K) * G.read (fun z => L z i n) =
        G.embed ((G.length A).grid k) := by
      rw [G.read_grid,← map_natCast G.read i.factorial,← map_natCast G.read n.factorial,
        ← map_mul,← map_mul]
      apply (G.read_eq _ _).mpr
      filter_upwards [hm] with z hz
      have hz' := hz k
      rw [rawMixed,h1,h2,h3,h4] at hz'
      simpa only [Pi.mul_apply,Pi.natCast_apply] using! hz'
    rw [Length.grid,h1,h2] at hraw
    rw [G.read_series,← hraw]
    field_simp
  have hh := G.unique A hg G.embed (G.series L) (G.series X) (G.series Y) a b
    (by simp [a]) (by simp [b]) ha hb hn hc hd
  rw [G.read_series,G.read_len] at hh
  exact (G.read_eq _ _).mp hh

theorem numeric (hg : ¬ IsCircle A.curve) :
    Generically (rectangle I J) (fun z => Determines (A.D z) (A.ab 5 22 z)) := by
  classical
  by_contra hn
  obtain ⟨U,hbad,hd⟩ := JetBadPoint.failure _ (open_rect I J)
    (fun z => Determines (A.D z) (A.ab 5 22 z)) hn
  let H : Generic I J := ⟨U,hd⟩
  have witness (z : Params) : ∃ (P : PositionJet 5) (Q : PositionJet 22) (T : Coefficients 5 22), ¬Determines (A.D z) (A.ab 5 22 z) →
      IsLengthJet P Q T ∧ (∀ k, rawMixed T k = A.ab 5 22 z k) ∧ T 0 0 ≠ (A.D z : ℂ) := by
    by_cases hp : Determines (A.D z) (A.ab 5 22 z)
    · exact ⟨0,0,0,fun h => False.elim (h hp)⟩
    unfold Determines at hp
    push Not at hp
    obtain ⟨P,Q,T,h1,h2,h3⟩ := hp
    exact ⟨P,Q,T,fun _ => ⟨h1,h2,h3⟩⟩
  choose P Q T h using witness
  have he := H.compare_all A hg P Q T
    (hbad.mono fun z hz => (h z hz.2).1) (hbad.mono fun z hz => (h z hz.2).2.1)
  obtain ⟨z,hz,heq⟩ := (hbad.and he).exists
  exact (h z hz.2).2.2 heq

end Generic

/-- Theorem 21.1. Take two disjoint open arcs of a noncircular strictly
convex regular real analytic closed plane oval. Both parametrizations
are regular and analytic on nonempty open intervals. Each mixed
derivative rectangle (5 × 22 or 22 × 5) gives a rational expression
for chord length as a germ. Each determines the length on a common
open dense set against all complex planar jets satisfying the square
equations through those orders in the complex bilinear product without
conjugation, with nonzero base length. -/
theorem theorem_21_1 : Theorem_21_1 := by
  apply theorem_21_1_iff_first_rectangle.mpr
  intro I J A hg
  obtain ⟨G⟩ := Generic.exists_generic I J
  exact ⟨G.rational A hg,Generic.numeric A hg⟩

end Billiards.Jet
