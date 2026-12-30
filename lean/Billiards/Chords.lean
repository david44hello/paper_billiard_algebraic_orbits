-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.ChordDefs
public import Billiards.AnalyticRoot
@[expose] public section

noncomputable section
namespace Billiards.Chords
open Filter Set Topology
variable {I J : ParamInterval} {g : Phase.Curve} {m n : ℕ}
namespace ArcPair
def reverse (A : ArcPair I J) : ArcPair J I where
  curve := A.curve
  left := A.right
  right := A.left
  disjoint := A.disjoint.symm


theorem D_reverse (A : ArcPair I J) :
    A.reverse.D = fun z => A.D z.swap := by
  funext z
  exact dist_comm _ _

theorem D_pos (A : ArcPair I J) {z : Params} (hz : z ∈ rectangle I J) :
    0 < A.D z := by
  apply dist_pos.mpr
  intro he
  exact Set.disjoint_left.mp A.disjoint
    ⟨z.1, hz.1, rfl⟩ ⟨z.2, hz.2, he.symm⟩

theorem D_eq_sqrt (A : ArcPair I J) :
    A.D = fun z => Real.sqrt (A.squared z) := by
  funext z
  simp only [D, squared, dist_eq_norm, Complex.norm_def,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two]

end ArcPair

/-! ## Regularity of the actual position and length functions -/

theorem Arc.coordinates (P : Arc g I) {t : ℝ} (ht : t ∈ I.carrier) :
    AnalyticAt ℝ (fun s => (P.pos s).re) t ∧
    AnalyticAt ℝ (fun s => (P.pos s).im) t :=
  ⟨(g.xa (P.lift t)).comp (f := P.lift) (P.analytic t ht),
   (g.ya (P.lift t)).comp (f := P.lift) (P.analytic t ht)⟩


theorem ArcPair.analytic_D (A : ArcPair I J) :
    AnalyticOnNhd ℝ A.D (rectangle I J) := by
  intro z hz
  obtain ⟨hx, hy⟩ := A.left.coordinates hz.1
  obtain ⟨hu, hv⟩ := A.right.coordinates hz.2
  have hf : AnalyticAt ℝ (@Prod.fst ℝ ℝ) z := analyticAt_fst
  have hs : AnalyticAt ℝ (@Prod.snd ℝ ℝ) z := analyticAt_snd
  have hX := (hx.comp (f := @Prod.fst ℝ ℝ) hf).sub
    (hu.comp (f := @Prod.snd ℝ ℝ) hs)
  have hY := (hy.comp (f := @Prod.fst ℝ ℝ) hf).sub
    (hv.comp (f := @Prod.snd ℝ ℝ) hs)
  have hq : AnalyticAt ℝ A.squared z := (hX.pow 2).add (hY.pow 2)
  have hp := A.D_pos hz
  rw [A.D_eq_sqrt] at hp ⊢
  have hroot : AnalyticAt ℝ Real.sqrt (A.squared z) :=
    AnalyticRoot.analytic_root (f := id) (x := A.squared z)
      analyticAt_id (Real.sqrt_pos.mp hp)
  exact hroot.comp (f := A.squared) hq


theorem bilinear_neg_neg (u v : ℂ × ℂ) :
    bilinear (-u) (-v) = bilinear u v := by
  change (-u.1) * (-v.1) + (-u.2) * (-v.2) =
    u.1 * v.1 + u.2 * v.2
  rw [neg_mul_neg, neg_mul_neg]

theorem separationCoeff_swap (P : PositionJet m) (Q : PositionJet n)
    (i : Fin (m+1)) (j : Fin (n+1)) :
    separationCoeff P Q i j = separationCoeff Q P j i := by
  have hd (r : Fin (m+1)) (s : Fin (n+1)) :
      differenceCoeff P Q r s = -differenceCoeff Q P s r := by
    unfold differenceCoeff
    rw [neg_sub]
  unfold separationCoeff
  simp only [hd, bilinear_neg_neg]
  rw [Finset.sum_comm]

theorem squareCoeff_swap (T : Coefficients m n)
    (i : Fin (m+1)) (j : Fin (n+1)) :
    squareCoeff (m := n) (n := m) (fun s r => T r s) j i =
      squareCoeff T i j := by
  unfold squareCoeff
  rw [Finset.sum_comm]

theorem IsLengthJet.transpose {P : PositionJet m} {Q : PositionJet n}
    {T : Coefficients m n} (h : IsLengthJet P Q T) :
    IsLengthJet Q P (fun j i => T i j) := by
  refine ⟨h.1, ?_⟩
  intro j i
  rw [squareCoeff_swap T i j, h.2 i j, separationCoeff_swap P Q i j]

theorem Determines.transpose {d : ℝ} {v : Grid m n → ℂ}
    (h : Determines d v) :
    Determines d (fun k : Grid n m => v k.swap) := by
  intro P Q T hT hm
  apply h Q P (fun i j => T j i) hT.transpose
  intro k
  have hk := hm k.swap
  unfold rawMixed at hk ⊢
  rw [mul_comm (Nat.factorial (k.1.val + 1) : ℂ)
    (Nat.factorial (k.2.val + 1) : ℂ)]
  exact hk

/-! ## Transposition of a fixed rational expression -/

/-- Reversing the parametrized pair exchanges the derivative orders
as well as the evaluation point. -/
theorem ArcPair.ab_reverse (A : ArcPair I J) (m n : ℕ)
    (z : Params) (k : Grid m n) :
    A.reverse.ab m n z k = A.ba n m z.swap k.swap := by
  unfold ArcPair.ab ArcPair.ba
  rw [A.D_reverse] <;> rfl

/-- Rename every variable of the polynomial by exchanging its indices.
The complex coefficients are unchanged. -/
def transposePolynomial (p : JetPolynomial m n) : JetPolynomial n m :=
  MvPolynomial.rename (fun k : Grid m n => k.swap) p

theorem eval_transposePolynomial (v : Grid n m → ℂ)
    (p : JetPolynomial m n) :
    MvPolynomial.eval v (transposePolynomial p) =
      MvPolynomial.eval (fun k : Grid m n => v k.swap) p := by
  unfold transposePolynomial
  induction p using MvPolynomial.induction_on <;> simp_all [Function.comp_def]

theorem eval_reverse (A : ArcPair I J) (p : JetPolynomial m n)
    (z : Params) :
    MvPolynomial.eval (A.ba n m z) (transposePolynomial p) =
      MvPolynomial.eval (A.reverse.ab m n z.swap) p := by
  rw [eval_transposePolynomial]
  have he : (fun k : Grid m n => A.ba n m z k.swap) =
      A.reverse.ab m n z.swap := by
    funext k
    exact (A.ab_reverse m n z.swap k).symm
  rw [he]

theorem continuous_exchange : Continuous (Prod.swap : Params → Params) :=
  continuous_snd.prodMk continuous_fst

/-- A concrete numerator and denominator for the reversed pair give
a concrete numerator and denominator for the transposed rectangle of
the original pair. Nonvanishing as a germ is transported in both
directions by the continuous involution on the parameter plane. -/
theorem transpose_expression (A : ArcPair I J) (p q : JetPolynomial m n)
    (h : Represents (rectangle J I) A.reverse.D (A.reverse.ab m n) p q) :
    Represents (rectangle I J) A.D (A.ba n m)
      (transposePolynomial p) (transposePolynomial q) := by
  intro z hz
  obtain ⟨hn, he⟩ := h z.swap ⟨hz.2, hz.1⟩
  constructor
  · intro hzero
    apply hn
    have ht : Tendsto (Prod.swap : Params → Params) (𝓝 z.swap) (𝓝 z) :=
      continuous_exchange.tendsto z.swap
    filter_upwards [ht.eventually hzero] with w hw
    rw [eval_reverse] at hw
    exact hw
  · filter_upwards [(continuous_exchange.tendsto z).eventually he] with w hw
    rw [eval_reverse, eval_reverse]
    rw [A.D_reverse] at hw
    exact hw

theorem transpose_rational (A : ArcPair I J)
    (h : RationalOn (rectangle J I) A.reverse.D (A.reverse.ab m n)) :
    RationalOn (rectangle I J) A.D (A.ba n m) := by
  obtain ⟨p, q, hpq⟩ := h
  exact ⟨transposePolynomial p, transposePolynomial q,
    transpose_expression A p q hpq⟩

/-! ## Transposition and intersection of the open dense sets -/

theorem Generically.and {S : Set Params} {p q : Params → Prop}
    (hp : Generically S p) (hq : Generically S q) :
    Generically S (fun z => p z ∧ q z) := by
  obtain ⟨U, hoU, hsU, hdU, hu⟩ := hp
  obtain ⟨V, hoV, hsV, hdV, hv⟩ := hq
  refine ⟨U ∩ V, hoU.inter hoV, fun _ h => hsU h.1, ?_,
    fun z hz => ⟨hu z hz.1, hv z hz.2⟩⟩
  intro z hz
  rw [mem_closure_iff]
  intro W hoW hzW
  obtain ⟨x, hxW, hxU⟩ := mem_closure_iff.mp (hdU hz) W hoW hzW
  obtain ⟨y, ⟨hyW, hyU⟩, hyV⟩ :=
    mem_closure_iff.mp (hdV (hsU hxU)) (W ∩ U)
      (hoW.inter hoU) ⟨hxW, hxU⟩
  exact ⟨y, hyW, hyU, hyV⟩

theorem transpose_numerical (A : ArcPair I J)
    (h : Generically (rectangle J I) (fun z =>
      Determines (A.reverse.D z) (A.reverse.ab m n z))) :
    Generically (rectangle I J) (fun z =>
      Determines (A.D z) (A.ba n m z)) := by
  obtain ⟨U, ho, hs, hd, hu⟩ := h
  refine ⟨Prod.swap ⁻¹' U, ho.preimage continuous_exchange, ?_, ?_, ?_⟩
  · intro z hz
    have hmem : z.swap ∈ U := hz
    have hrect := hs hmem
    exact ⟨hrect.2, hrect.1⟩
  · intro z hz
    rw [mem_closure_iff]
    intro W hoW hzW
    have hrect : z.swap ∈ rectangle J I := ⟨hz.2, hz.1⟩
    obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.mp (hd hrect)
      (Prod.swap ⁻¹' W) (hoW.preimage continuous_exchange) hzW
    exact ⟨y.swap, hyW, hyU⟩
  · intro z hz
    have hdet := (hu z.swap hz).transpose
    have he : (fun k : Grid n m => A.reverse.ab m n z.swap k.swap) =
        A.ba n m z := by
      funext k
      exact A.ab_reverse m n z.swap k.swap
    rw [he, A.D_reverse] at hdet
    exact hdet

/-- The full open target reduces to the first rectangle for arbitrary
ordered pairs. Its universal quantifier permits application to the
reversed arcs. The intersection argument supplies a common open dense
set for the two independent numerical assertions. -/
theorem theorem_21_1_iff_first_rectangle :
    Theorem_21_1 ↔
      ∀ (I J : ParamInterval) (A : ArcPair I J), ¬ IsCircle A.curve →
        RationalOn (rectangle I J) A.D (A.ab 5 22) ∧
        Generically (rectangle I J) (fun z =>
          Determines (A.D z) (A.ab 5 22 z)) := by
  constructor
  · intro h I J A hc
    obtain ⟨hr, _, hg⟩ := h I J A hc
    obtain ⟨U, ho, hs, hd, hu⟩ := hg
    exact ⟨hr, U, ho, hs, hd, fun z hz => (hu z hz).1⟩
  · intro h I J A hc
    obtain ⟨hr, hg⟩ := h I J A hc
    obtain ⟨hr', hg'⟩ := h J I A.reverse hc
    exact ⟨hr, transpose_rational A hr',
      hg.and (transpose_numerical A hg')⟩

end Billiards.Chords
