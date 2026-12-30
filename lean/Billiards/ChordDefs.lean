-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Defs
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.Chords

open Filter Set
open scoped Topology

abbrev Params := ℝ × ℝ

/-- A nonempty connected open parameter interval, possibly unbounded. -/
structure ParamInterval where
  carrier : Set ℝ
  isOpen : IsOpen carrier
  connected : IsConnected carrier

def rectangle (I J : ParamInterval) : Set Params :=
  I.carrier ×ˢ J.carrier

def boundaryPoint (b : Phase.Curve) (s : ℝ) : ℂ :=
  ⟨b.x s, b.y s⟩

/-- The entire closed oval in the periodic coordinate. -/
def ovalImage (b : Phase.Curve) : Set ℂ :=
  Set.range (boundaryPoint b)

def IsCircle (b : Phase.Curve) : Prop :=
  ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧
    ovalImage b = {p : ℂ | dist p c = R}

/-- Each arc is lifted to the real parameter line of the oval. The lift
is analytic with nonzero derivative throughout its own interval. -/
structure Arc (g : Phase.Curve) (I : ParamInterval) where
  lift : ℝ → ℝ
  analytic : AnalyticOnNhd ℝ lift I.carrier
  regular : ∀ t ∈ I.carrier, deriv lift t ≠ 0

variable {I J : ParamInterval} {g : Phase.Curve}

def Arc.pos (P : Arc g I) (t : ℝ) : ℂ :=
  boundaryPoint g (P.lift t)

/-- The two parameter intervals are independent. Disjointness concerns
the images in the plane, including the identifications of angle lifts. -/
structure ArcPair (I J : ParamInterval) where
  curve : Phase.Curve
  left : Arc curve I
  right : Arc curve J
  disjoint : Disjoint (left.pos '' I.carrier) (right.pos '' J.carrier)


namespace ArcPair
/-- The positive real distance on the parameter rectangle. -/
def D (A : ArcPair I J) (z : Params) : ℝ :=
  dist (A.left.pos z.1) (A.right.pos z.2)

def squared (A : ArcPair I J) (z : Params) : ℝ :=
  ((A.left.pos z.1).re - (A.right.pos z.2).re)^2 +
  ((A.left.pos z.1).im - (A.right.pos z.2).im)^2


end ArcPair
/-! ## Mixed derivatives and rational expressions -/

/-- Differentiate in the second variable and then in the first. -/
def mixedAB (f : Params → ℝ) (i j : ℕ) (z : Params) : ℝ :=
  iteratedDeriv i
    (fun a => iteratedDeriv j (fun b => f (a,b)) z.2) z.1

/-- Differentiate in the first variable and then in the second.
This is the convention used for the transposed rectangle. The two
orders describe the same mixed partials of an analytic function.
The endpoint exchange below uses the displayed orders directly and
does not require a formal interchange theorem for higher derivatives. -/
def mixedBA (f : Params → ℝ) (i j : ℕ) (z : Params) : ℝ :=
  iteratedDeriv j
    (fun b => iteratedDeriv i (fun a => f (a,b)) z.1) z.2


/-- The index `(i,j)` records derivative orders `(i+1,j+1)`.
In particular, neither axis nor the length itself is supplied as data. -/
abbrev Grid (m n : ℕ) := Fin m × Fin n

abbrev JetPolynomial (m n : ℕ) := MvPolynomial (Grid m n) ℂ

def sample (m n : ℕ) (F : ℕ → ℕ → Params → ℝ)
    (z : Params) (k : Grid m n) : ℂ :=
  ↑(F (k.1.val + 1) (k.2.val + 1) z)

def ArcPair.ab (A : ArcPair I J) (m n : ℕ) :
    Params → Grid m n → ℂ :=
  sample m n (mixedAB A.D)

def ArcPair.ba (A : ArcPair I J) (m n : ℕ) :
    Params → Grid m n → ℂ :=
  sample m n (mixedBA A.D)

variable {m n : ℕ}

/-- A meromorphic germ identity expressed on the real analytic slice.
The denominator must have a nonzero germ after substitution. It may
vanish at the chosen center. The identity is cross multiplied before
taking germs, so evaluation at a pole never involves division by zero.

For the analytic distance and jets of Theorem 21.1, both sides
are real analytic with complex coefficients. -/
def Represents (S : Set Params) (d : Params → ℝ)
    (v : Params → Grid m n → ℂ) (p q : JetPolynomial m n) : Prop :=
  ∀ z ∈ S,
    (¬ (∀ᶠ w in 𝓝 z, MvPolynomial.eval (v w) q = 0)) ∧
    ∀ᶠ w in 𝓝 z,
      MvPolynomial.eval (v w) p =
        (d w : ℂ) * MvPolynomial.eval (v w) q

/-- One pair of polynomials with complex constants for the given arcs.
The expression is uniform in the center of the germ. -/
def RationalOn (S : Set Params) (d : Params → ℝ)
    (v : Params → Grid m n → ℂ) : Prop :=
  ∃ p q : JetPolynomial m n, Represents S d v p q

/-! ## Arbitrary complex competing jets -/

/-- Ordinary Taylor coefficients, including the constant position.
There are two independent complex Cartesian coordinates at each order. -/
abbrev PositionJet (m : ℕ) := Fin (m+1) → ℂ × ℂ

/-- Coefficients modulo `(ξ^(m+1), η^(n+1))`, including both axes. -/
abbrev Coefficients (m n : ℕ) :=
  Fin (m+1) → Fin (n+1) → ℂ

/-- The complex bilinear product, with no conjugation. -/
def bilinear (u v : ℂ × ℂ) : ℂ :=
  u.1 * v.1 + u.2 * v.2

/-- Coefficients of the independent position series `P(ξ) - Q(η)`. -/
def differenceCoeff (P : PositionJet m) (Q : PositionJet n)
    (i : Fin (m+1)) (j : Fin (n+1)) : ℂ × ℂ :=
  (if j = 0 then P i else 0) - (if i = 0 then Q j else 0)

/-- Natural subtraction of coefficient indices. In each convolution
below the subtracted index is at most the target index. -/
def remainderIndex {k : ℕ} (i r : Fin k) : Fin k :=
  ⟨i.val - r.val, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

def squareCoeff (T : Coefficients m n)
    (i : Fin (m+1)) (j : Fin (n+1)) : ℂ :=
  ∑ r ∈ Finset.Iic i, ∑ s ∈ Finset.Iic j,
    T r s * T (remainderIndex i r) (remainderIndex j s)

def separationCoeff (P : PositionJet m) (Q : PositionJet n)
    (i : Fin (m+1)) (j : Fin (n+1)) : ℂ :=
  ∑ r ∈ Finset.Iic i, ∑ s ∈ Finset.Iic j,
    bilinear (differenceCoeff P Q r s)
      (differenceCoeff P Q (remainderIndex i r) (remainderIndex j s))

/-- A candidate square root of the entire truncated squared separation.
Either sign of a nonzero constant root is allowed. There is no condition
on competing velocities, curvature, reality, or common oval membership.
-/
def IsLengthJet (P : PositionJet m) (Q : PositionJet n)
    (T : Coefficients m n) : Prop :=
  T 0 0 ≠ 0 ∧
  ∀ i j, squareCoeff T i j = separationCoeff P Q i j

/-- Convert ordinary Taylor coefficients back to numerical derivatives. -/
def rawMixed (T : Coefficients m n) (k : Grid m n) : ℂ :=
  (Nat.factorial (k.1.val + 1) : ℂ) *
  (Nat.factorial (k.2.val + 1) : ℂ) *
  T k.1.succ k.2.succ

/-- The comparison requires equality of the constant term of every
supplied length series meeting the square equations and mixed data.
It makes no assertion about uniqueness of the other coefficients. -/
def Determines (d : ℝ) (v : Grid m n → ℂ) : Prop :=
  ∀ (P : PositionJet m) (Q : PositionJet n) (T : Coefficients m n),
    IsLengthJet P Q T →
    (∀ k, rawMixed T k = v k) →
    T 0 0 = (d : ℂ)

/-- The rectangle is open in the ambient parameter plane. Thus an open
dense subset relative to it can be given by an ambient open subset
contained in it whose closure contains the whole rectangle. -/
def Generically (S : Set Params) (p : Params → Prop) : Prop :=
  ∃ U : Set Params, IsOpen U ∧ U ⊆ S ∧ S ⊆ closure U ∧
    ∀ z ∈ U, p z


/-- **Theorem 21.1.** Rational recovery of a chord of a noncircular
closed strictly convex regular analytic plane oval with two disjoint
open arcs in regular analytic parameters. The parameter domains are
nonempty open intervals. Recover the length from the `5 × 22` rectangle and from the `22 × 5` rectangle.

The numerical conclusions hold on a common open dense set. Each
rectangle separately suffices against every competing complex planar
jet of the corresponding orders with a nonzero base length satisfying
the complex bilinear square equations without conjugation.
-/
def Theorem_21_1 : Prop :=
  ∀ (I J : ParamInterval) (A : ArcPair I J), ¬ IsCircle A.curve →
    RationalOn (rectangle I J) A.D (A.ab 5 22) ∧
    RationalOn (rectangle I J) A.D (A.ba 22 5) ∧
    Generically (rectangle I J) (fun z =>
      Determines (A.D z) (A.ab 5 22 z) ∧
      Determines (A.D z) (A.ba 22 5 z))


end Billiards.Chords
end
