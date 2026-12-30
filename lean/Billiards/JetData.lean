-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetSeparate
public import Billiards.JetVanishing
public import Billiards.JetEnd
public import Billiards.JetEliminate
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

/-! Algebraic data for testing a single chord. K is the field of scalar
coefficients, R the ring of the two moving coordinates and E a ring of
full series. A substitution at a simple zero of the squared distance
separates rational and radical parts. No finite Taylor test is built
into these data. -/
variable (K R E : Type) [Field K] [CommRing R] [CommRing E]

structure Data where
  σ : K →+* R
  ι : R →+* E
  inj : Function.Injective ι
  x : R
  z : R
  d : R
  hd : ι d ≠ 0
  root : E
  sq : root^2 = ι d
  v : R →+* K
  w : R →+* K
  vfix : ∀ t, v (σ t) = t
  wfix : ∀ t, w (σ t) = t
  hx : v x ≠ w x
  hz : w z ≠ v z
  vd : v d = 0
  wd : w d = 0
  curve : R →+* PowerSeries K
  faithful : Function.Injective curve
  simple : (curve d).order = 1
  P : ℕ → E
  normalized : P 0 = 1
  Q : ℕ → R
  scale : ∀ j ≤ 5, ι (Q j) = ι d ^ j * P j
  vn : ∀ j ≤ 5, v (Q j) ≠ 0
  wn : ∀ j ≤ 5, w (Q j) ≠ 0
  ratio : ∀ i j, 2 ≤ i → i < j → j ≤ 4 → ∀ l ∈ Icc 1 i,
    v (Q (i-l)) * v (Q j) ≠ v (Q (j-l)) * v (Q i)

variable {K R E}
namespace Data
variable (D : Data K R E)

def emb (a : ℕ → K) : ℕ → E := D.ι ∘ D.σ ∘ a

def upper (a : ℕ → K) (i : ℕ) := B (D.emb a) D.P i
def lower (a p : ℕ → K) (i : ℕ) := A (D.emb a) D.P (D.emb p) i
def offset (a p : ℕ → K) (i : ℕ) := B (D.σ ∘ a) (D.σ ∘ p) i
def high (a : ℕ → K) (i : ℕ) := JetLeading.row (D.σ ∘ a) D.Q D.d i

theorem scaled (a : ℕ → K) {i : ℕ} (hi : i ≤ 5) :
    D.ι (D.high a i) = D.ι D.d ^ i * D.upper a i :=
  row_scale D.ι (D.σ ∘ a) D.Q D.P D.d i fun _ h => D.scale _ (h.trans hi)

theorem nz (a : ℕ → K) {i : ℕ} (h1 : 1 ≤ i) (h5 : i ≤ 5) (ha : a i = 1) :
    D.v (D.high a i) ≠ 0 ∧ D.w (D.high a i) ≠ 0 := by
  have hm : (D.σ ∘ a) i = 1 := by simp [ha]
  unfold high
  rw [JetLeading.leading D.v _ _ _ i D.vd h1 hm,JetLeading.leading D.w _ _ _ i D.wd h1 hm]
  exact ⟨D.vn i h5,D.wn i h5⟩

def left (a b p : ℕ → K) (i j : ℕ) (C F : R) :=
  rational D.root (D.lower a p i) (D.upper a i) (D.ι C) (D.ι (D.offset a p i))
    (D.lower b p j) (D.upper b j) (D.ι F) (D.ι (D.offset b p j))

def right (a b p : ℕ → K) (i j : ℕ) (C F : R) :=
  radical (D.lower a p i) (D.upper a i) (D.ι C) (D.ι (D.offset a p i))
    (D.lower b p j) (D.upper b j) (D.ι F) (D.ι (D.offset b p j))

theorem separate [IsDomain R] [IsDomain E] (a b p : ℕ → K) {i j : ℕ} (hi : i ≤ 5) (hj : j ≤ 5)
    (C F : R)
    (h : D.left a b p i j C F = D.root * D.right a b p i j C F) :
    D.left a b p i j C F = 0 ∧ D.right a b p i j C F = 0 := by
  have ha (a : ℕ → K) (m : ℕ) (hm : m ≤ 5) : clears D.ι D.d (D.lower a p m) :=
    clears.shifted (D.σ ∘ a) D.Q (D.σ ∘ p) D.P m fun _ h => D.scale _ (h.trans hm)
  have hb (a : ℕ → K) (m : ℕ) (hm : m ≤ 5) : clears D.ι D.d (D.upper a m) :=
    clears.first (D.σ ∘ a) D.Q D.P m fun _ h => D.scale _ (h.trans hm)
  have hc := clears.of_base D.ι D.d
  refine clears.separate D.inj D.hd D.curve D.faithful D.simple D.sq ?_ ?_ h
  · unfold left rational
    rw [D.sq]
    exact (((hc _).mul (((ha a i hi).mul (hb b j hj)).sub
      ((ha b j hj).mul (hb a i hi)))).sub ((hc _).mul (hc _))).add ((hc _).mul (hc _))
  · exact ((((hc _).mul (hb b j hj)).sub ((hc _).mul (hb a i hi))).sub
      ((hc _).mul (ha a i hi))).add ((hc _).mul (ha b j hj))

end Data

end Billiards.Jet
