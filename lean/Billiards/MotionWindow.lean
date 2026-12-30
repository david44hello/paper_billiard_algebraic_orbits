-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.MotionChord
@[expose] public section

noncomputable section
namespace Billiards.Motion
open Set Filter Topology

open Phase

def independent (J : Set ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ u v c : ℝ, (∀ a ∈ J, x a * u + y a * v + c = 0) → u = 0 ∧ v = 0 ∧ c = 0


/-! Short real parameter windows, leaving room on both sides for a
half-turn of the oval. -/
def small (m : ℝ) := Ioo (m-period/4) (m+period/4)
def large (m : ℝ) := Ioo (m-3*period/4) (m+3*period/4)

variable {m a : ℝ}

theorem subset_large : small m ⊆ large m := by
  intro z hz
  constructor <;> linarith [hz.1,hz.2,period_pos]

theorem large_local (ha : a ∈ small m) : large m ⊆ localArc a := by
  intro t ht
  constructor <;> linarith [ha.1,ha.2,ht.1,ht.2]

theorem short_gap {b : ℝ} (ha : a ∈ small m) (hb : b ∈ small m) (hlt : a < b) :
    b ∈ Ioo a (a+period) :=
  ⟨hlt,by linarith [ha.1,hb.2,period_pos]⟩

def axis (g : Curve) (m a : ℝ) (ha : a ∈ small m) :
    Axis (large m) (m-period/2) (m+period/2) where
  x := ex g a
  y := ey g a
  ax _ ht := (axes_analytic g a).1 _ (large_local ha ht)
  ay _ ht := (axes_analytic g a).2 _ (large_local ha ht)
  unit _ ht := unit g (large_local ha ht)
  turnX := by
    have h : m-period/2 ∈ Ioo (a-period) a := by
      constructor <;> linarith [ha.1,ha.2,period_pos]
    rw [show m+period/2 = m-period/2+period by ring]
    exact (turn g h).1
  turnY := by
    have h : m-period/2 ∈ Ioo (a-period) a := by
      constructor <;> linarith [ha.1,ha.2,period_pos]
    rw [show m+period/2 = m-period/2+period by ring]
    exact (turn g h).2
  incl := by
    intro z hz
    constructor <;> linarith [hz.1,hz.2,period_pos]
  le := by linarith [period_pos]

theorem large_conn (m : ℝ) : IsPreconnected (large m) :=
  (convex_Ioo (𝕜 := ℝ) _ _).isPreconnected

theorem axis_indep (g : Curve) (ha : a ∈ small m) {J : Set ℝ}
    (ho : IsOpen J) (hn : J.Nonempty) (hs : J ⊆ small m) :
    independent J (ex g a) (ey g a) :=
  (axis g m a ha).independent (large_conn m) ho hn (hs.trans subset_large)

theorem coord_indep (g : Curve) {J : Set ℝ} (ho : IsOpen J) (hn : J.Nonempty)
    (hs : J ⊆ small m) : independent J g.x g.y := by
  intro u v c he
  obtain ⟨z,hz⟩ := hn
  have hj : (J ∩ Ioi z).Nonempty := by
    obtain ⟨w,hw,hl⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz) : J ∈ 𝓝[>] z))
    obtain ⟨t,ht⟩ := exists_between hw
    exact ⟨t,hl ht,ht.1⟩
  have hz' := he z hz
  have h := axis_indep g (hs hz) (ho.inter isOpen_Ioi) hj (inter_subset_left.trans hs) u v 0
    (by
      intro t ht
      have ht' := large_local (hs hz) (subset_large (hs ht.1))
      have hd : gapD g z t ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (show z < t from ht.2).ne') (speed_pos g ht').ne'
      obtain ⟨hx,hy⟩ := displacement g ht'
      apply mul_left_cancel₀ hd
      linear_combination he t ht.1 - hz' + u*hx + v*hy)
  exact ⟨h.1,h.2.1,by simpa [h.1,h.2.1] using hz'⟩

end Billiards.Motion
