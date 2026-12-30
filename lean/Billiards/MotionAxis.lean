-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.Motion
open Set Filter Topology

/-! A family of unit directions with antipodal end values sees every
unoriented line. This also gives the exact size of a linear projection. -/
structure Axis (I : Set ℝ) (l r : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  ax : AnalyticOnNhd ℝ x I
  ay : AnalyticOnNhd ℝ y I
  unit : ∀ a ∈ I, x a ^ 2 + y a ^ 2 = 1
  turnX : x l = -x r
  turnY : y l = -y r
  incl : Icc l r ⊆ I
  le : l ≤ r

variable {I J : Set ℝ} {l r : ℝ}
namespace Axis
variable (u : Axis I l r)

def proj (v w : ℝ) (a : ℝ) := u.x a * v + u.y a * w

theorem analytic (v w : ℝ) : AnalyticOnNhd ℝ (u.proj v w) I :=
  fun a ha => ((u.ax a ha).mul analyticAt_const).add ((u.ay a ha).mul analyticAt_const)

theorem opposite (v w : ℝ) : u.proj v w l = -u.proj v w r := by
  unfold proj
  rw [u.turnX, u.turnY]
  ring

theorem zero (v w : ℝ) : ∃ a ∈ I, u.proj v w a = 0 := by
  have hc : ContinuousOn (u.proj v w) (Icc l r) :=
    fun a ha => (u.analytic v w a (u.incl ha)).continuousAt.continuousWithinAt
  rcases le_total 0 (u.proj v w r) with h|h
  · obtain ⟨a,ha,he⟩ := intermediate_value_Icc u.le hc
      (show 0 ∈ Icc (u.proj v w l) (u.proj v w r) from ⟨by rw [u.opposite]; linarith,h⟩)
    exact ⟨a,u.incl ha,he⟩
  · obtain ⟨a,ha,he⟩ := intermediate_value_Icc' u.le hc
      (show 0 ∈ Icc (u.proj v w r) (u.proj v w l) from ⟨h,by rw [u.opposite]; linarith⟩)
    exact ⟨a,u.incl ha,he⟩

theorem pyth (v w a : ℝ) (ha : a ∈ I) :
    u.proj v w a ^ 2 + u.proj (-w) v a ^ 2 = v^2 + w^2 := by
  unfold proj
  linear_combination (v^2+w^2) * u.unit a ha

theorem peak (v w : ℝ) : ∃ a ∈ I, u.proj v w a ^ 2 = v^2 + w^2 := by
  obtain ⟨a,ha,he⟩ := u.zero (-w) v
  exact ⟨a,ha,by simpa [he] using u.pyth v w a ha⟩

theorem size (v w : ℝ) {a : ℝ} (ha : a ∈ I) : u.proj v w a ^ 2 ≤ v^2 + w^2 := by
  linarith [u.pyth v w a ha,sq_nonneg (u.proj (-w) v a)]

theorem affine_eq (u' : Axis I l r) {v w c v' w' c' : ℝ} (hc : IsPreconnected I)
    (ho : IsOpen J) (hn : J.Nonempty) (hs : J ⊆ I)
    (h : ∀ a ∈ J, u.proj v w a + c = u'.proj v' w' a + c') :
    c = c' ∧ v^2 + w^2 = v'^2 + w'^2 ∧ ∀ a ∈ I, u.proj v w a = u'.proj v' w' a := by
  obtain ⟨z,hz⟩ := hn
  have h1 : AnalyticOnNhd ℝ (fun a => u.proj v w a + c) I :=
    fun a ha => (u.analytic v w a ha).add analyticAt_const
  have h2 : AnalyticOnNhd ℝ (fun a => u'.proj v' w' a + c') I :=
    fun a ha => (u'.analytic v' w' a ha).add analyticAt_const
  have he : ∀ a ∈ I, u.proj v w a + c = u'.proj v' w' a + c' := by
    intro a ha
    refine h1.eqOn_of_preconnected_of_eventuallyEq h2 hc (hs hz) ?_ ha
    filter_upwards [ho.mem_nhds hz] with t ht
    exact h t ht
  have hc' : c = c' := by
    linarith [he l (u.incl (left_mem_Icc.mpr u.le)), he r (u.incl (right_mem_Icc.mpr u.le)),
      u.opposite v w, u'.opposite v' w']
  subst c'
  have hproj (a : ℝ) (ha : a ∈ I) := add_right_cancel (he a ha)
  obtain ⟨a,ha,ha'⟩ := u.peak v w
  obtain ⟨b,hb,hb'⟩ := u'.peak v' w'
  rw [hproj a ha] at ha'
  rw [← hproj b hb] at hb'
  exact ⟨rfl,le_antisymm (ha'.symm.le.trans (u'.size v' w' ha)) (hb'.symm.le.trans
    (u.size v w hb)),hproj⟩

theorem independent (hc : IsPreconnected I) (ho : IsOpen J) (hn : J.Nonempty)
    (hs : J ⊆ I) (v w c : ℝ)
    (he : ∀ a ∈ J, u.x a * v + u.y a * w + c = 0) : v = 0 ∧ w = 0 ∧ c = 0 := by
  obtain ⟨h1,h2,_⟩ := u.affine_eq u (v := v) (w := w) (c := c) (v' := 0) (w' := 0)
    (c' := 0) hc ho hn hs (by intro a ha; simpa [proj] using he a ha)
  exact ⟨by nlinarith [sq_nonneg w],by nlinarith [sq_nonneg v],h1⟩

end Axis

end Billiards.Motion
