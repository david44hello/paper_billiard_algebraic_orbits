-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.MotionAxis
public import Billiards.ArcReconstruct
public import Billiards.AnalyticRoot
@[expose] public section

noncomputable section
namespace Billiards.Motion
open Set Filter Topology

open Phase Arc

variable (g : Curve)

def speed (a t : ℝ) := Real.sqrt (dslope g.x a t ^ 2 + dslope g.y a t ^ 2)
def ex (a t : ℝ) := dslope g.x a t / speed g a t
def ey (a t : ℝ) := dslope g.y a t / speed g a t
def gapD (a t : ℝ) := (t-a) * speed g a t

theorem slope_identity (x : ℝ → ℝ) (a t : ℝ) :
    (t-a) * dslope x a t = x t - x a := by
  rcases eq_or_ne t a with rfl|hne
  · simp
  rw [dslope_of_ne _ hne, slope_def_field]
  field_simp

theorem analytic_slope (x : ℝ → ℝ) (hx : ∀ a, AnalyticAt ℝ x a) (a t : ℝ) :
    AnalyticAt ℝ (dslope x a) t := by
  exact (hx t).dslope a

def localArc (a : ℝ) := Ioo (a-period) (a+period)

theorem norm_pos {a t : ℝ} (ht : t ∈ localArc a) :
    0 < dslope g.x a t ^ 2 + dslope g.y a t ^ 2 := by
  rcases eq_or_ne t a with h|hne
  · subst t
    rw [dslope_same,dslope_same, (g.dx a).deriv, (g.dy a).deriv]
    exact lt_of_le_of_ne (by positivity) (velocity_norm g a).symm
  have hn : ¬ Same a t := ArcNear.separated _ period_pos a t hne.symm
    (by rw [abs_lt]; constructor <;> linarith [ht.1,ht.2])
  have h := q_pos g hn
  unfold Curve.q at h
  rw [← slope_identity, ← slope_identity g.y, mul_pow, mul_pow, ← mul_add] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

theorem speed_pos {a t : ℝ} (ht : t ∈ localArc a) : 0 < speed g a t :=
  Real.sqrt_pos.mpr (norm_pos g ht)

theorem axes_analytic (a : ℝ) :
    AnalyticOnNhd ℝ (ex g a) (localArc a) ∧ AnalyticOnNhd ℝ (ey g a) (localArc a) := by
  have hx := analytic_slope g.x g.xa a
  have hy := analytic_slope g.y g.ya a
  have hf : AnalyticOnNhd ℝ (speed g a) (localArc a) :=
    fun t ht => AnalyticRoot.analytic_root (((hx t).pow 2).add ((hy t).pow 2)) (norm_pos g ht)
  exact ⟨fun t ht => (hx t).div (hf t ht) (speed_pos g ht).ne',
    fun t ht => (hy t).div (hf t ht) (speed_pos g ht).ne'⟩

theorem unit {a t : ℝ} (ht : t ∈ localArc a) : ex g a t ^ 2 + ey g a t ^ 2 = 1 := by
  unfold ex ey speed
  rw [div_pow,div_pow,← add_div,Real.sq_sqrt (norm_pos g ht).le,div_self (norm_pos g ht).ne']

theorem displacement {a t : ℝ} (ht : t ∈ localArc a) :
    gapD g a t * ex g a t = g.x t - g.x a ∧ gapD g a t * ey g a t = g.y t - g.y a := by
  unfold gapD ex ey
  rw [mul_assoc,mul_div_cancel₀ _ (speed_pos g ht).ne',mul_assoc,
    mul_div_cancel₀ _ (speed_pos g ht).ne', slope_identity, slope_identity]
  exact ⟨rfl,rfl⟩

theorem sq_gapD {a t : ℝ} (ht : t ∈ localArc a) :
    gapD g a t ^ 2 = g.d a t ^ 2 := by
  obtain ⟨hx,hy⟩ := displacement g ht
  rw [g.dsq, Curve.q, ← hx, ← hy, mul_pow, mul_pow, ← mul_add, unit g ht,mul_one]

theorem gapD_eq {a t : ℝ} (ht : t ∈ Ioo a (a+period)) :
    gapD g a t = g.d a t := by
  have hu : t ∈ localArc a := ⟨by linarith [ht.1,period_pos],ht.2⟩
  exact (sq_eq_sq₀ (mul_pos (sub_pos.mpr ht.1) (speed_pos g hu)).le
    (Real.sqrt_nonneg _)).mp (sq_gapD g hu)

theorem gapD_flip {a t : ℝ} (ht : t ∈ Ioo (a-period) a) :
    gapD g a t = -g.d a t := by
  have hu : t ∈ localArc a := ⟨ht.1,by linarith [ht.2,period_pos]⟩
  apply neg_eq_iff_eq_neg.mp
  apply (sq_eq_sq₀ (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht.2.le) (speed_pos g hu).le)) (Real.sqrt_nonneg _)).mp
  rw [neg_sq]
  exact sq_gapD g hu

theorem symm (a t : ℝ) : ex g a t = ex g t a ∧ ey g a t = ey g t a := by
  rcases eq_or_ne t a with rfl|hne
  · exact ⟨rfl,rfl⟩
  have eq (x : ℝ → ℝ) : dslope x a t = dslope x t a := by
    rw [dslope_of_ne _ hne,dslope_of_ne _ hne.symm,slope_comm]
  unfold ex ey speed
  rw [eq g.x,eq g.y]
  exact ⟨rfl,rfl⟩

theorem turn {a t : ℝ} (ht : t ∈ Ioo (a-period) a) :
    ex g a t = -ex g a (t+period) ∧ ey g a t = -ey g a (t+period) := by
  have hu : t ∈ localArc a := ⟨ht.1,by linarith [ht.2,period_pos]⟩
  have hp : t+period ∈ Ioo a (a+period) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hv : t+period ∈ localArc a := ⟨by linarith [hp.1,period_pos],hp.2⟩
  have hd : g.d a t ≠ 0 := by
    rw [← neg_ne_zero, ← gapD_flip g ht]
    exact mul_ne_zero (sub_ne_zero.mpr ht.2.ne) (speed_pos g hu).ne'
  obtain ⟨hx,hy⟩ := displacement g hu
  obtain ⟨hx',hy'⟩ := displacement g hv
  rw [gapD_flip g ht] at hx hy
  rw [gapD_eq g hp,d_period g a t,g.xp t] at hx'
  rw [gapD_eq g hp,d_period g a t,g.yp t] at hy'
  constructor <;> apply mul_left_cancel₀ hd <;> linarith

end Billiards.Motion
