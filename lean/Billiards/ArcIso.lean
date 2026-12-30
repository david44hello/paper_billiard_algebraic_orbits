-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.Analysis
@[expose] public section

namespace Billiards.ArcIso

private lemma common_sign {ι : Type*} (f g : ι → ℝ)
    (h : ∀ i j, f i * f j = g i * g j) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ ∀ i, g i = e * f i := by
  by_cases hz : ∀ i, f i = 0
  · refine ⟨1, by norm_num, ?_⟩
    intro i
    have hi := h i i
    rw [hz i, zero_mul] at hi
    rw [hz i, mul_zero]
    exact (mul_eq_zero.mp hi.symm).elim id id
  obtain ⟨j, hj⟩ := not_forall.mp hz
  have hprod : (f j - g j) * (f j + g j) = 0 := by
    linear_combination h j j
  rcases mul_eq_zero.mp hprod with hp | hm
  · refine ⟨1, by norm_num, ?_⟩
    intro i
    apply mul_left_cancel₀ hj
    linear_combination g i * hp - h j i
  · refine ⟨-1, by norm_num, ?_⟩
    intro i
    apply mul_left_cancel₀ hj
    linear_combination g i * hm + h j i

private lemma zero_pair (a b : ℝ) (h : a ^ 2 + b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  have ha : a ^ 2 = 0 := by
    linarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by
    linarith
  simpa only [pow_two, mul_eq_zero, or_self] using And.intro ha hb

private lemma from_projections {ι : Type*} (u v U V : ι → ℝ)
    (a b c d e : ℝ)
    (hs : a ^ 2 + b ^ 2 ≠ 0)
    (hn : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2)
    (he : e ^ 2 = 1)
    (hd : ∀ i, a * u i + b * v i = c * U i + d * V i)
    (hc : ∀ i, c * V i - d * U i = e * (a * v i - b * u i)) :
    ∃ A B C D : ℝ,
      A ^ 2 + C ^ 2 = 1 ∧ B ^ 2 + D ^ 2 = 1 ∧ A * B + C * D = 0 ∧
      ∀ i, U i = A * u i + B * v i ∧ V i = C * u i + D * v i := by
  refine ⟨(c * a + e * d * b) / (a ^ 2 + b ^ 2),
    (c * b - e * d * a) / (a ^ 2 + b ^ 2),
    (d * a - e * c * b) / (a ^ 2 + b ^ 2),
    (d * b + e * c * a) / (a ^ 2 + b ^ 2), ?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hs)]
    linear_combination
      (b ^ 2 * (c ^ 2 + d ^ 2)) * he - (a ^ 2 + b ^ 2) * hn
  · rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hs)]
    linear_combination
      (a ^ 2 * (c ^ 2 + d ^ 2)) * he - (a ^ 2 + b ^ 2) * hn
  · rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_eq_iff (mul_ne_zero hs hs)]
    linear_combination -(a * b * (c ^ 2 + d ^ 2)) * he
  · intro i
    constructor
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hs]
      linear_combination U i * hn - c * hd i - d * hc i
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hs]
      linear_combination V i * hn - d * hd i + c * hc i

private lemma linear_iso {ι : Type*} (u v U V : ι → ℝ)
    (h : ∀ i j, u i * u j + v i * v j = U i * U j + V i * V j) :
    ∃ a b c d : ℝ,
      a ^ 2 + c ^ 2 = 1 ∧ b ^ 2 + d ^ 2 = 1 ∧ a * b + c * d = 0 ∧
      ∀ i, U i = a * u i + b * v i ∧ V i = c * u i + d * v i := by
  have hlen (i : ι) : u i ^ 2 + v i ^ 2 = U i ^ 2 + V i ^ 2 := by
    simpa only [pow_two] using h i i
  by_cases hz : ∀ i, u i ^ 2 + v i ^ 2 = 0
  · refine ⟨1, 0, 0, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    intro i
    obtain ⟨hu, hv⟩ := zero_pair (u i) (v i) (hz i)
    obtain ⟨hU, hV⟩ := zero_pair (U i) (V i) ((hlen i).symm.trans (hz i))
    simp [hu, hv, hU, hV]
  obtain ⟨r, hr⟩ := not_forall.mp hz
  have hp (i j : ι) :
      (u r * v i - v r * u i) * (u r * v j - v r * u j) =
      (U r * V i - V r * U i) * (U r * V j - V r * U j) := by
    linear_combination
      (u i * u j + v i * v j) * hlen r +
      (U r ^ 2 + V r ^ 2) * h i j -
      (u r * u j + v r * v j) * h r i -
      (U r * U i + V r * V i) * h r j
  obtain ⟨e, he, hc⟩ := common_sign
    (fun i => u r * v i - v r * u i)
    (fun i => U r * V i - V r * U i) hp
  exact from_projections u v U V (u r) (v r) (U r) (V r) e
    hr (hlen r) he (h r) hc

/-- Equal squared mutual distances imply a single affine isometry of the
plane. No spanning assumption or continuity is imposed. -/
theorem planar_iso {ι : Type*} [Nonempty ι] (x y X Y : ι → ℝ)
    (h : ∀ i j, (x i-x j)^2+(y i-y j)^2=(X i-X j)^2+(Y i-Y j)^2) :
    ∃ a b c d p q : ℝ, a^2+c^2=1 ∧ b^2+d^2=1 ∧ a*b+c*d=0 ∧
      ∀ i, X i = a*x i+b*y i+p ∧ Y i = c*x i+d*y i+q := by
  obtain ⟨r⟩ := (inferInstance : Nonempty ι)
  let u : ι → ℝ := fun i => x i - x r
  let v : ι → ℝ := fun i => y i - y r
  let U : ι → ℝ := fun i => X i - X r
  let V : ι → ℝ := fun i => Y i - Y r
  have hd (i j : ι) :
      u i * u j + v i * v j = U i * U j + V i * V j := by
    dsimp only [u, v, U, V]
    linear_combination (1 / 2 : ℝ) * (h i r + h j r - h i j)
  obtain ⟨a, b, c, d, ha, hb, hab, hm⟩ := linear_iso u v U V hd
  refine ⟨a, b, c, d, X r - a * x r - b * y r,
    Y r - c * x r - d * y r, ha, hb, hab, ?_⟩
  intro i
  obtain ⟨hX, hY⟩ := hm i
  dsimp only [u, v, U, V] at hX hY
  constructor
  · linear_combination hX
  · linear_combination hY

end Billiards.ArcIso
