module

public import Mathlib

/-!
# 京都大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem05/README.md)

xy 平面上の点 (x, y, 0) を (x, y) と同一視して図示する。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem05

open Real

/-- 点 A(0, 0, √2/4)。 -/
noncomputable def A : ℝ × ℝ × ℝ := (0, 0, √2 / 4)

/-- 点 P(cos θ, sin θ, (1/2) cos θ)。 -/
noncomputable def P (θ : ℝ) : ℝ × ℝ × ℝ := (cos θ, sin θ, cos θ / 2)

/-- Q は直線 AP と xy 平面の交点：Q は直線 AP 上にあり，かつ xy 平面上（z 座標が 0）にある。 -/
def IsQ (θ : ℝ) (Q : ℝ × ℝ × ℝ) : Prop := Q ∈ line[ℝ, A, P θ] ∧ Q.2.2 = 0

/-- -π/4 < θ < π/4 のとき cos θ > √2/2。 -/
theorem sqrt_two_div_two_lt_cos {θ : ℝ} (h₁ : -(π / 4) < θ) (h₂ : θ < π / 4) :
    √2 / 2 < cos θ := by
  rw [← cos_abs θ, ← cos_pi_div_four]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [pi_pos])
    (abs_lt.2 ⟨h₁, h₂⟩)

/-- -π/4 < θ < π/4 のとき 1 - √2 cos θ < 0。 -/
theorem one_sub_sqrt_two_mul_cos_neg {θ : ℝ} (h₁ : -(π / 4) < θ) (h₂ : θ < π / 4) :
    1 - √2 * cos θ < 0 := by
  have h := sqrt_two_div_two_lt_cos h₁ h₂
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [sqrt_nonneg 2, sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]

/-- 1 - √2 cos θ ≠ 0 のとき，Q = (cos θ/(1 - √2 cos θ), sin θ/(1 - √2 cos θ), 0)
（OQ = OA + t AP の z 座標が 0 となるのは t = 1/(1 - √2 cos θ) のとき）。 -/
theorem isQ_iff {θ x y : ℝ} (hd : 1 - √2 * cos θ ≠ 0) :
    IsQ θ (x, y, 0) ↔
      x = cos θ / (1 - √2 * cos θ) ∧ y = sin θ / (1 - √2 * cos θ) := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [IsQ, mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply_module,
    A, P, Prod.ext_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, and_true]
  constructor
  · rintro ⟨t, hx, hy, hz⟩
    have ht : t * (1 - √2 * cos θ) = 1 := by
      linear_combination (-(2 * √2)) * hz + ((1 - t) / 2) * hs
    constructor
    · rw [eq_div_iff hd]; linear_combination cos θ * ht - (1 - √2 * cos θ) * hx
    · rw [eq_div_iff hd]; linear_combination sin θ * ht - (1 - √2 * cos θ) * hy
  · rintro ⟨hx, hy⟩
    refine ⟨1 / (1 - √2 * cos θ), ?_, ?_, ?_⟩
    · rw [hx]; ring
    · rw [hy]; ring
    · field_simp
      linear_combination (-2 * cos θ) * hs

/-- Q(x, y, 0) とおくと √2x + 1 ≠ 0 で，cos θ = x/(√2x + 1)（①），sin θ = y/(√2x + 1)（②）。 -/
theorem cos_sin_eq {c s x y : ℝ} (hd : 1 - √2 * c ≠ 0) (hx : x = c / (1 - √2 * c))
    (hy : y = s / (1 - √2 * c)) :
    √2 * x + 1 ≠ 0 ∧ c = x / (√2 * x + 1) ∧ s = y / (√2 * x + 1) := by
  have he : √2 * x + 1 = 1 / (1 - √2 * c) := by
    rw [hx]; field_simp; ring
  have hne : √2 * x + 1 ≠ 0 := by rw [he]; exact one_div_ne_zero hd
  refine ⟨hne, ?_, ?_⟩
  · rw [he, hx, div_div, mul_one_div_cancel hd, div_one]
  · rw [he, hy, div_div, mul_one_div_cancel hd, div_one]

/-- ①，② を cos²θ + sin²θ = 1 に代入した式は (x + √2)² - y² = 1 と同値。 -/
theorem hyperbola_iff {x y : ℝ} (h : √2 * x + 1 ≠ 0) :
    (x / (√2 * x + 1)) ^ 2 + (y / (√2 * x + 1)) ^ 2 = 1 ↔ (x + √2) ^ 2 - y ^ 2 = 1 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h)]
  constructor <;> intro h' <;> linear_combination (-1 : ℝ) * h' + (1 - x ^ 2) * hs

/-- √2/2 < cos θ ≤ 1 より x = cos θ/(1 - √2 cos θ) ≤ -1 - √2。 -/
theorem le_of_cos {c x : ℝ} (hc₁ : √2 / 2 < c) (hc₂ : c ≤ 1) (hx : x = c / (1 - √2 * c)) :
    x ≤ -1 - √2 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hd : 1 - √2 * c < 0 := by nlinarith [sqrt_nonneg 2]
  rw [hx, div_le_iff_of_neg hd]
  nlinarith [sqrt_nonneg 2]

/-- 逆に，(x + √2)² - y² = 1，x < -√2 ならば，-π/4 < θ < π/4 で
cos θ = x/(√2x + 1)，sin θ = y/(√2x + 1) となる θ（θ = arcsin (y/(√2x + 1))）がある。 -/
theorem exists_theta {x y : ℝ} (hh : (x + √2) ^ 2 - y ^ 2 = 1) (hx : x < -√2) :
    ∃ θ, -(π / 4) < θ ∧ θ < π / 4 ∧
      cos θ = x / (√2 * x + 1) ∧ sin θ = y / (√2 * x + 1) := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hneg : √2 * x + 1 < 0 := by nlinarith [sqrt_nonneg 2]
  have hcs := (hyperbola_iff hneg.ne).2 hh
  set c := x / (√2 * x + 1)
  set s := y / (√2 * x + 1)
  have hc : √2 / 2 < c := by
    have he : √2 / 2 * (√2 * x + 1) = x + √2 / 2 := by linear_combination (x / 2) * hs
    rw [lt_div_iff_of_neg hneg, he]
    linarith [sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  have hc2 : 1 / 2 < c ^ 2 := by nlinarith [sqrt_nonneg 2]
  have hs₁ : -1 ≤ s := by nlinarith
  have hs₂ : s ≤ 1 := by nlinarith
  have hcos : cos (arcsin s) = c := by
    rw [cos_arcsin, show 1 - s ^ 2 = c ^ 2 by linarith, sqrt_sq (by linarith [sqrt_nonneg 2])]
  refine ⟨arcsin s, ?_, ?_, hcos, sin_arcsin hs₁ hs₂⟩
  · by_contra h
    push Not at h
    have h₁ := neg_pi_div_two_le_arcsin s
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos])
      (neg_le_neg h)
    rw [cos_neg, neg_neg, hcos, cos_pi_div_four] at this
    linarith
  · by_contra h
    push Not at h
    have h₁ := arcsin_le_pi_div_two s
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos]) h
    rw [hcos, cos_pi_div_four] at this
    linarith

/-- θ が -π/4 < θ < π/4 を動くときの Q の軌跡は，双曲線 (x + √2)² - y² = 1 の
x < -√2 の部分（左側の枝全体）である。 -/
theorem main :
    {X : ℝ × ℝ | ∃ θ, -(π / 4) < θ ∧ θ < π / 4 ∧ IsQ θ (X.1, X.2, 0)} =
      {X | (X.1 + √2) ^ 2 - X.2 ^ 2 = 1 ∧ X.1 < -√2} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, h₁, h₂, hQ⟩
    have hd := one_sub_sqrt_two_mul_cos_neg h₁ h₂
    obtain ⟨hx, hy⟩ := (isQ_iff hd.ne).1 hQ
    obtain ⟨hne, hc, hs⟩ := cos_sin_eq hd.ne hx hy
    refine ⟨(hyperbola_iff hne).1 (by rw [← hc, ← hs]; exact cos_sq_add_sin_sq θ), ?_⟩
    have := le_of_cos (sqrt_two_div_two_lt_cos h₁ h₂) (cos_le_one θ) hx
    linarith
  · rintro ⟨hh, hx⟩
    obtain ⟨θ, h₁, h₂, hc, hs⟩ := exists_theta hh hx
    have hd := one_sub_sqrt_two_mul_cos_neg h₁ h₂
    have hs2 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hneg : √2 * x + 1 < 0 := by nlinarith [sqrt_nonneg 2]
    have he : 1 - √2 * cos θ = 1 / (√2 * x + 1) := by
      rw [hc, eq_div_iff hneg.ne, sub_mul, mul_assoc, div_mul_cancel₀ _ hneg.ne]
      ring
    refine ⟨θ, h₁, h₂, (isQ_iff hd.ne).2 ⟨?_, ?_⟩⟩
    · rw [he, hc, div_div, mul_one_div_cancel hneg.ne, div_one]
    · rw [he, hs, div_div, mul_one_div_cancel hneg.ne, div_one]

end NyushiMath.Kyoto.Y2025.Science.Problem05
