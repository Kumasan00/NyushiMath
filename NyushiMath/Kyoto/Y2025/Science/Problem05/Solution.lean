module

public import Mathlib
import NyushiMath.Lib.Trigonometric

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
cos θ = x/(√2x + 1)，sin θ = y/(√2x + 1) となる θ がある。 -/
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
  -- 単位円周上の点 (c, s)（c > 0）の偏角 θ を -π/4 ≤ θ ≤ π/4 にとる（s² = 1 - c² < sin²(π/4)）。
  have hs4 : s ^ 2 ≤ sin (π / 4) ^ 2 := by
    rw [sin_pi_div_four, show (√2 / 2) ^ 2 = 1 / 2 by rw [div_pow, hs]; norm_num]
    linarith
  obtain ⟨hs₁, hs₂⟩ := abs_le_of_sq_le_sq' hs4 (sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [pi_pos]))
  obtain ⟨θ, hθ, hcθ, hsθ⟩ := NyushiMath.exists_cos_sin_mem_Icc_of_cos_nonneg (x := c) (y := s)
    (α := -(π / 4)) (β := π / 4) (by linarith) (by linarith [sqrt_nonneg 2])
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos]) (by rwa [sin_neg]) hs₂
  -- cos θ = c > √2/2 = cos(±π/4) なので θ ≠ ±π/4。
  refine ⟨θ, hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_, hcθ.symm, hsθ.symm⟩ <;> rintro rfl
  · rw [cos_neg, cos_pi_div_four] at hcθ
    linarith
  · rw [cos_pi_div_four] at hcθ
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

namespace Alt.FocusDirectrix

/-- -π/4 < θ < π/4 のとき，k = 1/(1 - √2 cos θ) とおくと k < 0 で，Q = (k cos θ, k sin θ)，
k = 1 + √2x。 -/
theorem exists_k {θ x y : ℝ} (h₁ : -(π / 4) < θ) (h₂ : θ < π / 4) (hQ : IsQ θ (x, y, 0)) :
    ∃ k < 0, x = k * cos θ ∧ y = k * sin θ ∧ k = 1 + √2 * x := by
  have hd := one_sub_sqrt_two_mul_cos_neg h₁ h₂
  obtain ⟨hx, hy⟩ := (isQ_iff hd.ne).1 hQ
  have hk : 1 / (1 - √2 * cos θ) * (1 - √2 * cos θ) = 1 := one_div_mul_cancel hd.ne
  have hx' : x = 1 / (1 - √2 * cos θ) * cos θ := by rw [hx]; ring
  refine ⟨1 / (1 - √2 * cos θ), one_div_neg.2 hd, hx', by rw [hy]; ring, ?_⟩
  linear_combination hk - √2 * hx'

/-- 原点からの距離が，直線 x = -1/√2 からの距離の √2 倍である点 (x, y) の軌跡（O を焦点，
x = -1/√2 を準線とする離心率 √2 の2次曲線）は，双曲線 (x + √2)² - y² = 1。 -/
theorem focus_directrix_iff (x y : ℝ) :
    √(x ^ 2 + y ^ 2) = √2 * |x + 1 / √2| ↔ (x + √2) ^ 2 - y ^ 2 = 1 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2 : √2 ≠ 0 := (sqrt_pos.2 two_pos).ne'
  rw [← sq_eq_sq₀ (sqrt_nonneg _) (by positivity), sq_sqrt (by positivity), mul_pow, sq_abs,
    ← mul_pow, show √2 * (x + 1 / √2) = 1 + √2 * x by field_simp; ring]
  constructor <;> intro h
  · linear_combination -h + (1 - x ^ 2) * hs
  · linear_combination -h + (1 - x ^ 2) * hs

/-- k = 1 + √2x，(x, y) = (k cos θ, k sin θ) のとき，OQ = |k| = √2|x + 1/√2|：
原点からの距離と直線 x = -1/√2 からの距離の比は一定値 √2。 -/
theorem dist_eq {k θ x y : ℝ} (hx : x = k * cos θ) (hy : y = k * sin θ) (hk : k = 1 + √2 * x) :
    √(x ^ 2 + y ^ 2) = √2 * |x + 1 / √2| := by
  have h2 : 0 < √2 := sqrt_pos.2 two_pos
  have h : x ^ 2 + y ^ 2 = k ^ 2 := by
    rw [hx, hy]
    linear_combination k ^ 2 * cos_sq_add_sin_sq θ
  rw [h, sqrt_sq_eq_abs, ← abs_of_pos h2, ← abs_mul, abs_of_pos h2, hk]
  congr 1
  field_simp
  ring

/-- 双曲線 (x + √2)² - y² = 1 上では，準線の左側（1 + √2x < 0）にあることは左の枝（x < -√2）に
あることと同値（右の枝は x ≥ 1 - √2 > -1/√2）。 -/
theorem left_branch_iff {x y : ℝ} (h : (x + √2) ^ 2 - y ^ 2 = 1) :
    1 + √2 * x < 0 ↔ x < -√2 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2 : 0 < √2 := sqrt_pos.2 two_pos
  constructor
  · intro hk
    by_contra! hx
    -- x + √2 ≥ 0 なら x + √2 ≥ 1 で，1 + √2x ≥ √2 - 1 > 0。
    have h1 : 1 ≤ x + √2 := by nlinarith [sq_nonneg y]
    nlinarith
  · intro hx
    nlinarith

/-- 左の枝の点 (x, y) では，k = 1 + √2x < 0，x² + y² = k² なので，(x, y) = (k cos θ, k sin θ)
となる θ が -π/4 < θ < π/4 にとれる（1 - √2 cos θ = 1/k < 0 より cos θ > √2/2）。 -/
theorem exists_theta {x y : ℝ} (hk : 1 + √2 * x < 0)
    (hd : √(x ^ 2 + y ^ 2) = √2 * |x + 1 / √2|) :
    ∃ θ, -(π / 4) < θ ∧ θ < π / 4 ∧ x = (1 + √2 * x) * cos θ ∧ y = (1 + √2 * x) * sin θ ∧
      1 - √2 * cos θ = 1 / (1 + √2 * x) := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2 : 0 < √2 := sqrt_pos.2 two_pos
  have hsq : x ^ 2 + y ^ 2 = (1 + √2 * x) ^ 2 := by
    linear_combination (-1 : ℝ) * (focus_directrix_iff x y).1 hd + (1 - x ^ 2) * hs
  obtain ⟨θ, ⟨hθ₁, hθ₂⟩, hc, hs'⟩ := NyushiMath.exists_cos_sin_Ico
    (x := x / (1 + √2 * x)) (y := y / (1 + √2 * x))
    (by rw [div_pow, div_pow, ← add_div, hsq, div_self (pow_ne_zero 2 hk.ne)]) (-π)
  have he : 1 - √2 * cos θ = 1 / (1 + √2 * x) := by
    have := hk.ne
    rw [← hc]
    field_simp
    ring
  have hcos : √2 / 2 < cos θ := by
    have : 1 / (1 + √2 * x) < 0 := one_div_neg.2 hk
    nlinarith
  -- |θ| ≤ π で cos |θ| > cos (π/4) なので |θ| < π/4。
  have habs : |θ| < π / 4 := by
    by_contra! h
    have := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π / 4)
      (abs_le.2 ⟨hθ₁, by linarith⟩) h
    rw [cos_abs, cos_pi_div_four] at this
    linarith
  obtain ⟨h₁, h₂⟩ := abs_lt.1 habs
  exact ⟨θ, h₁, h₂, by rw [← hc, mul_div_cancel₀ _ hk.ne], by rw [← hs', mul_div_cancel₀ _ hk.ne],
    he⟩

/-- 別解（焦点と準線）：θ が -π/4 < θ < π/4 を動くときの Q の軌跡は，双曲線 (x + √2)² - y² = 1 の
x < -√2 の部分（左側の枝全体）である。 -/
theorem main :
    {X : ℝ × ℝ | ∃ θ, -(π / 4) < θ ∧ θ < π / 4 ∧ IsQ θ (X.1, X.2, 0)} =
      {X | (X.1 + √2) ^ 2 - X.2 ^ 2 = 1 ∧ X.1 < -√2} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, h₁, h₂, hQ⟩
    obtain ⟨k, hk0, hx, hy, hk⟩ := exists_k h₁ h₂ hQ
    have hh := (focus_directrix_iff x y).1 (dist_eq hx hy hk)
    exact ⟨hh, (left_branch_iff hh).1 (hk ▸ hk0)⟩
  · rintro ⟨hh, hx⟩
    have hk := (left_branch_iff hh).2 hx
    obtain ⟨θ, h₁, h₂, hxθ, hyθ, he⟩ := exists_theta hk ((focus_directrix_iff x y).2 hh)
    have hd := one_sub_sqrt_two_mul_cos_neg h₁ h₂
    refine ⟨θ, h₁, h₂, (isQ_iff hd.ne).2 ⟨?_, ?_⟩⟩
    · rw [he, div_div_eq_mul_div, div_one, mul_comm]
      exact hxθ
    · rw [he, div_div_eq_mul_div, div_one, mul_comm]
      exact hyθ

end Alt.FocusDirectrix

end NyushiMath.Kyoto.Y2025.Science.Problem05
