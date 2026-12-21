module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.MeanInequality
import NyushiMath.Lib.Quadratic

/-!
# 東京大学 2025年度入試 文科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2025.Humanities.Problem01

open scoped InnerProductSpace

/-- 放物線 C: y = x²。 -/
def C (x : ℝ) : ℝ := x ^ 2

/-- C 上の点 (x, x²) が，点 (p, p²) における C の接線と直交し (p, p²) を通る直線上にある：
ベクトル (x - p, x² - p²) が接線の方向ベクトル (1, C'(p)) と直交する。 -/
def OnNormal (p x : ℝ) : Prop :=
  ⟪(!₂[x, C x] : EuclideanSpace ℝ (Fin 2)) - !₂[p, C p], !₂[1, deriv C p]⟫_ℝ = 0

/-- (2) の対象：a がすべての正の実数を動くときの R の x 座標 r 全体。Q の x 座標を q とし，
Q は P(a, a²) での法線と C の P 以外の交点，R は Q での法線と C の Q 以外の交点。 -/
def rValues : Set ℝ := {r | ∃ a > 0, ∃ q, (q ≠ a ∧ OnNormal a q) ∧ (r ≠ q ∧ OnNormal q r)}

/-- C の点 (p, p²) における接線の傾きは 2p。 -/
theorem deriv_C (p : ℝ) : deriv C p = 2 * p := by
  have : C = fun x ↦ x ^ 2 := rfl
  rw [this]
  simp

/-- 内積を成分で書くと，法線上にある条件は (x - p)·1 + (x² - p²)·C'(p) = 0。 -/
theorem onNormal_iff_coord (p x : ℝ) :
    OnNormal p x ↔ (x - p) * 1 + (C x - C p) * deriv C p = 0 := by
  rw [OnNormal, NyushiMath.vec_sub_fin_two, NyushiMath.vec_inner_fin_two]

/-- 法線上にある条件を因数分解すると (x - p)(1 + 2p(x + p)) = 0。 -/
theorem onNormal_iff (p x : ℝ) : OnNormal p x ↔ (x - p) * (1 + 2 * p * (x + p)) = 0 := by
  rw [onNormal_iff_coord, deriv_C, C, C]
  constructor <;> intro h <;> linear_combination h

/-- p ≠ 0 のとき，点 (p, p²) での法線と C の (p, p²) 以外の交点の x 座標は -p - 1/(2p)。 -/
theorem normal_point {p : ℝ} (hp : p ≠ 0) (x : ℝ) :
    x ≠ p ∧ OnNormal p x ↔ x = -p - 1 / (2 * p) := by
  rw [onNormal_iff]
  constructor
  · rintro ⟨hx, h⟩
    have h' := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hx)
    field_simp
    linear_combination h'
  · rintro rfl
    refine ⟨fun h ↦ ?_, ?_⟩
    · have : 4 * p ^ 2 + 1 = 0 := by field_simp at h; linear_combination -h
      nlinarith [sq_nonneg p]
    · field_simp
      ring

/-- (1) Q の x 座標は -a - 1/(2a)。 -/
theorem part1 (a : ℝ) (ha : 0 < a) (x : ℝ) :
    x ≠ a ∧ OnNormal a x ↔ x = -a - 1 / (2 * a) :=
  normal_point ha.ne' x

/-- a > 0 のとき，c = a + 1/(2a)（Q の x 座標の -1 倍）は c ≥ √2 を満たす。 -/
theorem sqrt_two_le (a : ℝ) (ha : 0 < a) : Real.sqrt 2 ≤ a + 1 / (2 * a) := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← sub_nonneg]
  have : a + 1 / (2 * a) - Real.sqrt 2 = (Real.sqrt 2 * a - 1) ^ 2 / (2 * a) := by
    field_simp
    linear_combination (-a ^ 2) * h2
  rw [this]
  positivity

/-- c ≥ √2 のとき，c + 1/(2c) ≥ 5√2/4。 -/
theorem le_of_sqrt_two_le (c : ℝ) (hc : Real.sqrt 2 ≤ c) :
    5 * Real.sqrt 2 / 4 ≤ c + 1 / (2 * c) := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hc0 : 0 < c := lt_of_lt_of_le hs hc
  rw [← sub_nonneg]
  have : c + 1 / (2 * c) - 5 * Real.sqrt 2 / 4 =
      (c - Real.sqrt 2) * (4 * c - Real.sqrt 2) / (4 * c) := by
    field_simp
    linear_combination (-2) * h2
  rw [this]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by linarith) (by linarith)

/-- (2) R の x 座標の最小値は 5√2/4。 -/
theorem part2 :
    IsLeast rValues (5 * Real.sqrt 2 / 4) := by
  unfold rValues
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : 0 < Real.sqrt 2 := by positivity
  constructor
  · -- a = √2/2 のとき Q の x 座標は -√2，R の x 座標は 5√2/4
    refine ⟨Real.sqrt 2 / 2, by positivity, -Real.sqrt 2, (normal_point (by positivity) _).2 ?_,
      (normal_point (neg_ne_zero.2 hs.ne') _).2 ?_⟩
    · field_simp
      linear_combination (-1) * h2
    · field_simp
      linear_combination 2 * h2
  · rintro r ⟨a, ha, q, hq, hr⟩
    rw [normal_point ha.ne'] at hq
    have hq0 : q < 0 := by
      have : 0 < 1 / (2 * a) := by positivity
      linarith
    rw [normal_point hq0.ne] at hr
    have hc := sqrt_two_le a ha
    have := le_of_sqrt_two_le (-q) (by rw [hq]; linarith)
    rw [hr]
    have : -q + 1 / (2 * -q) = -q - 1 / (2 * q) := by ring
    linarith

namespace Alt.AMGM

/-- a > 0 のとき，相加平均と相乗平均の関係 a + (1/2)/a ≥ 2√(1/2) = √2 から，Q の x 座標
-a - 1/(2a) は -√2 以下。 -/
theorem le_neg_sqrt_two {a : ℝ} (ha : 0 < a) : -a - 1 / (2 * a) ≤ -Real.sqrt 2 := by
  have h := NyushiMath.two_mul_sqrt_le_add_div (c := 1 / 2) (by norm_num) ha
  have h4 : 2 * Real.sqrt (1 / 2) = Real.sqrt 2 := by
    rw [show (2 : ℝ) * Real.sqrt (1 / 2) = Real.sqrt (2 ^ 2 * (1 / 2)) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    norm_num
  rw [div_div] at h
  linarith

/-- B > 0 のとき，B + 1/(2B) = (√B - 1/√(2B))² + √2（平方完成）。 -/
theorem sq_completion {B : ℝ} (hB : 0 < B) :
    B + 1 / (2 * B) = (Real.sqrt B - 1 / Real.sqrt (2 * B)) ^ 2 + Real.sqrt 2 := by
  have hs := Real.sq_sqrt hB.le
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  have ht0 : 0 < Real.sqrt 2 := by positivity
  rw [Real.sqrt_mul (by norm_num) B]
  generalize Real.sqrt B = s at *
  subst hs
  field_simp
  linear_combination (1 - 2 * s ^ 2 * Real.sqrt 2) * ht

/-- B ≥ √2 のとき，√B - 1/√(2B) は B = √2 のときの値以上であり，その値は 0 以上。 -/
theorem sqrt_sub_le {B : ℝ} (hB : Real.sqrt 2 ≤ B) :
    0 ≤ Real.sqrt (Real.sqrt 2) - 1 / Real.sqrt (2 * Real.sqrt 2) ∧
      Real.sqrt (Real.sqrt 2) - 1 / Real.sqrt (2 * Real.sqrt 2) ≤
        Real.sqrt B - 1 / Real.sqrt (2 * B) := by
  have ht0 : 0 < Real.sqrt 2 := by positivity
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ (by positivity), ← Real.sqrt_mul (by positivity)]
    rw [show Real.sqrt 2 * (2 * Real.sqrt 2) = 2 ^ 2 by linear_combination 2 * ht,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · apply sub_le_sub (Real.sqrt_le_sqrt hB)
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.sqrt_le_sqrt (by linarith)

/-- B ≥ √2 のとき，B + 1/(2B) ≥ √2 + 1/(2√2) = 5√2/4。 -/
theorem five_sqrt_two_div_four_le {B : ℝ} (hB : Real.sqrt 2 ≤ B) :
    5 * Real.sqrt 2 / 4 ≤ B + 1 / (2 * B) := by
  have ht0 : 0 < Real.sqrt 2 := by positivity
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨h0, hle⟩ := sqrt_sub_le hB
  have hmin : Real.sqrt 2 + 1 / (2 * Real.sqrt 2) = 5 * Real.sqrt 2 / 4 := by
    field_simp
    linear_combination (-2) * ht
  rw [← hmin, sq_completion ht0, sq_completion (lt_of_lt_of_le ht0 hB)]
  gcongr

/-- (2) 別解（相加平均と相乗平均の関係）：R の x 座標の最小値は 5√2/4。 -/
theorem part2 :
    IsLeast rValues (5 * Real.sqrt 2 / 4) := by
  unfold rValues
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : 0 < Real.sqrt 2 := by positivity
  constructor
  · -- a = √2/2 のとき Q の x 座標は -√2，R の x 座標は 5√2/4
    refine ⟨Real.sqrt 2 / 2, by positivity, -Real.sqrt 2, (normal_point (by positivity) _).2 ?_,
      (normal_point (neg_ne_zero.2 hs.ne') _).2 ?_⟩
    · field_simp
      linear_combination (-1) * h2
    · field_simp
      linear_combination 2 * h2
  · rintro r ⟨a, ha, q, hq, hr⟩
    rw [normal_point ha.ne'] at hq
    have hb := le_neg_sqrt_two ha
    rw [← hq] at hb
    have hq0 : q < 0 := by linarith
    rw [normal_point hq0.ne] at hr
    have := five_sqrt_two_div_four_le (B := -q) (by linarith)
    rw [hr]
    have : -q + 1 / (2 * -q) = -q - 1 / (2 * q) := by ring
    linarith

end Alt.AMGM

namespace Alt.RootLocation

/-- 2次方程式 a² - ca + 1/2 = 0 が正の解をもつ条件：f(a) = a² - ca + 1/2 は f(0) = 1/2 > 0 なので，
判別式 c² - 2 が 0 以上で軸 a = c/2 が正（解の配置）。 -/
theorem exists_pos_root_iff (c : ℝ) :
    (∃ a > 0, a ^ 2 - c * a + 1 / 2 = 0) ↔ 0 ≤ c ^ 2 - 2 ∧ 0 < c / 2 := by
  have h := NyushiMath.exists_quadratic_eq_zero_Ioi_iff (a := 1) (b := -c) (c := 1 / 2) (k := 0)
    one_pos
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h
  rw [h]
  constructor
  · rintro (h | ⟨h₁, h₂⟩)
    · norm_num at h
    · constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact Or.inr ⟨by linarith, by linarith⟩

/-- 判別式 c² - 2 が 0 以上で軸 c/2 が正となる条件は c ≥ √2。 -/
theorem vertex_iff (c : ℝ) : (0 ≤ c ^ 2 - 2 ∧ 0 < c / 2) ↔ Real.sqrt 2 ≤ c := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : 0 < Real.sqrt 2 := by positivity
  constructor
  · rintro ⟨hc, hv⟩
    calc Real.sqrt 2 ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = c := Real.sqrt_sq (by linarith)
  · intro hc
    refine ⟨by nlinarith, by linarith⟩

/-- a > 0 のとき，c = a + 1/(2a) は a² - ca + 1/2 = 0 と同値。 -/
theorem eq_iff_quadratic {a : ℝ} (ha : 0 < a) (c : ℝ) :
    c = a + 1 / (2 * a) ↔ a ^ 2 - c * a + 1 / 2 = 0 := by
  constructor
  · rintro rfl
    field_simp
    ring
  · intro h
    field_simp
    linear_combination -2 * h

/-- a がすべての正の実数を動くときの c = a + 1/(2a) の値域は c ≥ √2。 -/
theorem mem_W1 (c : ℝ) : (∃ a > 0, c = a + 1 / (2 * a)) ↔ Real.sqrt 2 ≤ c := by
  rw [← vertex_iff, ← exists_pos_root_iff]
  exact exists_congr fun a ↦ ⟨fun ⟨ha, h⟩ ↦ ⟨ha, (eq_iff_quadratic ha c).1 h⟩,
    fun ⟨ha, h⟩ ↦ ⟨ha, (eq_iff_quadratic ha c).2 h⟩⟩

/-- 2次方程式 g(c) = c² - rc + 1/2 = 0 が √2 以上の解をもつ条件：g(√2) ≤ 0，または
判別式 r² - 2 が 0 以上で軸 r/2 が √2 より大きい（解の配置）。 -/
theorem exists_root_ge_iff (r : ℝ) :
    (∃ c ≥ Real.sqrt 2, c ^ 2 - r * c + 1 / 2 = 0) ↔
      Real.sqrt 2 ^ 2 - r * Real.sqrt 2 + 1 / 2 ≤ 0 ∨ (0 ≤ r ^ 2 - 2 ∧ Real.sqrt 2 < r / 2) := by
  have h := NyushiMath.exists_quadratic_eq_zero_Ici_iff (a := 1) (b := -r) (c := 1 / 2)
    (k := Real.sqrt 2) one_pos
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h
  rw [h]
  refine or_congr Iff.rfl (and_congr (by constructor <;> intro h <;> linarith) ?_)
  rw [neg_neg, mul_one]

/-- 上の条件の第2の場合（軸 r/2 > √2）も r ≥ 5√2/4 を満たし，条件は g(√2) = 5/2 - √2 r ≤ 0，
すなわち r ≥ 5√2/4。 -/
theorem root_cond_iff (r : ℝ) :
    (Real.sqrt 2 ^ 2 - r * Real.sqrt 2 + 1 / 2 ≤ 0 ∨ (0 ≤ r ^ 2 - 2 ∧ Real.sqrt 2 < r / 2)) ↔
      5 * Real.sqrt 2 / 4 ≤ r := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : 0 < Real.sqrt 2 := by positivity
  constructor
  · rintro (hg | ⟨-, hax⟩)
    · nlinarith
    · linarith
  · intro hr
    left
    nlinarith

/-- c ≥ √2 を動くときの r = c + 1/(2c) の値域は r ≥ 5√2/4。 -/
theorem mem_W2 (r : ℝ) :
    (∃ c ≥ Real.sqrt 2, r = c + 1 / (2 * c)) ↔ 5 * Real.sqrt 2 / 4 ≤ r := by
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [← root_cond_iff, ← exists_root_ge_iff]
  exact exists_congr fun c ↦ and_congr_right fun hc ↦
    eq_iff_quadratic (lt_of_lt_of_le hs hc) r

/-- R の x 座標のとりうる値の範囲は r ≥ 5√2/4。 -/
theorem rValues_eq : rValues = Set.Ici (5 * Real.sqrt 2 / 4) := by
  ext r
  rw [Set.mem_Ici, ← mem_W2]
  constructor
  · rintro ⟨a, ha, q, hq, hr⟩
    rw [normal_point ha.ne'] at hq
    have hc : Real.sqrt 2 ≤ -q := (mem_W1 (-q)).1 ⟨a, ha, by rw [hq]; ring⟩
    have hq0 : q < 0 := by have : 0 < Real.sqrt 2 := by positivity
                           linarith
    rw [normal_point hq0.ne] at hr
    exact ⟨-q, hc, by rw [hr]; ring⟩
  · rintro ⟨c, hc, hr⟩
    obtain ⟨a, ha, hca⟩ := (mem_W1 c).2 hc
    have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
    refine ⟨a, ha, -c, (normal_point ha.ne' _).2 (by rw [hca]; ring),
      (normal_point (neg_ne_zero.2 hc0.ne') _).2 (by rw [hr]; ring)⟩

/-- (2) 別解（解の配置）：R の x 座標の最小値は 5√2/4。 -/
theorem part2 :
    IsLeast rValues (5 * Real.sqrt 2 / 4) := by
  rw [rValues_eq]
  exact isLeast_Ici

end Alt.RootLocation

end NyushiMath.Tokyo.Y2025.Humanities.Problem01
