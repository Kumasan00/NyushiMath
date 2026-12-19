module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 一橋大学 2026年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem04

open MeasureTheory

/-- 点 (|t| + |t - 2|, t³ - 12t)。 -/
def P (t : ℝ) : ℝ × ℝ := (|t| + |t - 2|, t ^ 3 - 12 * t)

/-- t が実数全体を動くとき点 P が描く曲線 C。 -/
def curve : Set (ℝ × ℝ) := Set.range P

/-- 曲線 C の囲む部分：C 上にない点のうち，C を横切らずに行ける範囲（C の補集合の連結成分）が
有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def enclosed : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve ∧ Bornology.IsBounded (connectedComponentIn curveᶜ p)}

/-- C 上の点 (x, y) は x ≥ 2 で，y = (1 - x/2)³ - 12(1 - x/2)（t ≤ 0 の部分，x = 2 - 2t），
y = (1 + x/2)³ - 12(1 + x/2)（t ≥ 2 の部分，x = 2t - 2），
または x = 2，-16 ≤ y ≤ 0（0 ≤ t ≤ 2 の部分）のいずれかを満たす。 -/
theorem mem_curve_cases {p : ℝ × ℝ} (hp : p ∈ curve) :
    2 ≤ p.1 ∧ (p.2 = (1 - p.1 / 2) ^ 3 - 12 * (1 - p.1 / 2) ∨
      p.2 = (1 + p.1 / 2) ^ 3 - 12 * (1 + p.1 / 2) ∨ (p.1 = 2 ∧ -16 ≤ p.2 ∧ p.2 ≤ 0)) := by
  obtain ⟨t, rfl⟩ := hp
  simp only [P]
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith)]
    refine ⟨by linarith, Or.inl ?_⟩
    ring
  · rcases le_total t 2 with ht2 | ht2
    · rw [abs_of_nonneg ht, abs_of_nonpos (by linarith)]
      refine ⟨by linarith, Or.inr (Or.inr ⟨by ring, ?_, ?_⟩)⟩
      · nlinarith [mul_nonneg (sq_nonneg (t - 2)) (by linarith : (0 : ℝ) ≤ t + 4)]
      · nlinarith [mul_nonneg ht (by nlinarith : (0 : ℝ) ≤ 12 - t ^ 2)]
    · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith)]
      refine ⟨by linarith, Or.inr (Or.inl ?_)⟩
      ring

/-- x ≥ 2 のとき，点 (x, (1 - x/2)³ - 12(1 - x/2)) は C 上にある（t = 1 - x/2）。 -/
theorem mem_curve_left {x : ℝ} (hx : 2 ≤ x) :
    (x, (1 - x / 2) ^ 3 - 12 * (1 - x / 2)) ∈ curve := by
  refine ⟨1 - x / 2, ?_⟩
  simp only [P, Prod.mk.injEq, and_true]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- x ≥ 2 のとき，点 (x, (1 + x/2)³ - 12(1 + x/2)) は C 上にある（t = 1 + x/2）。 -/
theorem mem_curve_right {x : ℝ} (hx : 2 ≤ x) :
    (x, (1 + x / 2) ^ 3 - 12 * (1 + x / 2)) ∈ curve := by
  refine ⟨1 + x / 2, ?_⟩
  simp only [P, Prod.mk.injEq, and_true]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- -16 ≤ y ≤ 0 のとき，点 (2, y) は C 上にある（0 ≤ t ≤ 2 で t³ - 12t は 0 から -16 まで動く）。 -/
theorem mem_curve_segment {y : ℝ} (h₁ : -16 ≤ y) (h₂ : y ≤ 0) : ((2 : ℝ), y) ∈ curve := by
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2)
    (f := fun t : ℝ ↦ t ^ 3 - 12 * t) (by fun_prop)
    ⟨by norm_num; linarith, by norm_num; linarith⟩
  refine ⟨t, ?_⟩
  simp only [P, Prod.mk.injEq]
  refine ⟨?_, hty⟩
  rw [abs_of_nonneg ht.1, abs_of_nonpos (by linarith [ht.2])]
  ring

/-- 2曲線の差：(1 - x/2)³ - 12(1 - x/2) - {(1 + x/2)³ - 12(1 + x/2)} = x(6 - x)(6 + x)/4。
よって 2 < x < 6 では t ≤ 0 の部分が上，x > 6 では t ≥ 2 の部分が上にあり，x = 6 で交わる。 -/
theorem left_sub_right_eq (x : ℝ) :
    (1 - x / 2) ^ 3 - 12 * (1 - x / 2) - ((1 + x / 2) ^ 3 - 12 * (1 + x / 2)) =
      x * (6 - x) * (6 + x) / 4 := by
  ring

/-- x ≥ 6 では (1 - x/2)³ - 12(1 - x/2) は x について減少する（t ≤ -2 で t³ - 12t は増加）。 -/
theorem left_anti {x x' : ℝ} (hx : 6 ≤ x) (hxx : x ≤ x') :
    (1 - x' / 2) ^ 3 - 12 * (1 - x' / 2) ≤ (1 - x / 2) ^ 3 - 12 * (1 - x / 2) := by
  have hu : 1 - x / 2 ≤ -2 := by linarith
  have hu' : 1 - x' / 2 ≤ 1 - x / 2 := by linarith
  have h12 : 0 ≤ (1 - x / 2) ^ 2 + (1 - x / 2) * (1 - x' / 2) + (1 - x' / 2) ^ 2 - 12 := by
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hu') h12]

/-- x ≥ 6 では (1 + x/2)³ - 12(1 + x/2) は x について増加する（t ≥ 4 で t³ - 12t は増加）。 -/
theorem right_mono {x x' : ℝ} (hx : 6 ≤ x) (hxx : x ≤ x') :
    (1 + x / 2) ^ 3 - 12 * (1 + x / 2) ≤ (1 + x' / 2) ^ 3 - 12 * (1 + x' / 2) := by
  have hu : 4 ≤ 1 + x / 2 := by linarith
  have hu' : 1 + x / 2 ≤ 1 + x' / 2 := by linarith
  have h12 : 0 ≤ (1 + x / 2) ^ 2 + (1 + x / 2) * (1 + x' / 2) + (1 + x' / 2) ^ 2 - 12 := by
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hu') h12]

/-- C の囲む部分は 2 ≤ x ≤ 6，(1 + x/2)³ - 12(1 + x/2) ≤ y ≤ (1 - x/2)³ - 12(1 - x/2) の部分。 -/
theorem enclosed_eq : enclosed = {p | p.1 ∈ Set.Icc 2 6 ∧
    p.2 ∈ Set.Icc ((1 + p.1 / 2) ^ 3 - 12 * (1 + p.1 / 2))
      ((1 - p.1 / 2) ^ 3 - 12 * (1 - p.1 / 2))} := by
  have h₂ : ((1 : ℝ) + 2 / 2) ^ 3 - 12 * (1 + 2 / 2) = -16 ∧
      ((1 : ℝ) - 2 / 2) ^ 3 - 12 * (1 - 2 / 2) = 0 := by norm_num
  have h₆ : ((1 : ℝ) + 6 / 2) ^ 3 - 12 * (1 + 6 / 2) = 16 ∧
      ((1 : ℝ) - 6 / 2) ^ 3 - 12 * (1 - 6 / 2) = 16 := by norm_num
  refine NyushiMath.closure_enclosed_eq_between_of_graphs_segments
    (u := fun x ↦ (1 + x / 2) ^ 3 - 12 * (1 + x / 2))
    (v := fun x ↦ (1 - x / 2) ^ 3 - 12 * (1 - x / 2))
    (by fun_prop) (by fun_prop) (by norm_num) (fun x hx ↦ ?_) (by norm_num) (by norm_num)
    (fun q hq ↦ ?_) (fun x hx ↦ mem_curve_right hx.1) (fun x hx ↦ mem_curve_left hx.1)
    (fun q hx hy ↦ ?_) ?_
  · -- 2 < x < 6 では t ≤ 0 の部分が上
    have := left_sub_right_eq x
    have : 0 < x * (6 - x) * (6 + x) :=
      mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.2])) (by linarith [hx.1])
    linarith
  · -- C 上の点は2曲線のどちらかの上か，x = 2 の縦の線分（-16 ≤ y ≤ 0）の上にある
    obtain ⟨-, h | h | ⟨hx, hy₁, hy₂⟩⟩ := mem_curve_cases hq
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · refine Or.inr (Or.inr ⟨Or.inl hx, ?_⟩)
      rw [hx, h₂.1, h₂.2]
      exact ⟨hy₁, hy₂⟩
  · -- x = 2 の縦の線分と，x = 6 の1点 (6, 16) は C 上にある
    obtain ⟨x, y⟩ := q
    dsimp only at hx hy
    rcases hx with rfl | rfl
    · rw [h₂.1, h₂.2] at hy
      exact mem_curve_segment hy.1 hy.2
    · rw [h₆.1, h₆.2] at hy
      obtain rfl : y = 16 := le_antisymm hy.2 hy.1
      simpa only [h₆.2] using mem_curve_left (x := 6) (by norm_num)
  rintro ⟨x, y⟩ hpc hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · -- x < 2：左向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp)
      (fun t ht hc ↦ ?_)
    have := (mem_curve_cases hc).1
    simp only at this
    linarith
  have hL : y ≠ (1 - x / 2) ^ 3 - 12 * (1 - x / 2) := by
    rintro rfl
    exact hpc (mem_curve_left (by linarith))
  have hR' : y ≠ (1 + x / 2) ^ 3 - 12 * (1 + x / 2) := by
    rintro rfl
    exact hpc (mem_curve_right (by linarith))
  -- x > 6 では t ≥ 2 の部分が上
  have hd := left_sub_right_eq x
  have hneg : x * (6 - x) * (6 + x) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
  rcases lt_or_gt_of_ne hL with hL | hL <;> rcases lt_or_gt_of_ne hR' with hR' | hR'
  · -- 2曲線より下：下向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
      (fun t ht hc ↦ ?_)
    obtain ⟨-, h | h | ⟨h₂, -, -⟩⟩ := mem_curve_cases hc
    · simp only [mul_zero, add_zero, mul_neg, mul_one] at h
      linarith
    · simp only [mul_zero, add_zero, mul_neg, mul_one] at h
      linarith
    · simp only [mul_zero, add_zero] at h₂
      linarith
  · linarith
  · -- 2曲線の間：右向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 0)) (by simp)
      (fun t ht hc ↦ ?_)
    obtain ⟨-, h | h | ⟨h₂, -, -⟩⟩ := mem_curve_cases hc
    · simp only [mul_zero, add_zero, mul_one] at h
      linarith [left_anti hx.le (by linarith : x ≤ x + t)]
    · simp only [mul_zero, add_zero, mul_one] at h
      linarith [right_mono hx.le (by linarith : x ≤ x + t)]
    · simp only [mul_one] at h₂
      linarith
  · -- 2曲線より上：上向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
      (fun t ht hc ↦ ?_)
    obtain ⟨-, h | h | ⟨h₂, -, -⟩⟩ := mem_curve_cases hc
    · simp only [mul_zero, add_zero, mul_one] at h
      linarith
    · simp only [mul_zero, add_zero, mul_one] at h
      linarith
    · simp only [mul_zero, add_zero] at h₂
      linarith

/-- ∫_2^6 [(1 - x/2)³ - 12(1 - x/2) - {(1 + x/2)³ - 12(1 + x/2)}] dx = 64。 -/
theorem integral_eq :
    ∫ x in (2 : ℝ)..6, ((1 - x / 2) ^ 3 - 12 * (1 - x / 2) - ((1 + x / 2) ^ 3 - 12 * (1 + x / 2))) =
      64 := by
  have : (fun x : ℝ ↦ (1 - x / 2) ^ 3 - 12 * (1 - x / 2) - ((1 + x / 2) ^ 3 - 12 * (1 + x / 2))) =
      fun x ↦ 9 * x - x ^ 3 / 4 := by
    funext x
    ring
  rw [this, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_id, integral_pow]
  norm_num

/-- 曲線の囲む部分の面積は 64。 -/
theorem main : (volume enclosed).toReal = 64 := by
  have hc₁ : Continuous fun x : ℝ ↦ (1 + x / 2) ^ 3 - 12 * (1 + x / 2) := by fun_prop
  have hc₂ : Continuous fun x : ℝ ↦ (1 - x / 2) ^ 3 - 12 * (1 - x / 2) := by fun_prop
  rw [enclosed_eq, NyushiMath.area_between hc₁.measurable hc₂.measurable (by norm_num)
    hc₁.integrableOn_Icc hc₂.integrableOn_Icc (fun x hx ↦ by
      have := left_sub_right_eq x
      nlinarith [mul_nonneg (mul_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x) (sub_nonneg.2 hx.2))
        (by linarith [hx.1] : (0 : ℝ) ≤ 6 + x)]), integral_eq]

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem04
