module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Area
import NyushiMath.Lib.Triangle

/-!
# 神戸大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Humanities/Problem03/README.md)

さいころ 1 個を 2 回投げた結果は，出た目の組 (a, b) で表す。目の組は 6² 通りあり，
どれも同様に確からしいので，確率は条件を満たす目の組の数を 6² で割ったものとする。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Humanities.Problem03

open MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- さいころ 1 個を 2 回続けて投げたときの目の組 (a, b) の全体：a, b はそれぞれ 1 以上 6 以下の
整数。 -/
def outcomes : Finset (ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- 目の組 (a, b) が事象 E を満たす確率：6² 通りの目の組のうち E を満たすものの割合。 -/
noncomputable def prob (E : ℕ × ℕ → Prop) : ℚ :=
  {t ∈ (outcomes : Set (ℕ × ℕ)) | E t}.ncard / 6 ^ 2

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 点 A(cos (a/6)π, sin (a/6)π)。 -/
noncomputable def A (a : ℕ) : Plane := !₂[cos ((a : ℝ) / 6 * π), sin ((a : ℝ) / 6 * π)]

/-- 点 B(cos ((b + 6)/6)π, sin ((b + 6)/6)π)。 -/
noncomputable def B (b : ℕ) : Plane :=
  !₂[cos (((b : ℝ) + 6) / 6 * π), sin (((b : ℝ) + 6) / 6 * π)]

open EuclideanGeometry

/-- OA = 1：点 A は原点を中心とする半径 1 の円周上にある。 -/
theorem dist_O_A (a : ℕ) : dist O (A a) = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [O, A]

/-- OB = 1：点 B は原点を中心とする半径 1 の円周上にある。 -/
theorem dist_O_B (b : ℕ) : dist O (B b) = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [O, B]

/-- 出た目が (a, b) のとき，∠AOB = π - (|a - b|/6)π。 -/
theorem angle_AOB {a b : ℕ} (ha : a ∈ Finset.Icc 1 6) (hb : b ∈ Finset.Icc 1 6) :
    ∠ (A a) O (B b) = π - ((|(a : ℤ) - b| : ℤ) : ℝ) / 6 * π := by
  rw [Finset.mem_Icc] at ha hb
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
  have ha₂ : (a : ℝ) ≤ 6 := by exact_mod_cast ha.2
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb.1
  have hb₂ : (b : ℝ) ≤ 6 := by exact_mod_cast hb.2
  push_cast
  -- |a - b| ≤ 5 より 0 ≤ π - (|a - b|/6)π ≤ π。
  have hd₀ : 0 ≤ |(a : ℝ) - b| := abs_nonneg _
  have hd₁ : |(a : ℝ) - b| ≤ 5 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  -- OA · OB cos∠AOB = OA→ · OB→ = cos (a/6)π cos ((b + 6)/6)π + sin (a/6)π sin ((b + 6)/6)π。
  have hcos := NyushiMath.cos_angle_mul_dist_mul_dist_fin_two O (A a) (B b)
  rw [dist_O_A, dist_O_B] at hcos
  refine injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ ?_
  simp only [O, A, B, mul_one, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero] at hcos ⊢
  rw [hcos, ← cos_sub, cos_pi_sub,
    show (a : ℝ) / 6 * π - ((b : ℝ) + 6) / 6 * π = ((a : ℝ) - b) / 6 * π - π by ring, cos_sub_pi]
  rcases abs_cases ((a : ℝ) - b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  rw [neg_div, neg_mul, cos_neg]

/-- 3 点 O，A，B が一直線上にあるのは ∠AOB = 0 または ∠AOB = π のとき（OA = OB = 1 より
A，B は O と異なる）。 -/
theorem collinear_iff_angle (a b : ℕ) :
    Collinear ℝ {O, A a, B b} ↔ ∠ (A a) O (B b) = 0 ∨ ∠ (A a) O (B b) = π := by
  have hA : A a ≠ O := fun h ↦ by simpa [h] using dist_O_A a
  have hB : B b ≠ O := fun h ↦ by simpa [h] using dist_O_B b
  rw [Set.insert_comm, collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  simp [hA, hB]

/-- 三角形 OAB の面積は (1/2) sin∠AOB（OA = OB = 1）。 -/
theorem area_OAB (a b : ℕ) :
    (volume (convexHull ℝ {O, A a, B b})).toReal = sin (∠ (A a) O (B b)) / 2 := by
  rw [NyushiMath.area_triangle_sin, dist_O_A, dist_O_B]
  ring

/-- 0 ≤ θ ≤ π のとき，sin θ ≤ 1/2 となるのは 0 ≤ θ ≤ π/6 または 5π/6 ≤ θ ≤ π のとき。 -/
theorem sin_le_half_iff {θ : ℝ} (h₀ : 0 ≤ θ) (hπ : θ ≤ π) :
    sin θ ≤ 1 / 2 ↔ θ ≤ π / 6 ∨ 5 * π / 6 ≤ θ := by
  rw [← sin_pi_div_six]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    -- π/6 < θ < 5π/6 なら sin θ > sin (π/6)。
    rcases le_total θ (π / 2) with hθ | hθ
    · exact absurd h (not_le.mpr
        (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hθ hc.1))
    · rw [← sin_pi_sub θ] at h
      exact absurd h (not_le.mpr
        (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)))
  · rintro (h | h)
    · rcases h.eq_or_lt with h | h
      · rw [h]
      · exact (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [pi_pos]) h).le
    · rw [← sin_pi_sub θ]
      rcases (show π - θ ≤ π / 6 by linarith).eq_or_lt with h | h
      · rw [h]
      · exact (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [pi_pos]) h).le

/-- 余弦定理：AB² = OA² + OB² - 2 OA · OB cos∠AOB = 2 - 2 cos∠AOB。 -/
theorem dist_A_B_sq (a b : ℕ) : dist (A a) (B b) ^ 2 = 2 - 2 * cos (∠ (A a) O (B b)) := by
  have h := law_cos (A a) O (B b)
  rw [dist_comm (A a) O, dist_comm (B b) O, dist_O_A, dist_O_B] at h
  linear_combination h

/-- 0 ≤ θ ≤ π のとき，cos θ ≥ 1/2 となるのは 0 ≤ θ ≤ π/3 のとき。 -/
theorem half_le_cos_iff {θ : ℝ} (h₀ : 0 ≤ θ) (hπ : θ ≤ π) : 1 / 2 ≤ cos θ ↔ θ ≤ π / 3 := by
  rw [← cos_pi_div_three]
  constructor
  · intro h
    by_contra hc
    exact absurd h (not_le.mpr (cos_lt_cos_of_nonneg_of_le_pi (by positivity) hπ (not_le.mp hc)))
  · intro h
    rcases h.eq_or_lt with h | h
    · rw [h]
    · exact (cos_lt_cos_of_nonneg_of_le_pi h₀ (by linarith [pi_pos]) h).le

/-- 確率の計算：各目の組 (a, b) で事象 E が条件 P と同値なら，E の確率は P を満たす目の組の数を
6² で割ったもの。 -/
theorem prob_eq_card {E : ℕ × ℕ → Prop} (P : ℕ × ℕ → Prop) [DecidablePred P]
    (h : ∀ t ∈ outcomes, E t ↔ P t) : prob E = (outcomes.filter P).card / 6 ^ 2 := by
  rw [prob, ← Set.ncard_coe_finset, Finset.coe_filter]
  congr 3
  ext t
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  exact and_congr_right (h t)

/-- 角 π - (x/6)π の大小は x の大小と逆になる：π - (x/6)π ≤ π - (y/6)π ↔ y ≤ x。 -/
theorem pi_sub_le_pi_sub_iff (x y : ℝ) : π - x / 6 * π ≤ π - y / 6 * π ↔ y ≤ x := by
  have hπ := pi_pos
  constructor
  · intro h
    by_contra hc
    nlinarith
  · intro h
    nlinarith

/-- π - (x/6)π = π - (y/6)π ↔ x = y。 -/
theorem pi_sub_eq_pi_sub_iff (x y : ℝ) : π - x / 6 * π = π - y / 6 * π ↔ x = y := by
  rw [le_antisymm_iff, pi_sub_le_pi_sub_iff, pi_sub_le_pi_sub_iff, ← le_antisymm_iff, eq_comm]

/-- 3 点 O，A，B が一直線上にあるのは ∠AOB = π - (|a - b|/6)π が 0 または π のとき，
すなわち |a - b| = 6 または |a - b| = 0 のとき。 -/
theorem collinear_iff_abs {a b : ℕ} (ha : a ∈ Finset.Icc 1 6) (hb : b ∈ Finset.Icc 1 6) :
    Collinear ℝ {O, A a, B b} ↔ |(a : ℤ) - b| = 0 ∨ |(a : ℤ) - b| = 6 := by
  rw [collinear_iff_angle, angle_AOB ha hb]
  generalize |(a : ℤ) - b| = d
  have h₀ := pi_sub_eq_pi_sub_iff d 6
  have hπ := pi_sub_eq_pi_sub_iff d 0
  rw [show π - (6 : ℝ) / 6 * π = 0 by ring] at h₀
  rw [show π - (0 : ℝ) / 6 * π = π by ring] at hπ
  rw [h₀, hπ]
  norm_cast
  tauto

/-- (1) 3 点 O，A，B が一直線上にある確率は 1/6。 -/
theorem part1 : prob (fun (a, b) ↦ Collinear ℝ {O, A a, B b}) = 1 / 6 := by
  -- 一直線上にあるのは ∠AOB = 0, π，すなわち |a - b| = 6, 0 のとき。
  rw [prob_eq_card (fun t ↦ |(t.1 : ℤ) - t.2| = 0 ∨ |(t.1 : ℤ) - t.2| = 6)]
  · -- (a, b) = (1, 1), …, (6, 6) の 6 通り。
    rw [show (outcomes.filter
      (fun t ↦ |(t.1 : ℤ) - t.2| = 0 ∨ |(t.1 : ℤ) - t.2| = 6)).card = 6 by decide]
    norm_num
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact collinear_iff_abs ha hb

/-- (2) 3 点 O，A，B が一直線上になく，かつ三角形 OAB の面積が 1/4 以下である確率は 1/3。 -/
theorem part2 :
    prob (fun (a, b) ↦ ¬ Collinear ℝ {O, A a, B b} ∧
      (volume (convexHull ℝ {O, A a, B b})).toReal ≤ 1 / 4) = 1 / 3 := by
  -- 一直線上になく面積が 1/4 以下となるのは ∠AOB = π/6, 5π/6，すなわち |a - b| = 5, 1 のとき。
  rw [prob_eq_card (fun t ↦ ¬ (|(t.1 : ℤ) - t.2| = 0 ∨ |(t.1 : ℤ) - t.2| = 6) ∧
    (5 ≤ |(t.1 : ℤ) - t.2| ∨ |(t.1 : ℤ) - t.2| ≤ 1))]
  · -- 表より 12 通り。
    rw [show (outcomes.filter (fun t ↦ ¬ (|(t.1 : ℤ) - t.2| = 0 ∨ |(t.1 : ℤ) - t.2| = 6) ∧
      (5 ≤ |(t.1 : ℤ) - t.2| ∨ |(t.1 : ℤ) - t.2| ≤ 1))).card = 12 by decide]
    norm_num
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    -- 面積 (1/2) sin∠AOB ≤ 1/4 ⟺ sin∠AOB ≤ 1/2 ⟺ ∠AOB ≤ π/6 または 5π/6 ≤ ∠AOB。
    have harea : (volume (convexHull ℝ {O, A a, B b})).toReal ≤ 1 / 4 ↔
        ∠ (A a) O (B b) ≤ π / 6 ∨ 5 * π / 6 ≤ ∠ (A a) O (B b) := by
      rw [area_OAB, ← sin_le_half_iff (angle_nonneg _ _ _) (angle_le_pi _ _ _)]
      constructor <;> intro h <;> linarith
    change ¬ Collinear ℝ {O, A a, B b} ∧ (volume (convexHull ℝ {O, A a, B b})).toReal ≤ 1 / 4 ↔ _
    rw [collinear_iff_abs ha hb, harea, angle_AOB ha hb, show π / 6 = π - (5 : ℝ) / 6 * π by ring,
      show 5 * π / 6 = π - (1 : ℝ) / 6 * π by ring, pi_sub_le_pi_sub_iff, pi_sub_le_pi_sub_iff]
    norm_cast

/-- (3) 2 点 A，B 間の距離が 1 より大きい確率は 5/6。 -/
theorem part3 : prob (fun (a, b) ↦ 1 < dist (A a) (B b)) = 5 / 6 := by
  -- 余事象「AB ≤ 1」は cos∠AOB ≥ 1/2，すなわち ∠AOB ≤ π/3（|a - b| ≥ 4）のとき。
  rw [prob_eq_card (fun t ↦ ¬ 4 ≤ |(t.1 : ℤ) - t.2|)]
  · -- 余事象は表より 6 通りなので，求める場合は 36 - 6 = 30 通り。
    have h := Finset.card_filter_add_card_filter_not (s := outcomes)
      (fun t ↦ 4 ≤ |(t.1 : ℤ) - t.2|)
    rw [show (outcomes.filter (fun t ↦ 4 ≤ |(t.1 : ℤ) - t.2|)).card = 6 by decide,
      show outcomes.card = 36 by rfl] at h
    rw [show (outcomes.filter (fun t ↦ ¬ 4 ≤ |(t.1 : ℤ) - t.2|)).card = 30 by omega]
    norm_num
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    change 1 < dist (A a) (B b) ↔ _
    -- AB > 1 ⟺ AB² = 2 - 2 cos∠AOB > 1 ⟺ cos∠AOB < 1/2。
    have hcos : 1 < dist (A a) (B b) ↔ ¬ 1 / 2 ≤ cos (∠ (A a) O (B b)) := by
      rw [← one_lt_sq_iff₀ dist_nonneg, dist_A_B_sq, not_le]
      constructor <;> intro h <;> linarith
    rw [hcos, half_le_cos_iff (angle_nonneg _ _ _) (angle_le_pi _ _ _), angle_AOB ha hb,
      show π / 3 = π - (4 : ℝ) / 6 * π by ring, pi_sub_le_pi_sub_iff]
    norm_cast

namespace Alt.Coordinate

/-- 三角形 OAB の面積（座標による面積公式）：½|cos (a/6)π sin ((b + 6)/6)π -
cos ((b + 6)/6)π sin (a/6)π| = ½|sin ((a - b)/6)π|。 -/
theorem area_OAB (a b : ℕ) :
    (volume (convexHull ℝ {O, A a, B b})).toReal = |sin (((a : ℝ) - b) / 6 * π)| / 2 := by
  have h := NyushiMath.volume_convexHull_triangle_toLp_fin_two (0, 0)
    (cos ((a : ℝ) / 6 * π), sin ((a : ℝ) / 6 * π))
    (cos (((b : ℝ) + 6) / 6 * π), sin (((b : ℝ) + 6) / 6 * π))
  dsimp only at h
  rw [O, A, B, ← h, NyushiMath.area_triangle]
  simp only [sub_zero]
  -- x₁y₂ - x₂y₁ = sin ((b + 6)/6)π - (a/6)π) = -sin ((a - b)/6)π。
  rw [show cos ((a : ℝ) / 6 * π) * sin (((b : ℝ) + 6) / 6 * π) -
      cos (((b : ℝ) + 6) / 6 * π) * sin ((a : ℝ) / 6 * π) =
      sin (((b : ℝ) + 6) / 6 * π - (a : ℝ) / 6 * π) by rw [sin_sub]; ring,
    show ((b : ℝ) + 6) / 6 * π - (a : ℝ) / 6 * π = -(((a : ℝ) - b) / 6 * π) + π by ring,
    sin_add_pi, sin_neg, neg_neg]

/-- AB² = (cos (a/6)π - cos ((b + 6)/6)π)² + (sin (a/6)π - sin ((b + 6)/6)π)²
= 2 + 2 cos ((a - b)/6)π。 -/
theorem dist_A_B_sq (a b : ℕ) : dist (A a) (B b) ^ 2 = 2 + 2 * cos (((a : ℝ) - b) / 6 * π) := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [A, B, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
  rw [show ((a : ℝ) - b) / 6 * π = (a : ℝ) / 6 * π - ((b : ℝ) + 6) / 6 * π + π by ring,
    cos_add_pi, cos_sub]
  linear_combination sin_sq_add_cos_sq ((a : ℝ) / 6 * π) +
    sin_sq_add_cos_sq (((b : ℝ) + 6) / 6 * π)

/-- 1 ≤ a, b ≤ 6 のとき |sin ((a - b)/6)π| = sin (|a - b|/6)π（0 ≤ (|a - b|/6)π ≤ π）。 -/
theorem abs_sin_eq {a b : ℕ} (ha : a ∈ Finset.Icc 1 6) (hb : b ∈ Finset.Icc 1 6) :
    |sin (((a : ℝ) - b) / 6 * π)| = sin (((|(a : ℤ) - b| : ℤ) : ℝ) / 6 * π) := by
  rw [Finset.mem_Icc] at ha hb
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
  have ha₂ : (a : ℝ) ≤ 6 := by exact_mod_cast ha.2
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb.1
  have hb₂ : (b : ℝ) ≤ 6 := by exact_mod_cast hb.2
  have hπ := pi_pos
  push_cast
  rcases abs_cases ((a : ℝ) - b) with ⟨h, h₀⟩ | ⟨h, h₀⟩ <;> rw [h]
  · exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
  · rw [neg_div, neg_mul, sin_neg]
    exact abs_of_nonpos (by
      rw [← neg_nonneg, ← sin_neg]
      exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))

/-- (x/6)π ≤ (y/6)π ↔ x ≤ y。 -/
theorem div_six_mul_pi_le_iff (x y : ℝ) : x / 6 * π ≤ y / 6 * π ↔ x ≤ y := by
  rw [mul_le_mul_iff_left₀ pi_pos, div_le_div_iff_of_pos_right (by norm_num)]

/-- (2) 別解（座標による面積公式）：3 点 O，A，B が一直線上になく，かつ三角形 OAB の面積が
1/4 以下である確率は 1/3。 -/
theorem part2 :
    prob (fun (a, b) ↦ ¬ Collinear ℝ {O, A a, B b} ∧
      (volume (convexHull ℝ {O, A a, B b})).toReal ≤ 1 / 4) = 1 / 3 := by
  -- 面積 ½ sin (|a - b|/6)π ≤ 1/4 となるのは |a - b| ≤ 1 または 5 ≤ |a - b| のとき。
  rw [prob_eq_card (fun t ↦ ¬ (|(t.1 : ℤ) - t.2| = 0 ∨ |(t.1 : ℤ) - t.2| = 6) ∧
    (5 ≤ |(t.1 : ℤ) - t.2| ∨ |(t.1 : ℤ) - t.2| ≤ 1))]
  · rw [show (outcomes.filter (fun t ↦ ¬ (|(t.1 : ℤ) - t.2| = 0 ∨ |(t.1 : ℤ) - t.2| = 6) ∧
      (5 ≤ |(t.1 : ℤ) - t.2| ∨ |(t.1 : ℤ) - t.2| ≤ 1))).card = 12 by decide]
    norm_num
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    change ¬ Collinear ℝ {O, A a, B b} ∧ (volume (convexHull ℝ {O, A a, B b})).toReal ≤ 1 / 4 ↔ _
    have hd₀ : (0 : ℝ) ≤ ((|(a : ℤ) - b| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg _
    have hd₁ : ((|(a : ℤ) - b| : ℤ) : ℝ) ≤ 6 := by
      rw [Finset.mem_Icc] at ha hb
      have h : |(a : ℤ) - b| ≤ 6 := abs_sub_le_iff.mpr ⟨by omega, by omega⟩
      exact_mod_cast h
    have hπ := pi_pos
    rw [collinear_iff_abs ha hb, area_OAB, abs_sin_eq ha hb,
      show ∀ x : ℝ, x / 2 ≤ 1 / 4 ↔ x ≤ 1 / 2 from fun x ↦ by constructor <;> intro h <;> linarith,
      sin_le_half_iff (by positivity) (by nlinarith), show π / 6 = (1 : ℝ) / 6 * π by ring,
      show 5 * π / 6 = (5 : ℝ) / 6 * π by ring, div_six_mul_pi_le_iff, div_six_mul_pi_le_iff]
    norm_cast
    tauto

/-- (3) 別解（座標による距離の計算）：2 点 A，B 間の距離が 1 より大きい確率は 5/6。 -/
theorem part3 : prob (fun (a, b) ↦ 1 < dist (A a) (B b)) = 5 / 6 := by
  -- AB² = 2 + 2 cos (|a - b|/6)π > 1 となるのは |a - b| < 4 のとき。
  rw [prob_eq_card (fun t ↦ ¬ 4 ≤ |(t.1 : ℤ) - t.2|)]
  · have h := Finset.card_filter_add_card_filter_not (s := outcomes)
      (fun t ↦ 4 ≤ |(t.1 : ℤ) - t.2|)
    rw [show (outcomes.filter (fun t ↦ 4 ≤ |(t.1 : ℤ) - t.2|)).card = 6 by decide,
      show outcomes.card = 36 by rfl] at h
    rw [show (outcomes.filter (fun t ↦ ¬ 4 ≤ |(t.1 : ℤ) - t.2|)).card = 30 by omega]
    norm_num
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    change 1 < dist (A a) (B b) ↔ _
    rw [Finset.mem_Icc] at ha hb
    have hd₀ : (0 : ℝ) ≤ ((|(a : ℤ) - b| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg _
    have hd₁ : ((|(a : ℤ) - b| : ℤ) : ℝ) ≤ 6 := by
      have h : |(a : ℤ) - b| ≤ 6 := abs_sub_le_iff.mpr ⟨by omega, by omega⟩
      exact_mod_cast h
    have hπ := pi_pos
    -- cos ((a - b)/6)π = cos (|a - b|/6)π。
    have hcos : cos (((a : ℝ) - b) / 6 * π) = cos (((|(a : ℤ) - b| : ℤ) : ℝ) / 6 * π) := by
      push_cast
      rcases abs_cases ((a : ℝ) - b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      rw [neg_div, neg_mul, cos_neg]
    -- AB > 1 ⟺ 2 + 2 cos (|a - b|/6)π > 1 ⟺ cos (|a - b|/6)π > -1/2 = cos (4/6)π
    -- ⟺ (|a - b|/6)π < (4/6)π。
    have hc : cos ((4 : ℝ) / 6 * π) = -(1 / 2) := by
      rw [show (4 : ℝ) / 6 * π = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    rw [← one_lt_sq_iff₀ dist_nonneg, dist_A_B_sq, hcos, not_le]
    constructor
    · intro h
      by_contra hc'
      have hle : (4 : ℝ) / 6 * π ≤ ((|(a : ℤ) - b| : ℤ) : ℝ) / 6 * π :=
        (div_six_mul_pi_le_iff _ _).mpr (by exact_mod_cast not_lt.mp hc')
      have := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) hle
      linarith
    · intro h
      have hlt : ((|(a : ℤ) - b| : ℤ) : ℝ) / 6 * π < (4 : ℝ) / 6 * π := by
        have : ((|(a : ℤ) - b| : ℤ) : ℝ) < 4 := by exact_mod_cast h
        nlinarith
      have := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) hlt
      linarith

end Alt.Coordinate

end NyushiMath.Kobe.Y2025.Humanities.Problem03
