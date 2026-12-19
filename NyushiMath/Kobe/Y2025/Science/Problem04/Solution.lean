module

public import Mathlib
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Triangle

/-!
# 神戸大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Science.Problem04

open MeasureTheory RealInnerProductSpace

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(-4, -1, 0)。 -/
def A : Space := !₂[-4, -1, 0]

/-- 点 B(-3, 0, -1)。 -/
def B : Space := !₂[-3, 0, -1]

/-- 点 P(s, t, -2s + t - 1)。 -/
def P (s t : ℝ) : Space := !₂[s, t, -2 * s + t - 1]

/-- H は点 P から直線 AB に下ろした垂線 PH の足：直線 AB 上にあり，PH ⊥ AB。 -/
def IsH (s t : ℝ) (H : Space) : Prop :=
  H ∈ line[ℝ, A, B] ∧ ⟪P s t - H, B - A⟫ = 0

/-- 三角形 ABP（3 頂点の凸包）の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）。 -/
noncomputable def area (s t : ℝ) : ℝ := (μHE[2] (convexHull ℝ {A, B, P s t})).toReal

/-- 成分の比較：2 点 (a, b, c)，(d, e, f) が一致するのは各成分が等しいとき。 -/
theorem vec_eq_iff {a b c d e f : ℝ} :
    (!₂[a, b, c] : Space) = !₂[d, e, f] ↔ a = d ∧ b = e ∧ c = f := by
  simp [funext_iff, Fin.forall_fin_succ]

/-- 成分による差：(a, b, c) - (d, e, f) = (a - d, b - e, c - f)。 -/
theorem vec_sub (a b c d e f : ℝ) :
    (!₂[a, b, c] : Space) - !₂[d, e, f] = !₂[a - d, b - e, c - f] := by
  ext i
  fin_cases i <;> simp

/-- 成分による内積：(a, b, c)·(d, e, f) = ad + be + cf。 -/
theorem vec_inner (a b c d e f : ℝ) :
    ⟪(!₂[a, b, c] : Space), !₂[d, e, f]⟫ = a * d + b * e + c * f := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- 成分による距離：(a, b, c) と (d, e, f) の距離は √((a - d)² + (b - e)² + (c - f)²)。 -/
theorem vec_dist (a b c d e f : ℝ) :
    dist (!₂[a, b, c] : Space) !₂[d, e, f] = √((a - d) ^ 2 + (b - e) ^ 2 + (c - f) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- 直線 AB 上の点は，実数 h を用いて OX→ = h OA→ + (1 - h) OB→ = (-h - 3, -h, h - 1) と
表せる点である。 -/
theorem mem_line_AB_iff (X : Space) : X ∈ line[ℝ, A, B] ↔ ∃ h : ℝ, X = !₂[-h - 3, -h, h - 1] := by
  -- lineMap B A h = (1 - h) OB→ + h OA→。
  have hl (h : ℝ) : AffineMap.lineMap B A h = (!₂[-h - 3, -h, h - 1] : Space) := by
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module, A, B]
    ring
  simp only [mem_affineSpan_pair_iff_exists_lineMap_rev_eq, hl, eq_comm]

/-- (1) 3 点 A，B，P は一直線上にない。 -/
theorem part1 (s t : ℝ) : ¬ Collinear ℝ {A, B, P s t} := by
  intro hcol
  -- 一直線上にあるとすると，P は直線 AB 上にあり，OP→ = (-p - 3, -p, p - 1) と表せる。
  have hAB : A ≠ B := by
    rw [A, B, Ne, vec_eq_iff]
    norm_num
  have hP : P s t ∈ line[ℝ, A, B] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB
  obtain ⟨p, hp⟩ := (mem_line_AB_iff _).1 hP
  rw [P, vec_eq_iff] at hp
  obtain ⟨h₁, h₂, h₃⟩ := hp
  -- s = -p - 3，t = -p のとき，z 座標は -2s + t - 1 = p + 5 ≠ p - 1 で矛盾。
  subst h₁ h₂
  linarith

/-- OH→ = (-h - 3, -h, h - 1) のとき，HP→·AB→ = 3(s + h + 1)。 -/
theorem inner_PH_AB (s t h : ℝ) :
    ⟪P s t - !₂[-h - 3, -h, h - 1], B - A⟫ = 3 * (s + h + 1) := by
  rw [P, A, B, vec_sub, vec_sub, vec_inner]
  ring

/-- (2) 点 P から直線 AB に下ろした垂線の足 H は (s - 2, s + 1, -s - 2) である。 -/
theorem part2 (s t : ℝ) (H : Space) : IsH s t H ↔ H = !₂[s - 2, s + 1, -s - 2] := by
  unfold IsH
  rw [mem_line_AB_iff]
  constructor
  · -- H = (-h - 3, -h, h - 1) とおくと，HP→·AB→ = 0 より h = -s - 1。
    rintro ⟨⟨h, rfl⟩, hi⟩
    rw [inner_PH_AB] at hi
    have hh : h = -s - 1 := by linarith
    subst hh
    rw [vec_eq_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro rfl
    have hH : (!₂[s - 2, s + 1, -s - 2] : Space) = !₂[-(-s - 1) - 3, -(-s - 1), (-s - 1) - 1] := by
      rw [vec_eq_iff]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    refine ⟨⟨-s - 1, hH⟩, ?_⟩
    rw [hH, inner_PH_AB]
    ring

/-- PH ⊥ AB より，三角形 ABP の面積は ½ PH · AB（H は (2) の垂線の足）。 -/
theorem area_eq_half_PH_AB (s t : ℝ) :
    area s t = dist (P s t) !₂[s - 2, s + 1, -s - 2] * dist A B / 2 := by
  obtain ⟨hH, hi⟩ := (part2 s t _).2 rfl
  rw [area, show ({A, B, P s t} : Set Space) = {P s t, A, B} by ext; simp; tauto,
    NyushiMath.area_triangle_infDist_hausdorff, NyushiMath.infDist_line_eq_dist hH hi]
  ring

/-- AB→ = (1, 1, -1) より AB = √3。 -/
theorem dist_A_B : dist A B = √3 := by
  rw [A, B, vec_dist]
  norm_num

/-- PH→ = (-2, s - t + 1, s - t - 1) より PH = √((-2)² + (s - t + 1)² + (s - t - 1)²)。 -/
theorem dist_P_H (s t : ℝ) :
    dist (P s t) !₂[s - 2, s + 1, -s - 2] = √((-2) ^ 2 + (s - t + 1) ^ 2 + (s - t - 1) ^ 2) := by
  rw [P, vec_dist]
  congr 1
  ring

/-- 三角形 ABP の面積は (√6/2)√((s - t)² + 3)。 -/
theorem area_eq (s t : ℝ) : area s t = √6 / 2 * √((s - t) ^ 2 + 3) := by
  rw [area_eq_half_PH_AB, dist_P_H, dist_A_B,
    show (-2 : ℝ) ^ 2 + (s - t + 1) ^ 2 + (s - t - 1) ^ 2 = 2 * ((s - t) ^ 2 + 3) by ring,
    Real.sqrt_mul (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  ring

/-- √6/2 · √3 = 3√2/2。 -/
theorem sqrt_six_mul_sqrt_three : √6 / 2 * √3 = 3 * √2 / 2 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), mul_div_right_comm,
    mul_assoc, Real.mul_self_sqrt (by norm_num)]
  ring

/-- (3) s，t が変化するとき，三角形 ABP の面積の最小値は 3√2/2 である。 -/
theorem part3 : IsLeast {S | ∃ s t : ℝ, area s t = S} (3 * √2 / 2) := by
  constructor
  · -- s = t のとき最小値 3√2/2 をとる。
    refine ⟨0, 0, ?_⟩
    rw [area_eq, ← sqrt_six_mul_sqrt_three]
    norm_num
  · -- (s - t)² + 3 ≥ 3。
    rintro S ⟨s, t, rfl⟩
    rw [area_eq, ← sqrt_six_mul_sqrt_three]
    gcongr
    nlinarith [sq_nonneg (s - t)]

namespace Alt.Vector

/-- 三角形の面積のベクトルの公式 ½√(|AB→|²|AP→|² - (AB→·AP→)²) に
AB→ = (1, 1, -1)，AP→ = (s + 4, t + 1, -2s + t - 1) を代入すると，面積は ½√(6(s - t)² + 18)。 -/
theorem area_eq (s t : ℝ) : area s t = √(6 * (s - t) ^ 2 + 18) / 2 := by
  rw [area, NyushiMath.area_triangle_inner_hausdorff, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, P, A, B, vec_sub, vec_sub, vec_inner, vec_inner, vec_inner]
  congr 2
  ring

/-- (3) 別解（ベクトルの面積公式）：s，t が変化するとき，三角形 ABP の面積の最小値は 3√2/2 である。 -/
theorem part3 : IsLeast {S | ∃ s t : ℝ, area s t = S} (3 * √2 / 2) := by
  have h18 : √18 = 3 * √2 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  constructor
  · -- s = t のとき最小値 √18/2 = 3√2/2 をとる。
    refine ⟨0, 0, ?_⟩
    rw [area_eq, ← h18]
    norm_num
  · -- 6(s - t)² + 18 ≥ 18。
    rintro S ⟨s, t, rfl⟩
    rw [area_eq, ← h18]
    gcongr
    nlinarith [sq_nonneg (s - t)]

end Alt.Vector

end NyushiMath.Kobe.Y2025.Science.Problem04
