module

public import Mathlib

/-!
# 2025年度入試 理科 第1問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2025.Science.Problem01

/-- 線分 XY を t : (1 - t) に内分する点。 -/
def divide (X Y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (1 - t) • X + t • Y

/-- 点 A(0, 0), B(0, 1), C(1, 1), D(1, 0)。 -/
def A : ℝ × ℝ := (0, 0)
@[inherit_doc A] def B : ℝ × ℝ := (0, 1)
@[inherit_doc A] def C : ℝ × ℝ := (1, 1)
@[inherit_doc A] def D : ℝ × ℝ := (1, 0)

/-- P_t, Q_t, R_t から S_t, T_t を経て得られる点 U_t。t = 0, 1 ではそれぞれ A, D に一致する。 -/
def U (t : ℝ) : ℝ × ℝ :=
  let P := divide A B t
  let Q := divide B C t
  let R := divide C D t
  divide (divide P Q t) (divide Q R t) t

/-- (1) U_t = (3t² - 2t³, 3t - 3t²)。 -/
theorem part1 (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    U t = (3 * t ^ 2 - 2 * t ^ 3, 3 * t - 3 * t ^ 2) := by
  sorry

/-- 曲線 U_t (0 ≤ t ≤ 1) と線分 AD で囲まれた部分。
U_t の x 座標は t について単調増加，y 座標は非負なので，曲線の下側として表せる。 -/
def enclosed : Set (ℝ × ℝ) :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, p.1 = (U t).1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (U t).2}

/-- (2) 囲まれた部分の面積は 3/5。 -/
theorem part2 : (MeasureTheory.volume enclosed).toReal = 3 / 5 := by
  sorry

/-- (3) 0 ≤ t ≤ a で U_t が描く曲線の長さは 2a³ - 3a² + 3a。 -/
theorem part3 (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    ∫ t in (0 : ℝ)..a, Real.sqrt (deriv (fun s ↦ (U s).1) t ^ 2 + deriv (fun s ↦ (U s).2) t ^ 2)
      = 2 * a ^ 3 - 3 * a ^ 2 + 3 * a := by
  sorry

end TodaiMath.Y2025.Science.Problem01
