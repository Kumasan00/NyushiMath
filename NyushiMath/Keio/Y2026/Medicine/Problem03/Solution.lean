module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Medicine/Problem03/README.md)

a = z + 1/z は複素数 `a : ℂ` として定義し，a を実数として扱う (2)～(6) では，これに等しい実数を
`a' : ℝ`（仮定 `(a' : ℂ) = a`）で表す。自然数は 1 以上の整数とする。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Medicine.Problem03

open Real Complex

/-- z = cos(2π/7) + i sin(2π/7)。 -/
noncomputable def z : ℂ := Real.cos (2 / 7 * π) + I * Real.sin (2 / 7 * π)

/-- a = z + 1/z。 -/
noncomputable def a : ℂ := z + 1 / z

/-- a は実数である（(2)～(6) の仮定 `(a' : ℂ) = a` を満たす実数 a' が存在する）。 -/
theorem exists_ofReal_eq_a : ∃ a' : ℝ, (a' : ℂ) = a := by
  sorry

/-- (1) の対象：3次方程式 x³ + x² - 2x - 1 = 0（(お)(か)(き) の値を代入）の a 以外の解の全体。 -/
def otherRoots : Set ℂ := {x | x ^ 3 + x ^ 2 - 2 * x - 1 = 0 ∧ x ≠ a}

/-- (1) (あ) zʳ = 1 を満たす最小の自然数 r は 7 で，どんな自然数 l に対しても zˡ は 1 の 7 乗根であり，
z - 1 ≠ 0，(z⁷ - 1)/(z - 1) = 0 が成り立つ。
(い) 0 < t < 1 で a = 2cos(tπ) となるのは t = 2/7，
(う) z² + 1/z² = a² - 2，(え) z³ + 1/z³ = a(a² - 3)，
(お)(か)(き) a が整数を係数とする方程式 x³ + px² + qx + r = 0 の解になるのは p = 1，q = -2，r = -1，
(く)(け) 0 < s < t < 1 で，この方程式の a 以外の 2 つの解が 2cos(sπ)，2cos(tπ) となるのは
s = 4/7，t = 6/7。 -/
theorem part1 :
    IsLeast {r : ℕ | 1 ≤ r ∧ z ^ r = 1} 7 ∧
      (∀ l : ℕ, 1 ≤ l → (z ^ l) ^ 7 = 1) ∧
      z - 1 ≠ 0 ∧ (z ^ 7 - 1) / (z - 1) = 0 ∧
      (∀ t : ℝ, 0 < t → t < 1 → (a = 2 * Real.cos (t * π) ↔ t = 2 / 7)) ∧
      z ^ 2 + 1 / z ^ 2 = a ^ 2 - 2 ∧
      z ^ 3 + 1 / z ^ 3 = a * (a ^ 2 - 3) ∧
      (∀ p q r : ℤ, a ^ 3 + p * a ^ 2 + q * a + r = 0 ↔ p = 1 ∧ q = -2 ∧ r = -1) ∧
      ∀ s t : ℝ, 0 < s → s < t → t < 1 →
        (otherRoots = {(2 * Real.cos (s * π) : ℂ), (2 * Real.cos (t * π) : ℂ)} ↔
          s = 4 / 7 ∧ t = 6 / 7) := by
  sorry

/-- (2) √m < a < √(m + 1) を満たす自然数 m は (こ) 1。 -/
theorem part2 {a' : ℝ} (ha : (a' : ℂ) = a) :
    {m : ℕ | 1 ≤ m ∧ √m < a' ∧ a' < √(m + 1)} = {1} := by
  sorry

/-- (3) √(n/10) < a < √((n + 1)/10) を満たす自然数 n は (さ) 15。 -/
theorem part3 {a' : ℝ} (ha : (a' : ℂ) = a) :
    {n : ℕ | 1 ≤ n ∧ √(n / 10) < a' ∧ a' < √((n + 1) / 10)} = {15} := by
  sorry

/-- b = 2cos(4π/7)（(く) の値を代入）。 -/
noncomputable def b : ℝ := 2 * Real.cos (4 / 7 * π)

/-- c = 2cos(6π/7)（(け) の値を代入）。 -/
noncomputable def c : ℝ := 2 * Real.cos (6 / 7 * π)

/-- (4) 大小関係は |b| < a < |c|（(し) |b|，(す) a，(せ) |c|）。 -/
theorem part4 {a' : ℝ} (ha : (a' : ℂ) = a) : |b| < a' ∧ a' < |c| := by
  sorry

/-- (5) の対象：p，q，r を3辺の長さとする三角形が存在する：平面上の同一直線上にない3点 A，B，C で，
BC = p，CA = q，AB = r を満たすものがある。 -/
def ExistsTriangle (p q r : ℝ) : Prop :=
  ∃ A B C : EuclideanSpace ℝ (Fin 2),
    AffineIndependent ℝ ![A, B, C] ∧ dist B C = p ∧ dist C A = q ∧ dist A B = r

/-- (5) a，|b|，|c| を3辺の長さとする三角形は存在しない。 -/
theorem part5 {a' : ℝ} (ha : (a' : ℂ) = a) : ¬ ExistsTriangle a' |b| |c| := by
  sorry

/-- (6) の γ：原点 O と点 A(z³) を通る直線 OA に関して，点 B(iz) と対称な点を表す複素数。 -/
noncomputable def γ : ℂ := EuclideanGeometry.reflection line[ℝ, (0 : ℂ), z ^ 3] (I * z)

/-- (6) 実数 s，t を用いて γ = sz³ + tiz と表すと，(そ) s = a√(4 - a²)，(た) t = -1。 -/
theorem part6 {a' : ℝ} (ha : (a' : ℂ) = a) (s t : ℝ) :
    γ = s * z ^ 3 + t * (I * z) ↔ s = a' * √(4 - a' ^ 2) ∧ t = -1 := by
  sorry

/-- (7) の w = (1 + √3 i)/2。 -/
noncomputable def w : ℂ := (1 + √3 * I) / 2

/-- (7) 1 ≦ d ≦ 2026 における |zᵈ + wᵈ| の最大値は (ち) 2 で，|zᵈ + wᵈ| = 2 を満たす d の個数は
(つ) 48。 -/
theorem part7 :
    IsGreatest ((fun d : ℕ ↦ ‖z ^ d + w ^ d‖) '' Set.Icc 1 2026) 2 ∧
      {d ∈ Set.Icc (1 : ℕ) 2026 | ‖z ^ d + w ^ d‖ = 2}.ncard = 48 := by
  sorry

end NyushiMath.Keio.Y2026.Medicine.Problem03
