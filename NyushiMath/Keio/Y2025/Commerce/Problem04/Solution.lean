module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 商学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Commerce/Problem04/README.md)

点列 A₁，A₂，A₃，… と B₁，B₂，B₃，… を `A B : ℕ → Plane` で表し，添字が 1 以上の項だけを使う
（`A 0`，`B 0` には条件を課さない）。点 P の x 座標は `P 0`，y 座標は `P 1` である。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Commerce.Problem04

open EuclideanGeometry MeasureTheory Real

/-- xy 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 三角形 Tₙ：3点 Aₙ，Bₙ，Aₙ₊₁ を頂点とする三角形。 -/
def T (A B : ℕ → Plane) (n : ℕ) : Set Plane := convexHull ℝ {A n, B n, A (n + 1)}

/-- 三角形 Tₙ の面積。 -/
noncomputable def area (A B : ℕ → Plane) (n : ℕ) : ℝ := (volume (T A B n)).toReal

/-- 規則 1：T₁ の頂点は A₁(0, 0)，B₁(1/2, 1)，A₂(1, 0)。 -/
def Rule1 (A B : ℕ → Plane) : Prop :=
  A 1 = !₂[0, 0] ∧ B 1 = !₂[1 / 2, 1] ∧ A 2 = !₂[1, 0]

/-- 規則 2 の，2 以上の自然数 n についての5つの条件 (a)〜(e)。 -/
structure Rule2 (A B : ℕ → Plane) (n : ℕ) : Prop where
  /-- (a) 点 Aₙ と点 Aₙ₊₁ は x 軸上に，点 Bₙ は第1象限に存在する。 -/
  a : A n 1 = 0 ∧ A (n + 1) 1 = 0 ∧ 0 < B n 0 ∧ 0 < B n 1
  /-- (b) 点 Aₙ₊₁ の x 座標は点 Aₙ の x 座標より大きい。 -/
  b : A n 0 < A (n + 1) 0
  /-- (c) AₙBₙ の長さと BₙAₙ₊₁ の長さは等しい。 -/
  c : dist (A n) (B n) = dist (B n) (A (n + 1))
  /-- (d) AₙAₙ₊₁ の長さは Aₙ₋₁Aₙ の長さの 1/2 倍である。 -/
  d : dist (A n) (A (n + 1)) = 1 / 2 * dist (A (n - 1)) (A n)
  /-- (e) Tₙ の面積は Tₙ₋₁ の面積の 1/8 倍である。 -/
  e : area A B n = 1 / 8 * area A B (n - 1)

/-- 問題の設定：点列 A₁，A₂，… と B₁，B₂，… は規則 1，規則 2 で並べられている。 -/
def Setting (A B : ℕ → Plane) : Prop :=
  Rule1 A B ∧ ∀ n ≥ 2, Rule2 A B n

/-- 規則 1，規則 2 を満たす点列は存在する。 -/
theorem exists_setting : ∃ A B, Setting A B := by
  sorry

/-- (i) (37)(38) cos∠B₂A₂A₃ = √2/2，(39)〜(42) cos∠B₁A₂B₂ = √10/10。 -/
theorem part1 {A B : ℕ → Plane} (h : Setting A B) :
    cos (∠ (B 2) (A 2) (A 3)) = √2 / 2 ∧ cos (∠ (B 1) (A 2) (B 2)) = √10 / 10 := by
  sorry

/-- (ii) (43)〜(46) 自然数 n に対し，点 Aₙ の座標は (2 - (1/2)ⁿ⁻², 0)（n = 1 のとき指数は -1）。 -/
theorem part2 {A B : ℕ → Plane} (h : Setting A B) {n : ℕ} (hn : 1 ≤ n) :
    A n = !₂[2 - (1 / 2) ^ ((n : ℤ) - 2), 0] := by
  sorry

/-- (iii) (47)〜(53) 自然数 n に対し，点 Bₙ の座標は (2 - 3/2 · (1/2)ⁿ⁻¹, (1/4)ⁿ⁻¹)。 -/
theorem part3 {A B : ℕ → Plane} (h : Setting A B) {n : ℕ} (hn : 1 ≤ n) :
    B n = !₂[2 - 3 / 2 * (1 / 2) ^ ((n : ℤ) - 1), (1 / 4) ^ ((n : ℤ) - 1)] := by
  sorry

/-- (iv) (54)〜(61) 点 B₁，B₂，B₃，… をすべて通る放物線 y = px² + qx + r はただ1つあり，
その方程式は y = 4/9 x² - 16/9 x + 16/9。 -/
theorem part4 {A B : ℕ → Plane} (h : Setting A B) (p q r : ℝ) :
    (p ≠ 0 ∧ ∀ n ≥ 1, B n 1 = p * B n 0 ^ 2 + q * B n 0 + r) ↔
      p = 4 / 9 ∧ q = -16 / 9 ∧ r = 16 / 9 := by
  sorry

end NyushiMath.Keio.Y2025.Commerce.Problem04
