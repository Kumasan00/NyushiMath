module

public import Mathlib

/-!
# 東京理科大学 2026年度入試 理学部第一部 学部共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2026/SciCommon/Problem02/README.md)

数列 {a_n}，{b_n}（n = 1, 2, 3, …）を `a b : ℕ → ℝ` で表す。`a 0`，`b 0` は使わない。
-/

@[expose] public section

namespace NyushiMath.TUS.Y2026.SciCommon.Problem02

open Filter Topology Real

/-- 座標平面（ベクトルの大きさとなす角を使う）。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 数列 {a_n}，{b_n} の定義：a_1 = 1，b_1 = √3，n = 1, 2, 3, … に対して
a_{n+1} = (√6/4) a_n - (√2/4) b_n，b_{n+1} = (√2/4) a_n + (√6/4) b_n。 -/
def Seq (a b : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ b 1 = √3 ∧
    (∀ n ≥ 1, a (n + 1) = √6 / 4 * a n - √2 / 4 * b n) ∧
    ∀ n ≥ 1, b (n + 1) = √2 / 4 * a n + √6 / 4 * b n

/-- ベクトル c_n = (a_n, b_n)。 -/
def c (a b : ℕ → ℝ) (n : ℕ) : Plane := !₂[a n, b n]

/-- ベクトル d_n = c_{6n-5} + c_{6n-2}（n = 1, 2, 3, …。n ≧ 1 なので添字の引き算は切り捨てに
ならない）。 -/
def d (a b : ℕ → ℝ) (n : ℕ) : Plane := c a b (6 * n - 5) + c a b (6 * n - 2)

/-- (1) |c_n| = 1/√(2^{n-3})（指数 n - 3 は整数の引き算）。 -/
theorem part1 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    ‖c a b n‖ = 1 / √((2 : ℝ) ^ ((n : ℤ) - 3)) := by
  sorry

/-- (2) c_n と c_{n+1} のなす角は 30°。 -/
theorem part2 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    InnerProductGeometry.angle (c a b n) (c a b (n + 1)) = π / 6 := by
  sorry

/-- (3) c_n と c_{n+2} のなす角は 60°。 -/
theorem part3 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    InnerProductGeometry.angle (c a b n) (c a b (n + 2)) = π / 3 := by
  sorry

/-- (4) c_{n+6} = -(1/8) c_n。 -/
theorem part4 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    c a b (n + 6) = -(1 / 8 : ℝ) • c a b n := by
  sorry

/-- (5) n が 2 以上の自然数のとき，d_1 + … + d_n = (8/9)(1 - (-1/8)^n) d_1。 -/
theorem part5 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, d a b k = (8 / 9 * (1 - (-1 / 8) ^ n) : ℝ) • d a b 1 := by
  sorry

/-- (6) n → ∞ のとき |d_1 + … + d_n| は 4√2/3 に収束する。 -/
theorem part6 {a b : ℕ → ℝ} (h : Seq a b) :
    Tendsto (fun n ↦ ‖∑ k ∈ Finset.Icc 1 n, d a b k‖) atTop (𝓝 (4 * √2 / 3)) := by
  sorry

end NyushiMath.TUS.Y2026.SciCommon.Problem02
