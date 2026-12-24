module

public import Mathlib

/-!
# 日本医科大学 2025年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/LateMedicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.LateMedicine.Problem02

open Filter MeasureTheory Set Real Topology

/-- 不等式 x² + (y - b)²/a² ≤ 1 により定まる領域（0 < a の範囲でだけ使う）。 -/
def D (a b : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - b) ^ 2 / a ^ 2 ≤ 1}

/-- 領域 D を x 軸の周りに1回転させてできる立体：D の点 (x, y) を x 軸の周りに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid (a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D a b, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- 立体の体積 V(a, b)。 -/
noncomputable def V (a b : ℝ) : ℝ := (volume (solid a b)).toReal

/-- 問2 の W_{n,j}(a) = V(aⁿ⁻¹, 1 + (2j - 1)/2ⁿ⁻¹)（n ≥ 1，j ≥ 1 の範囲でだけ使う）。 -/
noncomputable def W (n j : ℕ) (a : ℝ) : ℝ := V (a ^ (n - 1)) (1 + (2 * j - 1) / 2 ^ (n - 1))

/-- 問2 の Xₙ(a) = ∑_{j=1}^{2ⁿ⁻¹} W_{n,j}(a)（n ≥ 1 の範囲でだけ使う）。 -/
noncomputable def X (n : ℕ) (a : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)), W n j a

/-- 問1 0 < a < 1 < b のとき，V(a, b) = 2π²ab。 -/
theorem part1 {a b : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b) : V a b = 2 * π ^ 2 * a * b := by
  sorry

/-- 問2 0 < a < 1，n ≥ 1 のとき，Xₙ(a) = 4π²(2a)ⁿ⁻¹。 -/
theorem part2 {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) {n : ℕ} (hn : 1 ≤ n) :
    X n a = 4 * π ^ 2 * (2 * a) ^ (n - 1) := by
  sorry

/-- 問3 0 < a < 1 のとき，無限級数 ∑_{n=1}^∞ nXₙ(a) が収束するための必要十分条件は 0 < a < 1/2 で，
そのときの和は 4π²/(1 - 2a)²。 -/
theorem part3 {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    ((∃ S, Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, n * X n a) atTop (𝓝 S)) ↔ a ∈ Ioo 0 (1 / 2)) ∧
      (a ∈ Ioo 0 (1 / 2) → Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, n * X n a) atTop
        (𝓝 (4 * π ^ 2 / (1 - 2 * a) ^ 2))) := by
  sorry

end NyushiMath.NMS.Y2025.LateMedicine.Problem02
