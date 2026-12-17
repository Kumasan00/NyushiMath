module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem05

open Filter Topology Real

/-- 関数 fₙ(x) = e^(-x)xⁿ（n は正の整数）。 -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := exp (-x) * x ^ n

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 正の実数 r に対する aₙ = ∫₀^r fₙ(x) dx（(3) の記法で aₙ(r)）。 -/
noncomputable def a (n : ℕ) (r : ℝ) : ℝ := ∫ x in 0..r, f n x

/-- (1) n ≥ 2 のとき，x > 0 の範囲での fₙ(x) の最大値は nⁿ/eⁿ で，そのグラフ（x > 0 の部分）の
変曲点の x 座標は n - √n，n + √n。 -/
theorem part1 {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest (f n '' Set.Ioi 0) ((n : ℝ) ^ n / exp n) ∧
      Prod.fst '' {Q | 0 < Q.1 ∧ IsInflectionPoint (f n) Q} = {(n : ℝ) - √n, (n : ℝ) + √n} := by
  sorry

/-- (2) 数列 {aₙ} の漸化式は a₁ = 1 - (r + 1)e^(-r)，a_{n+1} = (n + 1)aₙ - e^(-r)r^(n+1)
(n = 1, 2, 3, …)。 -/
theorem part2 {r : ℝ} (hr : 0 < r) :
    a 1 r = 1 - (r + 1) * exp (-r) ∧
      ∀ n : ℕ, 1 ≤ n → a (n + 1) r = ((n : ℝ) + 1) * a n r - exp (-r) * r ^ (n + 1) := by
  sorry

/-- (3) r → ∞ のとき aₙ(r) → n!。 -/
theorem part3 {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r ↦ a n r) atTop (𝓝 (n.factorial : ℝ)) := by
  sorry

end NyushiMath.Chiba.Y2026.General.Problem05
