module

public import Mathlib

/-!
# 一橋大学 2026年度入試 後期 文系 第5問 [II]

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem05II/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem05II

open MeasureTheory Set Real Filter Topology

/-- f(x) = sin x / eˣ。 -/
noncomputable def f (x : ℝ) : ℝ := sin x / exp x

/-- (n - 1)π ≤ x ≤ nπ の範囲において y = f(x) と x 軸によって囲まれた部分：
(n - 1)π ≤ x ≤ nπ の範囲で，x 軸（y = 0）と y = f(x) の間にある点全体。 -/
def D (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (((n : ℝ) - 1) * π) (n * π) ∧ p.2 ∈ uIcc 0 (f p.1)}

/-- D を x 軸のまわりに1回転させてできる立体：D の点 (x, y) を x 軸のまわりに角 θ だけ
回転した点 (x, y cos θ, y sin θ) 全体。 -/
def solid (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D n, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- 立体の体積 V_n。 -/
noncomputable def V (n : ℕ) : ℝ := (volume (solid n)).toReal

/-- (1) 正の整数 n に対し，V_n = (π/8)(e^{-2(n-1)π} - e^{-2nπ})。 -/
theorem part1 (n : ℕ) (hn : 1 ≤ n) :
    V n = π / 8 * (exp (-2 * ((n : ℝ) - 1) * π) - exp (-2 * n * π)) := by
  sorry

/-- (2) 無限級数 ∑_{n=1}^∞ V_n の和は π/8。 -/
theorem part2 :
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, V n) atTop (𝓝 (π / 8)) := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem05II
