module

public import Mathlib

/-!
# 京都大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem03

/-- f(x) = x² log x（問題文では x > 1/√e で定義）。 -/
noncomputable def f (x : ℝ) : ℝ := x ^ 2 * Real.log x

/-- g(x) = x² log x - 1/(1 + 2 log x)（問題文では x > 1/√e で定義）。 -/
noncomputable def g (x : ℝ) : ℝ := x ^ 2 * Real.log x - 1 / (1 + 2 * Real.log x)

/-- 直線 l_t：点 (t, g(t)) を通り，曲線 y = f(x) の点 (t, f(t)) における接線に垂直な直線。
ベクトル (X - t, Y - g(t)) が接線の方向ベクトル (1, f'(t)) と直交する点 (X, Y) 全体。 -/
noncomputable def l (t : ℝ) : Set (ℝ × ℝ) :=
  {X | (X.1 - t) * 1 + (X.2 - g t) * deriv f t = 0}

/-- t > 0 のとき f'(t) = 2t log t + t。 -/
theorem deriv_f {t : ℝ} (ht : 0 < t) : deriv f t = 2 * t * Real.log t + t := by
  sorry

/-- t > 1/√e のとき，l_t と x 軸の交点はただ1つで，その x 座標は p(t) = t³ log t (1 + 2 log t)。 -/
theorem mem_l_iff {t : ℝ} (ht : 1 / Real.sqrt (Real.exp 1) < t) (x : ℝ) :
    (x, 0) ∈ l t ↔ x = t ^ 3 * Real.log t * (1 + 2 * Real.log t) := by
  sorry

/-- p'(t) = t² (6 log t + 1)(log t + 1)。 -/
theorem hasDerivAt_p {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ t ^ 3 * Real.log t * (1 + 2 * Real.log t))
      (t ^ 2 * (6 * Real.log t + 1) * (Real.log t + 1)) t := by
  sorry

/-- 1/√e < t ≤ e において p(t) ≥ -1/(9√e)（等号は t = e^(-1/6)）。 -/
theorem p_ge {t : ℝ} (ht : t ∈ Set.Ioc (1 / Real.sqrt (Real.exp 1)) (Real.exp 1)) :
    -1 / (9 * Real.sqrt (Real.exp 1)) ≤ t ^ 3 * Real.log t * (1 + 2 * Real.log t) := by
  sorry

/-- 1/√e < t ≤ e において p(t) ≤ 3e³（等号は t = e）。 -/
theorem p_le {t : ℝ} (ht : t ∈ Set.Ioc (1 / Real.sqrt (Real.exp 1)) (Real.exp 1)) :
    t ^ 3 * Real.log t * (1 + 2 * Real.log t) ≤ 3 * Real.exp 1 ^ 3 := by
  sorry

/-- p(e^(-1/6)) = -1/(9√e)。 -/
theorem p_exp_neg_one_sixth :
    Real.exp (-1 / 6) ^ 3 * Real.log (Real.exp (-1 / 6)) * (1 + 2 * Real.log (Real.exp (-1 / 6))) =
      -1 / (9 * Real.sqrt (Real.exp 1)) := by
  sorry

/-- p(e) = 3e³。 -/
theorem p_exp_one :
    Real.exp 1 ^ 3 * Real.log (Real.exp 1) * (1 + 2 * Real.log (Real.exp 1)) =
      3 * Real.exp 1 ^ 3 := by
  sorry

/-- p(t) のとりうる値の範囲は -1/(9√e) ≤ p(t) ≤ 3e³。 -/
theorem main (p : ℝ) :
    (∃ t, t ∈ Set.Ioc (1 / Real.sqrt (Real.exp 1)) (Real.exp 1) ∧ (p, 0) ∈ l t) ↔
      p ∈ Set.Icc (-1 / (9 * Real.sqrt (Real.exp 1))) (3 * Real.exp 1 ^ 3) := by
  sorry

end NyushiMath.Kyoto.Y2025.Science.Problem03
