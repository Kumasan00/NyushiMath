module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 社会科学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SocialSciences/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SocialSciences.Problem03

open Real

/-- 関数 f(θ) = cos 2θ - √3 sin 2θ + 4 cos(θ/2)(sin(θ/2) - √3 cos(θ/2)) + 2√3。 -/
noncomputable def f (θ : ℝ) : ℝ :=
  cos (2 * θ) - √3 * sin (2 * θ) + 4 * cos (θ / 2) * (sin (θ / 2) - √3 * cos (θ / 2)) + 2 * √3

/-- (1) の k = sin θ - √3 cos θ。 -/
noncomputable def k (θ : ℝ) : ℝ := sin θ - √3 * cos θ

/-- (3) の対象：θ の方程式 f(θ) = ak の 0 ≦ θ ≦ π における解全体。 -/
def solutions (a : ℝ) : Set ℝ := {θ ∈ Set.Icc 0 π | f θ = a * k θ}

/-- (1) 0 ≦ θ ≦ π のとき f(θ) = k² + 2k - 2 で，k のとりうる値の範囲は -√3 ≦ k ≦ 2。 -/
theorem part1 :
    (∀ θ ∈ Set.Icc 0 π, f θ = k θ ^ 2 + 2 * k θ - 2) ∧
      k '' Set.Icc 0 π = Set.Icc (-√3) 2 := by
  sorry

/-- (2) 0 ≦ θ ≦ π における f(θ) の最大値は 6 で，そのときの θ は 5π/6，最小値は -3 で，
そのときの θ は π/6。 -/
theorem part2 :
    IsGreatest (f '' Set.Icc 0 π) 6 ∧ {θ ∈ Set.Icc 0 π | f θ = 6} = {5 * π / 6} ∧
      IsLeast (f '' Set.Icc 0 π) (-3) ∧ {θ ∈ Set.Icc 0 π | f θ = -3} = {π / 6} := by
  sorry

/-- (3) 0 < a ≦ 3 のとき，方程式 f(θ) = ak の解の個数は，0 < a < (6 - √3)/3 なら 1，
(6 - √3)/3 ≦ a < (6 + √3)/3 なら 2，(6 + √3)/3 ≦ a < 3 なら 3，a = 3 なら 2。 -/
theorem part3 (a : ℝ) (ha₀ : 0 < a) (ha₃ : a ≤ 3) :
    (solutions a).encard =
      if a < (6 - √3) / 3 then 1 else if a < (6 + √3) / 3 then 2 else if a < 3 then 3 else 2 := by
  sorry

end NyushiMath.Waseda.Y2025.SocialSciences.Problem03
