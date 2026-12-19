module

public import Mathlib

/-!
# 筑波大学 2025年度入試 文理共通 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem05

open Real Set Filter Topology

/-- 関数 f(x) = sin(log x)/x（x > 1 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := sin (log x) / x

/-- (1) x > 1 で f'(x) = (cos(log x) - sin(log x))/x²，f''(x) = (sin(log x) - 3cos(log x))/x³。 -/
theorem part1 (x : ℝ) (hx : 1 < x) :
    deriv f x = (cos (log x) - sin (log x)) / x ^ 2 ∧
      deriv (deriv f) x = (sin (log x) - 3 * cos (log x)) / x ^ 3 := by
  sorry

/-- (2) の極大値をとる x：f が x で極大値をとり，e^{2(n-1)π} < x < e^{2nπ}。 -/
def IsMaxPoint (n : ℕ) (x : ℝ) : Prop :=
  IsLocalMax f x ∧ x ∈ Ioo (exp (2 * ((n : ℝ) - 1) * π)) (exp (2 * n * π))

/-- (2) の極小値をとる x：f が x で極小値をとり，e^{2(n-1)π} < x < e^{2nπ}。 -/
def IsMinPoint (n : ℕ) (x : ℝ) : Prop :=
  IsLocalMin f x ∧ x ∈ Ioo (exp (2 * ((n : ℝ) - 1) * π)) (exp (2 * n * π))

/-- (2) 正の整数 n に対し，f が極大値をとる x で e^{2(n-1)π} < x < e^{2nπ} となるものは
ただ1つ存在し，極小値をとる x で e^{2(n-1)π} < x < e^{2nπ} となるものもただ1つ存在する。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : (∃! x, IsMaxPoint n x) ∧ ∃! x, IsMinPoint n x := by
  sorry

/-- (3) の αₙ，βₙ（n = 1, 2, 3, …）はとれる。 -/
theorem exists_alpha_beta :
    ∃ α β : ℕ → ℝ, (∀ n, 1 ≤ n → IsMaxPoint n (α n)) ∧ ∀ n, 1 ≤ n → IsMinPoint n (β n) := by
  sorry

/-- (3) S = ∑_{n=1}^∞ f''(αₙ)，T = ∑_{n=1}^∞ f''(βₙ) はともに収束して 0 でなく，
(1/π){log|S| - log|T|} = 3。 -/
theorem part3 (α β : ℕ → ℝ) (hα : ∀ n, 1 ≤ n → IsMaxPoint n (α n))
    (hβ : ∀ n, 1 ≤ n → IsMinPoint n (β n)) :
    ∃ S T : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, deriv (deriv f) (α n)) atTop (𝓝 S) ∧
      Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, deriv (deriv f) (β n)) atTop (𝓝 T) ∧
      S ≠ 0 ∧ T ≠ 0 ∧ 1 / π * (log |S| - log |T|) = 3 := by
  sorry

end NyushiMath.Tsukuba.Y2025.General.Problem05
