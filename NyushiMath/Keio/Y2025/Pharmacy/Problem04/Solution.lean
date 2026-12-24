module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 薬学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Pharmacy/Problem04/README.md)

当たりくじが出るまでの回数に上限がないので，くじを引き続けた結果を無限列 `ω : ℕ → Fin 9` で表す。
`ω i` は i + 1 回目に引いたくじ。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Pharmacy.Problem04

open MeasureTheory Filter
open scoped Topology

/-- くじを引き続けた結果 ω の確率：各回は独立で，9 本のくじがすべて同じ確率で引かれる。 -/
noncomputable def P : Measure (ℕ → Fin 9) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.uniformOn Set.univ

/-- くじ c は当たりくじ（9 本のうち 0，1，2 の 3 本）。 -/
def IsWin (c : Fin 9) : Prop := c < 3

/-- n 回目の試行で当たりくじが出る：n 回目が当たりくじで，それより前の回はどれも当たりくじでない
（当たりくじが出たら試行を終えるので，初めて当たりくじが出る回）。 -/
def WinsAt (ω : ℕ → Fin 9) (n : ℕ) : Prop :=
  ∃ i, n = i + 1 ∧ IsWin (ω i) ∧ ∀ j < i, ¬IsWin (ω j)

/-- n 回目に得られる得点の期待値 E_n：n 回目の試行で当たりくじが出た場合の得点 50n と，その確率の積
（それ以外の場合，n 回目に得られる得点は 0）。 -/
noncomputable def E (n : ℕ) : ℝ := 50 * n * P.real {ω | WinsAt ω n}

/-- (1) (ノ) 5 回目までに当たりくじが出る確率は 211/243。 -/
theorem part1 : P.real {ω | ∃ n ≤ 5, WinsAt ω n} = 211 / 243 := by
  sorry

/-- (2) (ハ) E_n / E_{n+1} = 10/7 となるのは n = 20 のとき。 -/
theorem part2 {n : ℕ} (hn : 1 ≤ n) : E n / E (n + 1) = 10 / 7 ↔ n = 20 := by
  sorry

/-- (3) (ヒ) n → ∞ のとき E_n / E_{n+1} → 3/2。 -/
theorem part3 : Tendsto (fun n ↦ E n / E (n + 1)) atTop (𝓝 (3 / 2)) := by
  sorry

/-- (4) (フ) E_1 + E_2 + … + E_n = 150 - 50(n + 3)(2/3)ⁿ，(ヘ) E_1 + E_2 + … = 150。 -/
theorem part4 :
    (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, E k = 150 - 50 * (n + 3) * (2 / 3) ^ n) ∧
      HasSum (fun k ↦ E (k + 1)) 150 := by
  sorry

end NyushiMath.Keio.Y2025.Pharmacy.Problem04
