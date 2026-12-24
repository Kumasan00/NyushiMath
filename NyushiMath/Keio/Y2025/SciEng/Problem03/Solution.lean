module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 理工学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/SciEng/Problem03/README.md)

さいころを n 回投げた結果を `ω : Fin n → Fin 6` で表す（`ω i` は i + 1 回目の結果で，出た目は
`ω i + 1`）。6ⁿ 通りの結果はどれも同様に確からしい。P と Q の距離が 2 となったらそれ以降は
投げないので，「n 回さいころを投げて…となる確率」は，6ⁿ 通りのうち，n 回目より前に距離が 2 と
なることがなく，かつ n 回目のあとに…となっているものの割合とする。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.SciEng.Problem03

open Finset

/-- さいころの目：`Fin 6` の d = 0，1，…，5 が目 1，2，…，6 を表す。 -/
def eye (d : Fin 6) : ℕ := d + 1

/-- k 回目のあとの P の位置：原点を出発し，偶数の目が出るたびに正の向きに 1 だけ動く。 -/
def posP {n : ℕ} (ω : Fin n → Fin 6) (k : ℕ) : ℤ :=
  ∑ i : Fin n with i.val < k, if Even (eye (ω i)) then 1 else 0

/-- k 回目のあとの Q の位置：原点を出発し，5 または 6 の目が出るたびに正の向きに 1 だけ動く。 -/
def posQ {n : ℕ} (ω : Fin n → Fin 6) (k : ℕ) : ℤ :=
  ∑ i : Fin n with i.val < k, if eye (ω i) = 5 ∨ eye (ω i) = 6 then 1 else 0

/-- k 回目のあとの P と Q の距離。 -/
def distPQ {n : ℕ} (ω : Fin n → Fin 6) (k : ℕ) : ℤ := |posP ω k - posQ ω k|

/-- n 回目までさいころを投げる：n 回目より前に，P と Q の距離が 2 となって投げるのをやめることが
ない。 -/
def Thrown {n : ℕ} (ω : Fin n → Fin 6) : Prop := ∀ k < n, distPQ ω k ≠ 2

instance {n : ℕ} : DecidablePred (Thrown (n := n)) := fun _ ↦ by unfold Thrown; infer_instance

/-- 事象 E の確率：n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち E を満たすものの
割合。 -/
noncomputable def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℝ :=
  #{ω | E ω} / 6 ^ n

/-- n 回さいころを投げて P と Q の距離が（初めて）2 となる確率 p_n。 -/
noncomputable def p (n : ℕ) : ℝ := prob n fun ω ↦ Thrown ω ∧ distPQ ω n = 2

/-- n 回さいころを投げて，P が Q よりも正の向きに 1 だけ進んでいる確率 x_n。 -/
noncomputable def x (n : ℕ) : ℝ := prob n fun ω ↦ Thrown ω ∧ posP ω n = posQ ω n + 1

/-- n 回さいころを投げて，P と Q が同じ位置にある確率 y_n。 -/
noncomputable def y (n : ℕ) : ℝ := prob n fun ω ↦ Thrown ω ∧ posP ω n = posQ ω n

/-- n 回さいころを投げて，Q が P よりも正の向きに 1 だけ進んでいる確率 z_n。 -/
noncomputable def z (n : ℕ) : ℝ := prob n fun ω ↦ Thrown ω ∧ posQ ω n = posP ω n + 1

/-- (3) の対象：関係式 z_{n+1} + αy_{n+1} = β(z_n + αy_n) をすべての n ≧ 1 で満たす定数の組
(α, β)。 -/
def constPairs : Set (ℝ × ℝ) :=
  {(α, β) | ∀ n ≥ 1, z (n + 1) + α * y (n + 1) = β * (z n + α * y n)}

/-- (1) (シ) p₂ = 5/36。 -/
theorem part1 : p 2 = 5 / 36 := by
  sorry

/-- (2) (ス) 1/6，(セ) 1/2，(ソ) 1/3，(タ) 2：
y_{n+1} = (1/6)x_n + (1/2)y_n + (1/3)z_n，x_n = 2z_n。
x_n = 2z_n なので，この等式を満たす係数は1通りではない。(ス)(セ)(ソ) には，P と Q の位置関係ごとに，
次の1回で同じ位置になる確率を答える。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    y (n + 1) = 1 / 6 * x n + 1 / 2 * y n + 1 / 3 * z n ∧ x n = 2 * z n := by
  sorry

/-- (3) (チ)(ツ) 関係式を満たす定数の組 (α, β) は (1/2, 5/6) と (-1/2, 1/6) の 2 組。 -/
theorem part3 : constPairs = {(1 / 2, 5 / 6), (-1 / 2, 1 / 6)} := by
  sorry

/-- (4) (テ) p_n = (5/24){(5/6)ⁿ⁻¹ - (1/6)ⁿ⁻¹}。 -/
theorem part4 (n : ℕ) (hn : 1 ≤ n) :
    p n = 5 / 24 * ((5 / 6) ^ (n - 1) - (1 / 6) ^ (n - 1)) := by
  sorry

end NyushiMath.Keio.Y2025.SciEng.Problem03
