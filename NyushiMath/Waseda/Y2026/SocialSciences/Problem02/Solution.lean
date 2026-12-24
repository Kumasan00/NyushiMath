module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 社会科学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SocialSciences/Problem02/README.md)

さいころの 6 つの面を `Fin 6` で表し，面 d に書かれた目を `eye d` とする。さいころを n 回投げた結果は
`ω : Fin n → Fin 6` で表す（`ω i` は i + 1 回目に出た面）。6ⁿ 通りの結果はどれも同様に確からしい。

(3) は投げる回数に上限がないので，0 以外の目が出たあとも投げ続けるとみて，結果を無限列
`ω : ℕ → Fin 6` で表す（`ω i` は i + 1 回目に出た面）。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SocialSciences.Problem02

open Finset MeasureTheory

/-- さいころの面 d に書かれた目：3つの面に 0，2つの面に 1，1つの面に 2。 -/
def eye : Fin 6 → ℕ := ![0, 0, 0, 1, 1, 2]

/-- n 回投げた結果が ω のとき，目 a が出た回数。 -/
def count {n : ℕ} (ω : Fin n → Fin 6) (a : ℕ) : ℕ := #{i | eye (ω i) = a}

/-- (1) の対象：n 回投げたときの 0，1，2 の目が出た回数の組 (x, y, z) のうち，y ≧ z となるもの全体。 -/
def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {t ∈ univ.image fun ω : Fin n → Fin 6 ↦ (count ω 0, count ω 1, count ω 2) | t.2.1 ≥ t.2.2}

open scoped Classical in
/-- 事象 E の確率：n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち E を満たすものの
割合。 -/
noncomputable def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) : ℚ := #{ω | E ω} / 6 ^ n

/-- さいころを投げ続けた結果 ω の確率：各回は独立で，6つの面がすべて同じ確率で出る。 -/
noncomputable def P : Measure (ℕ → Fin 6) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.uniformOn Set.univ

/-- i + 1 回目に初めて 0 以外の目が出る。 -/
def FirstNonzero (ω : ℕ → Fin 6) (i : ℕ) : Prop :=
  eye (ω i) ≠ 0 ∧ ∀ j < i, eye (ω j) = 0

/-- (1) y ≧ z となる組 (x, y, z) の総数は，n が奇数のとき (n + 1)(n + 3)/4，n が偶数のとき
(n + 2)²/4。 -/
theorem part1 (n : ℕ) :
    (Odd n → (#(triples n) : ℚ) = (n + 1) * (n + 3) / 4) ∧
      (Even n → (#(triples n) : ℚ) = (n + 2) ^ 2 / 4) := by
  sorry

/-- (2) n 回投げたとき，出た目の最大値が 1 となる確率は (5/6)ⁿ - (1/2)ⁿ。 -/
theorem part2 (n : ℕ) :
    prob n (fun ω ↦ IsGreatest (Set.range fun i ↦ eye (ω i)) 1) = (5 / 6) ^ n - (1 / 2) ^ n := by
  sorry

/-- (3) 奇数回目に初めて 0 以外の目が出て，その目が 2 である確率は 2/9。 -/
theorem part3 :
    P.real {ω | ∃ i, Odd (i + 1) ∧ FirstNonzero ω i ∧ eye (ω i) = 2} = 2 / 9 := by
  sorry

end NyushiMath.Waseda.Y2026.SocialSciences.Problem02
