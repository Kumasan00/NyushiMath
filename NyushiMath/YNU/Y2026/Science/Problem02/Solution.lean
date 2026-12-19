module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Science/Problem02/README.md)

ルーレットを 1 回まわした結果は `x : Fin 10` で表し，出た数字は `num x = x + 1` とする。
A を 5 回まわした結果は `ωA : Fin 5 → Fin 10`（`ωA i` は i + 1 回目の結果），B も同様に
`ωB : Fin 5 → Fin 10` で表し，A と B の結果の組 (ωA, ωB)（10¹⁰ 通り）はどれも同様に確からしいとする。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Science.Problem02

open Finset

/-- ルーレットの結果 `x : Fin 10` で出た数字（1 から 10 まで）：x + 1。 -/
def num (x : Fin 10) : ℕ := x + 1

/-- 条件 (ii)：a_{n-1} = a で，A で n 回目に出た数字が A_n = num x のときの a_n。 -/
def stepA (a : ℕ) (x : Fin 10) : ℕ :=
  if ¬5 ∣ num x ∧ a ≤ 3 then a + 2
  else if 5 ∣ num x ∧ a ≤ 4 then a + 1
  else a

/-- 条件 (iii)：b_{n-1} = b で，B で n 回目に出た数字が B_n = num x のときの b_n。 -/
def stepB (b : ℕ) (x : Fin 10) : ℕ :=
  if Odd (num x) ∧ b ≤ 3 then b + 2
  else if Even (num x) ∧ b ≤ 4 then b + 1
  else b

/-- 条件 (i)(ii)：A の結果が ωA のときの a_n（0 ≤ n ≤ 5）。a₀ = 0 から，1 回目から n 回目までの
結果の順に (ii) を適用する。 -/
def a (ωA : Fin 5 → Fin 10) (n : ℕ) : ℕ := ((List.ofFn ωA).take n).foldl stepA 0

/-- 条件 (i)(iii)：B の結果が ωB のときの b_n（0 ≤ n ≤ 5）。b₀ = 0 から，1 回目から n 回目までの
結果の順に (iii) を適用する。 -/
def b (ωB : Fin 5 → Fin 10) (n : ℕ) : ℕ := ((List.ofFn ωB).take n).foldl stepB 0

/-- 条件 (i)：a₀ = 0。 -/
theorem a_zero (ωA : Fin 5 → Fin 10) : a ωA 0 = 0 := rfl

/-- 条件 (ii)：n = 1, 2, 3, 4, 5 に対して，a_n は a_{n-1} と n 回目の結果から (ii) で定まる。 -/
theorem a_succ (ωA : Fin 5 → Fin 10) {n : ℕ} (hn : n < 5) :
    a ωA (n + 1) = stepA (a ωA n) (ωA ⟨n, hn⟩) := by
  sorry

/-- 条件 (i)：b₀ = 0。 -/
theorem b_zero (ωB : Fin 5 → Fin 10) : b ωB 0 = 0 := rfl

/-- 条件 (iii)：n = 1, 2, 3, 4, 5 に対して，b_n は b_{n-1} と n 回目の結果から (iii) で定まる。 -/
theorem b_succ (ωB : Fin 5 → Fin 10) {n : ℕ} (hn : n < 5) :
    b ωB (n + 1) = stepB (b ωB n) (ωB ⟨n, hn⟩) := by
  sorry

/-- 問題文の例の数字 5，3，10，1，5 が出るような A の結果がある。 -/
theorem exists_example : ∃ ωA : Fin 5 → Fin 10, ∀ i, num (ωA i) = ![5, 3, 10, 1, 5] i :=
  ⟨![4, 2, 9, 0, 4], by decide⟩

/-- 問題文の例：A で出た数字が順に 5，3，10，1，5 のとき，a₀ = 0，a₁ = 1，a₂ = 3，a₃ = 4，
a₄ = 4，a₅ = 5。 -/
theorem a_example (ωA : Fin 5 → Fin 10) (hA : ∀ i, num (ωA i) = ![5, 3, 10, 1, 5] i) :
    (a ωA 0, a ωA 1, a ωA 2, a ωA 3, a ωA 4, a ωA 5) = (0, 1, 3, 4, 4, 5) := by
  sorry

/-- A と B を 5 回ずつまわした結果の組 (ωA, ωB)（10¹⁰ 通り，同様に確からしい）のうち，
事象 E を満たすものの割合。 -/
def prob (E : (Fin 5 → Fin 10) → (Fin 5 → Fin 10) → Prop) [∀ ωA ωB, Decidable (E ωA ωB)] : ℚ :=
  #{ω : (Fin 5 → Fin 10) × (Fin 5 → Fin 10) | E ω.1 ω.2} / 10 ^ 10

/-- p_n（n = 3, 4, 5）：a_{n-1} < 5 かつ b_{n-1} < 5 かつ a_n = 5 である確率。 -/
def p (n : ℕ) : ℚ :=
  prob fun ωA ωB ↦ a ωA (n - 1) < 5 ∧ b ωB (n - 1) < 5 ∧ a ωA n = 5

/-- q_n（n = 3, 4, 5）：a_n < 5 かつ b_{n-1} < 5 かつ b_n = 5 である確率。 -/
def q (n : ℕ) : ℚ :=
  prob fun ωA ωB ↦ a ωA n < 5 ∧ b ωB (n - 1) < 5 ∧ b ωB n = 5

/-- (1) の数字 5，2，4，10，1 が出るような A の結果と，7，2，4，1，5 が出るような B の結果が
ある。 -/
theorem exists_part1 : ∃ ωA ωB : Fin 5 → Fin 10,
    (∀ i, num (ωA i) = ![5, 2, 4, 10, 1] i) ∧ ∀ i, num (ωB i) = ![7, 2, 4, 1, 5] i :=
  ⟨![4, 1, 3, 9, 0], ![6, 1, 3, 0, 4], by decide, by decide⟩

/-- (1) A で出た数字が順に 5，2，4，10，1，B で出た数字が順に 7，2，4，1，5 のとき，
(a₁, a₂, a₃, a₄, a₅) = (1, 3, 5, 5, 5)，(b₁, b₂, b₃, b₄, b₅) = (2, 3, 4, 4, 4)。 -/
theorem part1 (ωA ωB : Fin 5 → Fin 10) (hA : ∀ i, num (ωA i) = ![5, 2, 4, 10, 1] i)
    (hB : ∀ i, num (ωB i) = ![7, 2, 4, 1, 5] i) :
    (a ωA 1, a ωA 2, a ωA 3, a ωA 4, a ωA 5) = (1, 3, 5, 5, 5) ∧
      (b ωB 1, b ωB 2, b ωB 3, b ωB 4, b ωB 5) = (2, 3, 4, 4, 4) := by
  sorry

/-- (2) p₃ = 48/125，q₃ = 231/1000。 -/
theorem part2 : p 3 = 48 / 125 ∧ q 3 = 231 / 1000 := by
  sorry

/-- (3) p₄ = 2/25，q₄ = 61/400。 -/
theorem part3 : p 4 = 2 / 25 ∧ q 4 = 61 / 400 := by
  sorry

/-- (4) p₅ = 61/2000，q₅ = 61/1000。 -/
theorem part4 : p 5 = 61 / 2000 ∧ q 5 = 61 / 1000 := by
  sorry

end NyushiMath.YNU.Y2026.Science.Problem02
