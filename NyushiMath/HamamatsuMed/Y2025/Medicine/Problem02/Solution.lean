module

public import Mathlib

/-!
# 浜松医科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2025/Medicine/Problem02/README.md)

振る回数に上限がないので，さいころを振り続けた結果を無限列 `ω : ℕ → Fin 6` で表す。`ω i` は
i + 1 回目の結果で，出た目は `ω i + 1`。
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2025.Medicine.Problem02

open MeasureTheory
open scoped ENNReal

/-! ### 問題の設定 -/

/-- さいころを振り続けた結果 ω の確率：各回は独立で，1 から 6 までの目がすべて同じ確率で出る。 -/
noncomputable def P : Measure (ℕ → Fin 6) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.uniformOn Set.univ

/-- s 回振ったあとの，続く n 回の目を順に並べた列。 -/
def rolls (ω : ℕ → Fin 6) (s n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n ↦ (ω (s + i) : ℕ) + 1

/-- さいころを使って数を得る方法：これまでに出た目の列を見て，数 k を得て終える（`some k`）か，
もう1回振る（`none`）かを決める規則。振る回数に上限はない。 -/
abbrev Method : Type := List ℕ → Option ℕ

/-- s 回振ったあとから方法 M を始めると，ちょうど n 回振ったところで終わり，数 k が得られる。 -/
def Yields (M : Method) (ω : ℕ → Fin 6) (s n k : ℕ) : Prop :=
  M (rolls ω s n) = some k ∧ ∀ j < n, M (rolls ω s j) = none

/-- (1)(2) の条件：方法 M で，1 から n までの n 通りの数をどれも同じ確率 1/n で得ることができる。 -/
def IsFair (M : Method) (n : ℕ) : Prop :=
  ∀ k ∈ Set.Icc 1 n, P {ω | ∃ j, Yields M ω 0 j k} = 1 / (n : ℝ≥0∞)

/-- 方法 M をくり返して L 個の数を求めると，順に a_1, …, a_L が得られる（i + 1 個目の数は，
s i 回振ったあとから始めて得る）。 -/
def YieldsSeq (M : Method) (ω : ℕ → Fin 6) {L : ℕ} (a : Fin L → ℕ) : Prop :=
  ∃ s : ℕ → ℕ, s 0 = 0 ∧ ∀ i : Fin L, ∃ j, Yields M ω (s i) j (a i) ∧ s (i + 1) = s i + j

/-- x_i² + y_i² ≦ n² を満たす i の個数（n = N = 100 なら (3) の個数）。 -/
def count (n : ℕ) {N : ℕ} (x y : Fin N → ℕ) : ℕ :=
  Finset.card {i | x i ^ 2 + y i ^ 2 ≤ n ^ 2}

/-- 1 から n までの数を得る方法 M で 2N 個の数を求め，順に x_1, …, x_N，y_1, …, y_N とするとき，
f(x, y) の期待値：（値）×（その確率）の和。 -/
noncomputable def expectation (M : Method) (n N : ℕ) (f : (Fin N → ℕ) → (Fin N → ℕ) → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset fun _ : Fin N ↦ Finset.Icc 1 n,
    ∑ y ∈ Fintype.piFinset fun _ : Fin N ↦ Finset.Icc 1 n,
      f x y * P.real {ω | YieldsSeq M ω (Fin.append x y)}

/-- 個数を N で割って 4 倍した値を π の近似値とみるときの，誤差の 2 乗の期待値（小さいほど精度が
よい）。 -/
noncomputable def meanSqError (M : Method) (n N : ℕ) : ℝ :=
  expectation M n N fun x y ↦ (4 * (count n x y / N) - Real.pi) ^ 2

/-! ### 答えの方法 -/

/-- 目の列の先頭から (1) の方法を行い，得た数と，まだ使っていない目の列を返す：2 回の目を順に
a，b とし，6(a - 1) + b が 10 以下ならその数を採用し，それ以外なら 2 回とも振り直す。目が足りなければ
`none`。 -/
def draw : List ℕ → Option (ℕ × List ℕ)
  | a :: b :: l => if 6 * (a - 1) + b ≤ 10 then some (6 * (a - 1) + b, l) else draw l
  | _ => none

/-- (1) の答えの方法。 -/
def method10 : Method := fun l ↦ do
  let (k, _) ← draw l
  return k

/-- (2) の答えの方法：(1) の方法で続けて得た 2 個の数を順に a，b とし，10(a - 1) + b を採用する。 -/
def method100 : Method := fun l ↦ do
  let (a, l) ← draw l
  let (b, _) ← draw l
  return 10 * (a - 1) + b

/-- (4) の答えで使う方法：(1) の方法で続けて得た 3 個の数を順に a，b，c とし，
100(a - 1) + 10(b - 1) + c を採用する。 -/
def method1000 : Method := fun l ↦ do
  let (a, l) ← draw l
  let (b, l) ← draw l
  let (c, _) ← draw l
  return 100 * (a - 1) + 10 * (b - 1) + c

/-! ### 主定理 -/

/-- (1) 2 回振って順に目を a，b とし，6(a - 1) + b が 10 以下ならその数を採用し，それ以外なら
2 回とも振り直す方法で，1 から 10 までの数をどれも同じ確率で得ることができる。 -/
theorem part1 : IsFair method10 10 := by
  sorry

/-- (2) (1) の方法で得た 2 個の数を順に a，b とし，10(a - 1) + b を採用する方法で，1 から 100 までの数を
どれも同じ確率で得ることができる。 -/
theorem part2 : IsFair method100 100 := by
  sorry

/-- (3) 個数を 100 で割って 4 倍した値は，円周率 π の近似値である（誤差の 2 乗の期待値が 0.2² より
小さい）。 -/
theorem part3 : meanSqError method100 100 100 < 0.2 ^ 2 := by
  sorry

/-- (4) (1) の方法で得た 3 個の数 a，b，c から 100(a - 1) + 10(b - 1) + c を作ると，1 から 1000 までの数を
どれも同じ確率で得ることができ，この方法で 1000 組の点 (x_i, y_i) を作って x_i² + y_i² ≦ 1000² を満たす
点の割合を 4 倍すると，(3) より精度のよい π の近似値になる（誤差の 2 乗の期待値が小さい）。 -/
theorem part4 : IsFair method1000 1000 ∧
    meanSqError method1000 1000 1000 < meanSqError method100 100 100 := by
  sorry

end NyushiMath.HamamatsuMed.Y2025.Medicine.Problem02
