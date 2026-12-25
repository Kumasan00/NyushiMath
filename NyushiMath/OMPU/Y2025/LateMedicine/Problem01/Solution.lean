module

public import Mathlib

/-!
# 大阪医科薬科大学 2025年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/LateMedicine/Problem01/README.md)

(2) の点 A₁，A₂，… と B₁，B₂，… を `A B : ℕ → ℝ × ℝ` の `A 1`，`A 2`，… と `B 1`，`B 2`，… で，
数列 {a_n}，{b_n} も `ℕ → ℝ` の番号 1 以降で表す（番号 0 の値は使わない）。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.LateMedicine.Problem01

open Filter Real Set Topology

/-- 関数 f(x) = (1/2)(x + 9/x)（定義域は x ≠ 0）。 -/
noncomputable def f (x : ℝ) : ℝ := 1 / 2 * (x + 9 / x)

/-- 曲線 C: y = f(x)（x ≠ 0）。 -/
def C : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∧ p.2 = f p.1}

/-- 直線 y = (1/2)x。 -/
def L : Set (ℝ × ℝ) := {p | p.2 = 1 / 2 * p.1}

/-- 点 P を通り y 軸に平行な直線。 -/
def vertical (P : ℝ × ℝ) : Set (ℝ × ℝ) := {p | p.1 = P.1}

/-- C 上の点 P における C の接線：P を通り，傾きが微分係数 f'(P の x 座標) の直線。 -/
noncomputable def tangent (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = deriv f P.1 * (p.1 - P.1) + P.2}

/-- (2) の点の定め方：A₁(1, f(1)) で，n = 1，2，3，… に対して，A_n を通り y 軸に平行な直線と
直線 y = (1/2)x との交点が B_n，B_n から C に引いた接線の接点が A_{n+1}（A_{n+1} は C 上の点で，
そこでの C の接線が B_n を通る）。 -/
def Setting (A B : ℕ → ℝ × ℝ) : Prop :=
  A 1 = (1, f 1) ∧ ∀ n ≥ 1,
    vertical (A n) ∩ L = {B n} ∧ A (n + 1) ∈ C ∧ B n ∈ tangent (A (n + 1))

/-- (2)(i) の数列 {a_n}：A_n(a_n, f(a_n))（n = 1，2，3，…）。 -/
def IsSeqA (A : ℕ → ℝ × ℝ) (a : ℕ → ℝ) : Prop := ∀ n ≥ 1, A n = (a n, f (a n))

/-- (2)(ii) の数列 b_n = (log₂ a_{2n})(log₂ a_{2n+2})。 -/
noncomputable def b (a : ℕ → ℝ) (n : ℕ) : ℝ := logb 2 (a (2 * n)) * logb 2 (a (2 * n + 2))

/-- (2) の条件を満たす点列 A_n，B_n と数列 {a_n} が存在する。 -/
theorem exists_setting : ∃ A B a, Setting A B ∧ IsSeqA A a := by
  sorry

/-- (1) f は x < -3 と x > 3 で増加，-3 < x < 0 と 0 < x < 3 で減少し，極大となるのは x = -3 だけで
極大値は -3，極小となるのは x = 3 だけで極小値は 3。x → +0 で f(x) → ∞，x → -0 で f(x) → -∞
（漸近線 x = 0），x → ±∞ で f(x) - x/2 → 0（漸近線 y = x/2）。C は原点に関して対称である。 -/
theorem part1 :
    StrictMonoOn f (Iio (-3)) ∧ StrictAntiOn f (Ioo (-3) 0) ∧
      StrictAntiOn f (Ioo 0 3) ∧ StrictMonoOn f (Ioi 3) ∧
      {x | x ≠ 0 ∧ IsLocalMax f x} = {-3} ∧ f (-3) = -3 ∧
      {x | x ≠ 0 ∧ IsLocalMin f x} = {3} ∧ f 3 = 3 ∧
      Tendsto f (𝓝[>] 0) atTop ∧ Tendsto f (𝓝[<] 0) atBot ∧
      Tendsto (fun x ↦ f x - x / 2) atTop (𝓝 0) ∧ Tendsto (fun x ↦ f x - x / 2) atBot (𝓝 0) ∧
      (∀ p, p ∈ C ↔ -p ∈ C) := by
  sorry

/-- (2)(i) a_{n+1} = a_n/2 であり，一般項は a_n = 2^{1-n}（n = 1，2，3，…）。 -/
theorem part2_1 {A B : ℕ → ℝ × ℝ} {a : ℕ → ℝ} (h : Setting A B) (ha : IsSeqA A a) :
    (∀ n ≥ 1, a (n + 1) = a n / 2) ∧ ∀ n ≥ 1, a n = 2 ^ (1 - (n : ℤ)) := by
  sorry

/-- (2)(ii) 無限級数 Σ_{n=1}^∞ 1/b_n の和は 1/2。 -/
theorem part2_2 {A B : ℕ → ℝ × ℝ} {a : ℕ → ℝ} (h : Setting A B) (ha : IsSeqA A a) :
    HasSum (fun n : ℕ ↦ 1 / b a (n + 1)) (1 / 2) := by
  sorry

end NyushiMath.OMPU.Y2025.LateMedicine.Problem01
