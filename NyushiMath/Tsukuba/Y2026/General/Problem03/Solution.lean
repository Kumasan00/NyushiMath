module

public import Mathlib

/-!
# 筑波大学 2026年度入試 文理共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem03

open MeasureTheory

/-- 関数 f(x) = |x(x + a)|。 -/
def f (a x : ℝ) : ℝ := |x * (x + a)|

/-- 関数 g(x) = -2x。 -/
def g (x : ℝ) : ℝ := -2 * x

/-- y = f(x) のグラフ C。 -/
def C (a : ℝ) : Set (ℝ × ℝ) := {p | p.2 = f a p.1}

/-- y = g(x) のグラフ ℓ。 -/
def ℓ : Set (ℝ × ℝ) := {p | p.2 = g p.1}

/-- P, Q, R は C と ℓ の3つの共有点を，x 座標の大きい方から順に並べたもの。 -/
def IsPQR (a : ℝ) (P Q R : ℝ × ℝ) : Prop :=
  C a ∩ ℓ = {P, Q, R} ∧ R.1 < Q.1 ∧ Q.1 < P.1

/-- C と線分 AB で囲まれる図形：C 上にも線分 AB 上にもない点のうち，C と線分 AB を横切らずに
行ける範囲（C と線分 AB の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は
境界を含む）。 -/
def enclosed (a : ℝ) (A B : ℝ × ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C a ∪ segment ℝ A B ∧
    Bornology.IsBounded (connectedComponentIn (C a ∪ segment ℝ A B)ᶜ p)}

/-- C と線分 AB で囲まれる図形の面積。 -/
noncomputable def area (a : ℝ) (A B : ℝ × ℝ) : ℝ := (volume (enclosed a A B)).toReal

/-- (1) a > 2 のとき，C と ℓ は相異なる3つの共有点を持つ。 -/
theorem part1 {a : ℝ} (ha : 2 < a) : (C a ∩ ℓ).encard = 3 := by
  sorry

/-- a > 2 のとき，C と ℓ の3つの共有点を x 座標の大きい方から順に P, Q, R と名付けられる。 -/
theorem exists_isPQR {a : ℝ} (ha : 2 < a) : ∃ P Q R, IsPQR a P Q R := by
  sorry

/-- (2) S₁ = (a - 2)³/6，S₂ = 4a。 -/
theorem part2 {a : ℝ} (ha : 2 < a) {P Q R : ℝ × ℝ} (h : IsPQR a P Q R) :
    area a P Q = (a - 2) ^ 3 / 6 ∧ area a Q R = 4 * a := by
  sorry

/-- (3) 2 < a ≤ 8 のとき，S₁ - S₂ のとりうる値の範囲は -8 - 16√2/3 ≤ S₁ - S₂ ≤ 4。 -/
theorem part3 (s : ℝ) :
    (∃ a, 2 < a ∧ a ≤ 8 ∧ ∃ P Q R, IsPQR a P Q R ∧ area a P Q - area a Q R = s) ↔
      s ∈ Set.Icc (-8 - 16 * √2 / 3) 4 := by
  sorry

end NyushiMath.Tsukuba.Y2026.General.Problem03
