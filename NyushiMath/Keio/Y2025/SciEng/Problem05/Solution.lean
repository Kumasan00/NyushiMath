module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 理工学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/SciEng/Problem05/README.md)

L_n(k) は，問題文の条件を満たす関数 `L : ℕ → ℕ → ℝ` の値 `L n k` で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.SciEng.Problem05

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 A(x, 0)。 -/
noncomputable def A (x : ℝ) : Plane := !₂[x, 0]

/-- 点 B(x, y)。 -/
noncomputable def B (x y : ℝ) : Plane := !₂[x, y]

/-- 点 C(0, y)。 -/
noncomputable def C (y : ℝ) : Plane := !₂[0, y]

/-- 条件：B は単位円周上にあり，x > 0，y > 0。 -/
def Cond (x y : ℝ) : Prop := B x y ∈ Metric.sphere (0 : Plane) 1 ∧ 0 < x ∧ 0 < y

/-- L_n(k) の条件：2 以上の整数 n と k = 1, 2, …, n - 1 に対して，L_n(k) は x = k/n のときの
線分 AB と BC の短い方の長さである。 -/
def IsL (L : ℕ → ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ k ∈ Set.Ico 1 n, ∃ x y : ℝ, x = k / n ∧ Cond x y ∧
    L n k = min (dist (A x) (B x y)) (dist (B x y) (C y))

/-- L_n(k)（k = 1, 2, …, n - 1）が最大となる k の値の集合。 -/
def maximizers (L : ℕ → ℕ → ℝ) (n : ℕ) : Set ℕ :=
  {k | k ∈ Set.Ico 1 n ∧ IsMaxOn (L n) (Set.Ico 1 n) k}

/-- L_n(k) が最大となる k の値が 2 個あり，そのうち大きい方の値が m である。 -/
def HasTwoMaximizers (L : ℕ → ℕ → ℝ) (n m : ℕ) : Prop :=
  (maximizers L n).encard = 2 ∧ IsGreatest (maximizers L n) m

/-- L_n(k) の条件を満たす L が存在する（x = k/n のとき，B が単位円周上にあり y > 0 となる y が
ある）。 -/
theorem exists_isL : ∃ L, IsL L := by
  sorry

/-- L_a(k) が最大となる k の値が 2 個ある 2 以上の整数 a が存在する（a = 5，m = 4）。 -/
theorem exists_hasTwoMaximizers {L : ℕ → ℕ → ℝ} (hL : IsL L) :
    ∃ a m, 2 ≤ a ∧ HasTwoMaximizers L a m := by
  sorry

/-- (ヌ) AB = BC となる x の値は 1/√2。 -/
theorem part1 (x : ℝ) :
    (∃ y, Cond x y ∧ dist (A x) (B x y) = dist (B x y) (C y)) ↔ x = 1 / √2 := by
  sorry

/-- (ネ) L_4(k)（k = 1, 2, 3）の最大値は √7/4。 -/
theorem part2 {L : ℕ → ℕ → ℝ} (hL : IsL L) : IsGreatest (L 4 '' Set.Ico 1 4) (√7 / 4) := by
  sorry

/-- (ノ)(ハ) L_5(k) が最大となる k の値は 3 と 4 の 2 個。 -/
theorem part3 {L : ℕ → ℕ → ℝ} (hL : IsL L) : maximizers L 5 = {3, 4} := by
  sorry

/-- (ヒ) L_a(k) が最大となる k の値が 2 個あるとき，大きい方は m = (1 + √(2a² - 1))/2，
(フ) そのとき b = 3a + 4m - 2 とおくと，L_b(k) が最大となる k の値も 2 個あり，大きい方は
2a + 3m - 1（a ≧ 2 なので，自然数の引き算で切り捨ては起きない）。 -/
theorem part4 {L : ℕ → ℕ → ℝ} (hL : IsL L) {a m : ℕ} (ha : 2 ≤ a)
    (h : HasTwoMaximizers L a m) :
    (m : ℝ) = (1 + √(2 * a ^ 2 - 1)) / 2 ∧
      HasTwoMaximizers L (3 * a + 4 * m - 2) (2 * a + 3 * m - 1) := by
  sorry

end NyushiMath.Keio.Y2025.SciEng.Problem05
