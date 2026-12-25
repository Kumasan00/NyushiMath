module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/Medicine/Problem02/README.md)

実数の組 (a, b) を `ℝ × ℝ` の点 (a, b) と同一視して図示する。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.Medicine.Problem02

/-- 方程式 (*) の左辺 (a² + b² - 4)x² + 2(a + b - 2)x + 1。 -/
def f (a b x : ℝ) : ℝ := (a ^ 2 + b ^ 2 - 4) * x ^ 2 + 2 * (a + b - 2) * x + 1

/-- 方程式 (*) が x = r を重解としてもつ：(*) の左辺が，0 でない定数 c を用いて c(x - r)² と
因数分解される（x についての恒等式）。 -/
def IsDoubleRoot (a b r : ℝ) : Prop := ∃ c ≠ 0, ∀ x, f a b x = c * (x - r) ^ 2

/-- (2) の対象：方程式 (*) がただ1つの実数解をもつ点 (a, b) の存在範囲。異なる実数解の個数を
数えるので，2重解は1つと数える。x² の係数が 0 の場合も含む。 -/
def region : Set (ℝ × ℝ) := {(a, b) : ℝ × ℝ | {x | f a b x = 0}.encard = 1}

/-- (1) 方程式 (*) が x = 2 を重解としてもつ (a, b) の組は (2, -1/2)，(-1/2, 2)。 -/
theorem part1 : {(a, b) : ℝ × ℝ | IsDoubleRoot a b 2} = {(2, -1 / 2), (-1 / 2, 2)} := by
  sorry

/-- (2) 方程式 (*) がただ1つの実数解をもつ点 (a, b) の存在範囲は，円 a² + b² = 4 と
2直線 a = 2，b = 2 の合併から，2点 (2, 0)，(0, 2) を除いた図形。 -/
theorem part2 :
    region = {(a, b) : ℝ × ℝ | a ^ 2 + b ^ 2 = 4 ∨ a = 2 ∨ b = 2} \ {(2, 0), (0, 2)} := by
  sorry

end NyushiMath.OMPU.Y2026.Medicine.Problem02
