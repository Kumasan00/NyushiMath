module

public import Mathlib

/-!
# 筑波大学 2025年度入試 文理共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem02

/-- 関数 f(x) = x³ - x + p。(2) で方程式 f(x) = 0 の虚数解を扱うため，実数でも複素数でも
使えるように環 R 上で定義する。 -/
def f {R : Type*} [CommRing R] (p x : R) : R := x ^ 3 - x + p

/-- (2)(3) の設定：p は正の実数，a，b，c は実数で c > 0，a，b + ci，b - ci は方程式
f(x) = 0 の解。 -/
def Setting (p a b c : ℝ) : Prop :=
  0 < p ∧ 0 < c ∧ f (p : ℂ) a = 0 ∧ f (p : ℂ) (b + c * Complex.I) = 0 ∧
    f (p : ℂ) (b - c * Complex.I) = 0

/-- (1) 正の実数 p について，方程式 f(x) = 0 がただ1つの実数解をもつのは p > 2√3/9 のとき
である。 -/
theorem part1 (p : ℝ) (hp : 0 < p) : {x : ℝ | f p x = 0}.encard = 1 ↔ 2 * √3 / 9 < p := by
  sorry

/-- (2) a = -2b，c = √(3b² - 1)，p = 2b(4b² - 1) であり，b のとりうる値の範囲は b > 1/√3
である。 -/
theorem part2 :
    (∀ p a b c : ℝ, Setting p a b c →
      a = -2 * b ∧ c = √(3 * b ^ 2 - 1) ∧ p = 2 * b * (4 * b ^ 2 - 1)) ∧
    ∀ b : ℝ, (∃ p a c : ℝ, Setting p a b c) ↔ 1 / √3 < b := by
  sorry

/-- (3) (2) の b，c について，少なくともどちらか一方は整数でない。 -/
theorem part3 {p a b c : ℝ} (h : Setting p a b c) : (¬∃ m : ℤ, b = m) ∨ ¬∃ n : ℤ, c = n := by
  sorry

end NyushiMath.Tsukuba.Y2025.General.Problem02
