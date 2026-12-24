module

public import Mathlib

/-!
# 東京理科大学 2026年度入試 理学部第一部 学部共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2026/SciCommon/Problem01/README.md)

(3) では，さいころを 3 回投げた結果を `ω : Fin 3 → Fin 6` で表し，`ω 0`，`ω 1`，`ω 2` を順に 1，2，3 回目の
結果とする。
-/

@[expose] public section

namespace NyushiMath.TUS.Y2026.SciCommon.Problem01

open Finset EuclideanGeometry Real

/-- 方程式 ① の左辺 3 sin x - sin 3x - k cos² x + 4。 -/
noncomputable def lhs (k x : ℝ) : ℝ := 3 * sin x - sin (3 * x) - k * cos x ^ 2 + 4

/-- (1) の f(t) = 4t³ + kt² - k + 4（(ア)(イ) の値を代入）。 -/
def f (k t : ℝ) : ℝ := 4 * t ^ 3 + k * t ^ 2 - k + 4

/-- 方程式 ① の解の全体：0 ≦ x < 2π の範囲で ① を満たす x。 -/
def solutions (k : ℝ) : Set ℝ := {x ∈ Set.Ico 0 (2 * π) | lhs k x = 0}

/-- (2) の点 A(2 + 4i)。 -/
noncomputable def A : ℂ := 2 + 4 * Complex.I

/-- △PQR が直角三角形：3つの角のどれかが直角。 -/
def IsRight (P Q R : ℂ) : Prop := ∠ R P Q = π / 2 ∨ ∠ P Q R = π / 2 ∨ ∠ Q R P = π / 2

/-- △PQR が二等辺三角形：3辺のうちどれか2辺の長さが等しい。 -/
def IsIsosceles (P Q R : ℂ) : Prop :=
  dist P Q = dist P R ∨ dist Q R = dist Q P ∨ dist R P = dist R Q

/-- (2) の対象：直線 OA 上になく，△OAB が直角二等辺三角形（直角三角形かつ二等辺三角形）となる
点 B の全体。 -/
def pointsB : Set ℂ := {B | B ∉ line[ℝ, 0, A] ∧ IsRight 0 A B ∧ IsIsosceles 0 A B}

/-- さいころの目：`i : Fin 6` は目 i + 1 を表す。 -/
def face (i : Fin 6) : ℕ := (i : ℕ) + 1

/-- (3) の d = log a - b log c（a，b，c は順に 1，2，3 回目に出た目の数，log は自然対数）。 -/
noncomputable def d (ω : Fin 3 → Fin 6) : ℝ := log (face (ω 0)) - face (ω 1) * log (face (ω 2))

open scoped Classical in
/-- 事象 E の確率：さいころを 3 回投げた結果の 6³ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
noncomputable def prob (E : (Fin 3 → Fin 6) → Prop) : ℚ := #{ω | E ω} / 6 ^ 3

/-- (1) (ア)(イ) t = sin x とおくと，方程式 ① の左辺は f(t) = 4t³ + kt² - k + 4 と表される。
(ウ)(エ) f(-1) = 0，f(1) = 8。(オ) -1 < t < 1 の範囲で f(t) が極大となるのは t = -k/6 のとき。
(カ)(キ) 同じ範囲で極小となるのは t = 0 のときで，極小値は -k + 4。(ク)～(サ) 方程式 ① の異なる解の
個数は，0 < k < 4 のとき 1 個，k = 4 のとき 3 個，4 < k < 6 のとき 5 個。 -/
theorem part1 {k : ℝ} (hk₀ : 0 < k) (hk₆ : k < 6) :
    (∀ x, lhs k x = 4 * sin x ^ 3 + k * sin x ^ 2 - k + 4) ∧
      f k (-1) = 0 ∧ f k 1 = 8 ∧
      {t ∈ Set.Ioo (-1) 1 | IsLocalMax (f k) t} = {-(k / 6)} ∧
      {t ∈ Set.Ioo (-1) 1 | IsLocalMin (f k) t} = {0} ∧ f k 0 = -k + 4 ∧
      (k < 4 → (solutions k).encard = 1) ∧
      (k = 4 → (solutions k).encard = 3) ∧
      (4 < k → (solutions k).encard = 5) := by
  sorry

/-- (2) (シ) △OAB が直角二等辺三角形となる点 B の取り方は 6 通り。(ス)～(タ) その中で点 B を表す
複素数の実部と虚部がともに正であるのは 6 + 2i と 3 + i。 -/
theorem part2 :
    pointsB.encard = 6 ∧
      {B ∈ pointsB | 0 < B.re ∧ 0 < B.im} = {6 + 2 * Complex.I, 3 + Complex.I} := by
  sorry

/-- (3) (チ)(ツ)(テ) d = 0 となる確率は 1/18。(ト)(ナ)(ニ) d > 0 となる確率は 7/36。(ヌ)(ネ) d < 0 と
なる確率は 3/4。 -/
theorem part3 :
    prob (fun ω ↦ d ω = 0) = 1 / 18 ∧ prob (fun ω ↦ 0 < d ω) = 7 / 36 ∧
      prob (fun ω ↦ d ω < 0) = 3 / 4 := by
  sorry

end NyushiMath.TUS.Y2026.SciCommon.Problem01
