module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Medicine/Problem04/README.md)

関数 f(x) の定義域は x > 1 なので，曲線・接点・極値をとる x・方程式の解は，条件 1 < x を付けて表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Medicine.Problem04

open MeasureTheory Filter Topology Real Polynomial

/-- 関数 f(x) = 1/(x - 1) - a/x²（定義域は x > 1）。 -/
noncomputable def f (a x : ℝ) : ℝ := 1 / (x - 1) - a / x ^ 2

/-- 曲線 y = f(x)（x > 1）。 -/
def curve (a : ℝ) : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ p.2 = f a p.1}

/-- 直線 y = c（c = 0 のときは x 軸）。 -/
def line (c : ℝ) : Set (ℝ × ℝ) := {p | p.2 = c}

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (a t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = deriv (f a) t * (p.1 - t) + f a t}

/-- (1) の対象：曲線 y = f(x) が x 座標 t（t > 1）の点で x 軸と接する（x 軸がその点における接線で
ある）。 -/
def IsTangentAt (a t : ℝ) : Prop := 1 < t ∧ tangent a t = line 0

/-- 曲線 y = f(x) と直線 y = c で囲まれた部分：曲線上にも直線上にもない点のうち，曲線と直線を
横切らずに行ける範囲（曲線と直線の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def region (a c : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve a ∪ line c ∧
    Bornology.IsBounded (connectedComponentIn (curve a ∪ line c)ᶜ p)}

/-- 曲線 y = f(x) と直線 y = c で囲まれた部分の面積。 -/
noncomputable def area (a c : ℝ) : ℝ := (volume (region a c)).toReal

/-- (4) の g の条件：a > α のとき，f(x) は x = g(a) で極大値をとる（α に (さ) の値 27/8 を代入）。 -/
def IsG (g : ℝ → ℝ) : Prop := ∀ a, 27 / 8 < a → 1 < g a ∧ IsLocalMax (f a) (g a)

/-- (4) の h の条件：a > α のとき，h(a) は方程式 f(x) = f(g(a)) の x = g(a) 以外の解である
（α に (さ) の値 27/8 を代入）。 -/
def IsH (g h : ℝ → ℝ) : Prop :=
  ∀ a, 27 / 8 < a → 1 < h a ∧ h a ≠ g a ∧ f a (h a) = f a (g a)

/-- a > 27/8 のとき，f(x) が極大値をとる x はただ1つ存在する。 -/
theorem existsUnique_isLocalMax {a : ℝ} (ha : 27 / 8 < a) :
    ∃! x, 1 < x ∧ IsLocalMax (f a) x := by
  sorry

/-- a > 27/8 で，f(x) が x = u で極大値をとるとき，方程式 f(x) = f(u) の x = u 以外の解は
ただ1つ存在する。 -/
theorem existsUnique_other {a u : ℝ} (ha : 27 / 8 < a) (hu : 1 < u) (hmax : IsLocalMax (f a) u) :
    ∃! x, 1 < x ∧ x ≠ u ∧ f a x = f a u := by
  sorry

/-- (4) の条件を満たす関数 g，h が存在する。 -/
theorem exists_isG_isH : ∃ g h, IsG g ∧ IsH g h := by
  choose! g hg using fun a (ha : 27 / 8 < a) ↦ (existsUnique_isLocalMax ha).exists
  choose! h hh using fun a (ha : 27 / 8 < a) ↦
    (existsUnique_other ha (hg a ha).1 (hg a ha).2).exists
  exact ⟨g, h, hg, hh⟩

/-- (1) (あ)(い) 曲線 y = f(x) が x 軸と接するのは a = 4 のときで，その接点の x 座標は 2 である。 -/
theorem part1 {a : ℝ} (ha : 0 < a) (t : ℝ) : IsTangentAt a t ↔ a = 4 ∧ t = 2 := by
  sorry

/-- (2) a = 4 とする（(あ) の値を代入）。(う) f(x) が極大値をとる x は 3 + √5 だけで，
(え) 極大値は c = (5√5 - 11)/2。(お) 方程式 f(x) = c の解は x = 3 + √5，(1 + √5)/2。
(か)～(こ) 曲線 y = f(x) と直線 y = c で囲まれた部分の面積は
(-25 + 13√5)/2 + log((7 - 3√5)/2)。 -/
theorem part2 :
    {x | 1 < x ∧ IsLocalMax (f 4) x} = {3 + √5} ∧ f 4 (3 + √5) = (5 * √5 - 11) / 2 ∧
      {x | 1 < x ∧ f 4 x = (5 * √5 - 11) / 2} = {3 + √5, (1 + √5) / 2} ∧
      area 4 ((5 * √5 - 11) / 2) = (-25 + 13 * √5) / 2 + log ((7 - 3 * √5) / 2) := by
  sorry

/-- (3) (さ) f(x) が極値をもつための必要十分条件は a > 27/8。 -/
theorem part3 {a : ℝ} (ha : 0 < a) : (∃ x, 1 < x ∧ IsLocalExtr (f a) x) ↔ 27 / 8 < a := by
  sorry

/-- (4) (し)(す)(せ) a > α = 27/8 で g(a) - 3 が解となる方程式 t³ + p(a)t² + q(a)t + r(a) = 0
（p，q，r は整数を係数とする多項式）は t³ + (9 - 2a)t² + (27 - 8a)t + 27 - 8a = 0 に限る。
a → α + 0 のとき，(そ) (g(a) - 3)/√(a - α) → 4√2/3，(た) (h(a) - 3)/√(a - α) → -8√2/3，
(ち) 曲線 y = f(x) と直線 y = f(g(a)) で囲まれた部分の面積 S(a) について S(a)/(a - α)² → 16/27。 -/
theorem part4 {g h : ℝ → ℝ} (hg : IsG g) (hh : IsH g h) :
    (∀ p q r : ℤ[X],
      (∀ a : ℝ, 27 / 8 < a →
        (g a - 3) ^ 3 + aeval a p * (g a - 3) ^ 2 + aeval a q * (g a - 3) + aeval a r = 0) ↔
          p = 9 - 2 * X ∧ q = 27 - 8 * X ∧ r = 27 - 8 * X) ∧
      Tendsto (fun a ↦ (g a - 3) / √(a - 27 / 8)) (𝓝[>] (27 / 8)) (𝓝 (4 * √2 / 3)) ∧
      Tendsto (fun a ↦ (h a - 3) / √(a - 27 / 8)) (𝓝[>] (27 / 8)) (𝓝 (-(8 * √2 / 3))) ∧
      Tendsto (fun a ↦ area a (f a (g a)) / (a - 27 / 8) ^ 2) (𝓝[>] (27 / 8)) (𝓝 (16 / 27)) := by
  sorry

end NyushiMath.Keio.Y2026.Medicine.Problem04
