module

public import Mathlib

/-!
# 筑波大学 2025年度入試 文理共通 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem06

open MeasureTheory Set Real

/-- f(x) = √x e^{-x²/4}（x ≥ 0。主張では x ≥ 0 の範囲でだけ使う）。 -/
noncomputable def f (x : ℝ) : ℝ := √x * exp (-x ^ 2 / 4)

/-- a = ∫₀⁵ f(x) dx。 -/
noncomputable def a : ℝ := ∫ x in (0 : ℝ)..5, f x

/-- 曲線 y = f(x) - t（x ≥ 0），2直線 x = 0，x = 5，および x 軸で囲まれた図形：
0 ≤ x ≤ 5 の範囲で，x 軸（y = 0）と y = f(x) - t の間にある点全体。 -/
def D (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 5 ∧ p.2 ∈ uIcc 0 (f p.1 - t)}

/-- D を x 軸の周りに1回転させてできる回転体：D の点 (x, y) を x 軸の周りに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D t, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- 回転体の体積 V(t)。 -/
noncomputable def V (t : ℝ) : ℝ := (volume (solid t)).toReal

/-- (1) f(x)（x ≥ 0）は最大値をとり，その値は M = e^{-1/4}。 -/
theorem part1 : IsGreatest (f '' Ici 0) (exp (-1 / 4)) := by
  sorry

/-- (2) 0 ≤ x ≤ 5 において e^{-25/4}√x ≤ f(x) であり，(10/3) f(5) ≤ a。 -/
theorem part2 :
    (∀ x ∈ Icc (0 : ℝ) 5, exp (-25 / 4) * √x ≤ f x) ∧ 10 / 3 * f 5 ≤ a := by
  sorry

/-- (3) (2/3) f(5) ≤ t ≤ M（M = e^{-1/4} は (1) の答えを代入）の範囲で，V(t) の最小値は
π(1 - e^{-25/2} - a²/5)。 -/
theorem part3 :
    IsLeast (V '' Icc (2 / 3 * f 5) (exp (-1 / 4))) (π * (1 - exp (-25 / 2) - a ^ 2 / 5)) := by
  sorry

end NyushiMath.Tsukuba.Y2025.General.Problem06
