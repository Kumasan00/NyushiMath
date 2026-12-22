module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/Science/Problem01/README.md)

f, g は ℝ 上の関数として定義し，定義域 -π/2 < x < π/2 は各主張の仮定・集合で制限する。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.Science.Problem01

open MeasureTheory Set Real

/-- f(x) = tan x + (√3/2) cos x（-π/2 < x < π/2 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := tan x + √3 / 2 * cos x

/-- g(x) = (√3/2) cos x + (2/√3) sin x（-π/2 < x < π/2 で考える）。 -/
noncomputable def g (x : ℝ) : ℝ := √3 / 2 * cos x + 2 / √3 * sin x

/-- (1) f(x) ≤ g(x) をみたす x の範囲は -π/2 < x ≤ -π/6 または 0 ≤ x ≤ π/6。 -/
theorem part1 :
    {x | x ∈ Ioo (-(π / 2)) (π / 2) ∧ f x ≤ g x} = Ioc (-(π / 2)) (-(π / 6)) ∪ Icc 0 (π / 6) := by
  sorry

/-- 曲線 y = f(x) と x 軸の共有点が存在する。 -/
theorem exists_alpha : ∃ α ∈ Ioo (-(π / 2)) (π / 2), f α = 0 := by
  sorry

/-- 曲線 y = g(x) と x 軸の共有点が存在する。 -/
theorem exists_beta : ∃ β ∈ Ioo (-(π / 2)) (π / 2), g β = 0 := by
  sorry

/-- (2) 曲線 y = f(x) と x 軸の共有点の x 座標を α，曲線 y = g(x) と x 軸の共有点の x 座標を β と
するとき，sin α = -√3/3，sin β = -3/5。 -/
theorem part2 (α β : ℝ) (hα : α ∈ Ioo (-(π / 2)) (π / 2)) (hfα : f α = 0)
    (hβ : β ∈ Ioo (-(π / 2)) (π / 2)) (hgβ : g β = 0) :
    sin α = -(√3 / 3) ∧ sin β = -(3 / 5) := by
  sorry

/-- g は -π/2 < x < π/2 のある点で極値をとる。 -/
theorem exists_gamma : ∃ γ ∈ Ioo (-(π / 2)) (π / 2), IsLocalExtr g γ := by
  sorry

/-- (3) g(x) が x = γ で極値をとるとき，sin γ = 4/5。 -/
theorem part3 (γ : ℝ) (hγ : γ ∈ Ioo (-(π / 2)) (π / 2)) (hext : IsLocalExtr g γ) :
    sin γ = 4 / 5 := by
  sorry

/-- (4) I = ∫ tan² x dx = tan x - x + C（C は積分定数）：-π/2 < x < π/2 で F' = tan² x となる
F は tan x - x + C の形の関数に限る。 -/
theorem part4 (F : ℝ → ℝ) :
    (∀ x ∈ Ioo (-(π / 2)) (π / 2), HasDerivAt F (tan x ^ 2) x) ↔
      ∃ C, ∀ x ∈ Ioo (-(π / 2)) (π / 2), F x = tan x - x + C := by
  sorry

/-- 曲線 y = f(x)（0 ≤ x < π/2）。 -/
def curveF : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 0 (π / 2) ∧ p.2 = f p.1}

/-- 曲線 y = g(x)（0 ≤ x < π/2）。 -/
def curveG : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 0 (π / 2) ∧ p.2 = g p.1}

/-- 0 ≤ x < π/2 の範囲で曲線 y = f(x) と y = g(x) で囲まれた部分 D：2曲線（0 ≤ x < π/2 の部分）の
いずれの上にもない点のうち，これらを横切らずに行ける範囲（2曲線の和集合の補集合の連結成分）が
有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def D : Set (ℝ × ℝ) :=
  closure {p | p ∉ curveF ∪ curveG ∧
    Bornology.IsBounded (connectedComponentIn (curveF ∪ curveG)ᶜ p)}

/-- D を x 軸のまわりに1回転させてできる立体：D の点 (x, y) を x 軸のまわりに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- (5) D を x 軸のまわりに1回転させてできる立体の体積は V = π(7/4 + 5π/18 - 3√3/2)。 -/
theorem part5 : (volume solid).toReal = π * (7 / 4 + 5 * π / 18 - 3 * √3 / 2) := by
  sorry

end NyushiMath.UEC.Y2025.Science.Problem01
