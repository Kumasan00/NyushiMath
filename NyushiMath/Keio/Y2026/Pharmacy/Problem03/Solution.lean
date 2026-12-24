module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 薬学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Pharmacy/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Pharmacy.Problem03

open MeasureTheory Set Real

/-- 関数 f(x) = e⁻ˣ（定義域は x ≧ 0）。 -/
noncomputable def f (x : ℝ) : ℝ := exp (-x)

/-- 関数 g(x) = e⁻ˣ cos 2x（定義域は x ≧ 0）。 -/
noncomputable def g (x : ℝ) : ℝ := exp (-x) * cos (2 * x)

/-- a_k は，y = f(x) と y = g(x)（x ≧ 0）の共有点を x 座標が小さい順に P₀，P₁，… と表したときの
P_k の x 座標：a₀ < a₁ < … で，その全体が共有点の x 座標（x ≧ 0 で f(x) = g(x) となる x）の全体に
一致する。a₀ = 0 である。 -/
def IsA (a : ℕ → ℝ) : Prop :=
  StrictMono a ∧ range a = {x | 0 ≤ x ∧ f x = g x} ∧ a 0 = 0

/-- 共有点の x 座標を小さい順に並べた列 a_k が存在する。 -/
theorem exists_isA : ∃ a, IsA a := by
  sorry

/-- 区間 [a_k, a_{k+1}] において，2 つの曲線 y = f(x) と y = g(x) に囲まれる図形：
a_k ≦ x ≦ a_{k+1} の範囲で，y = f(x) と y = g(x) の間にある点全体（境界を含む）。 -/
def region (a : ℕ → ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (a k) (a (k + 1)) ∧ p.2 ∈ uIcc (f p.1) (g p.1)}

/-- 図形の面積 A_k。 -/
noncomputable def A (a : ℕ → ℝ) (k : ℕ) : ℝ := (volume (region a k)).toReal

/-! ### 主定理 -/

/-- (1) (タ) (e⁻ˣ sin 2x)' = e⁻ˣ(2 cos 2x - sin 2x)，(チ) (e⁻ˣ cos 2x)' = -e⁻ˣ(cos 2x + 2 sin 2x)。 -/
theorem part1 (x : ℝ) :
    HasDerivAt (fun x ↦ exp (-x) * sin (2 * x))
        (exp (-x) * (2 * cos (2 * x) - sin (2 * x))) x ∧
      HasDerivAt (fun x ↦ exp (-x) * cos (2 * x))
        (-exp (-x) * (cos (2 * x) + 2 * sin (2 * x))) x := by
  sorry

/-- (2) (ツ) ∫ e⁻ˣ cos 2x dx = (e⁻ˣ/5)(2 sin 2x - cos 2x) + C（C は積分定数）：x ≧ 0 で
F' = e⁻ˣ cos 2x となる（端点 x = 0 では右側微分係数で考える）F は，この形の関数に限る。 -/
theorem part2 (F : ℝ → ℝ) :
    (∀ x ∈ Ici 0, HasDerivWithinAt F (exp (-x) * cos (2 * x)) (Ici 0) x) ↔
      ∃ C, ∀ x ∈ Ici 0, F x = exp (-x) / 5 * (2 * sin (2 * x) - cos (2 * x)) + C := by
  sorry

/-- (3) (i) (テ) a_k = kπ。 -/
theorem part3_1 {a : ℕ → ℝ} (ha : IsA a) (k : ℕ) : a k = k * π := by
  sorry

/-- (3) (ii) (ト) A₀ = (4/5)(1 - e^{-π})，(ナ) A_k = e^{-kπ} A₀。 -/
theorem part3_2 {a : ℕ → ℝ} (ha : IsA a) :
    A a 0 = 4 / 5 * (1 - exp (-π)) ∧ ∀ k : ℕ, A a k = exp (-(k * π)) * A a 0 := by
  sorry

/-- (3) (iii) (ニ) 無限級数 A₀ + A₁ + A₂ + … の和は 4/5。 -/
theorem part3_3 {a : ℕ → ℝ} (ha : IsA a) : HasSum (A a) (4 / 5) := by
  sorry

end NyushiMath.Keio.Y2026.Pharmacy.Problem03
