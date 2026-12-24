module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 商学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Commerce/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Commerce.Problem03

open Affine

/-- f(x) = x³ - 6x² + 8x + 16。 -/
def f (x : ℝ) : ℝ := x ^ 3 - 6 * x ^ 2 + 8 * x + 16

/-- 関数 φ のグラフ y = φ(x)。 -/
def graph (φ : ℝ → ℝ) : Set (ℝ × ℝ) := {X | X.2 = φ X.1}

/-- 曲線 C: y = f(x)。 -/
def C : Set (ℝ × ℝ) := graph f

/-- 直線 l：点 (4, 16) における C の接線。点 (4, 16) を通り，方向ベクトルが (1, f'(4)) の直線。 -/
noncomputable def l : AffineSubspace ℝ (ℝ × ℝ) :=
  AffineSubspace.mk' (4, 16) (ℝ ∙ ((1, deriv f 4) : ℝ × ℝ))

/-- 設定：直線 l の方程式は y = g(x)。直線 m は方程式が y = h(x) で，l と平行であり，原点を通る。 -/
def Setting (g h : ℝ → ℝ) : Prop :=
  (l : Set (ℝ × ℝ)) = graph g ∧
    ∃ m : AffineSubspace ℝ (ℝ × ℝ), (m : Set (ℝ × ℝ)) = graph h ∧ l ∥ m ∧ (0, 0) ∈ m

/-- (ii) の条件：曲線 C と直線 m: y = h(x) の交点の x 座標の全体は，小さい順に x₁，x₂，x₃。 -/
def IsX (h : ℝ → ℝ) (x₁ x₂ x₃ : ℝ) : Prop :=
  x₁ < x₂ ∧ x₂ < x₃ ∧ Prod.fst '' (C ∩ graph h) = {x₁, x₂, x₃}

/-- 点 (4, 16) は C 上にある。 -/
theorem mem_C : ((4, 16) : ℝ × ℝ) ∈ C := by
  sorry

/-- 設定を満たす g，h が存在する。 -/
theorem exists_setting : ∃ g h, Setting g h := by
  sorry

/-- (ii) の x₁，x₂，x₃ が存在する（C と m の交点はちょうど 3 つある）。 -/
theorem exists_isX {g h : ℝ → ℝ} (hgh : Setting g h) : ∃ x₁ x₂ x₃, IsX h x₁ x₂ x₃ := by
  sorry

/-- (i) (43)(44)(45) g(x) = 8x - 16。 -/
theorem part1 {g h : ℝ → ℝ} (hgh : Setting g h) (x : ℝ) : g x = 8 * x - 16 := by
  sorry

/-- (ii) (46)(47)(48) x₁ = 2 - 2√3，(49) x₂ = 2，(50)(51)(52) x₃ = 2 + 2√3，
(53)(54) f(x₂) = 16。 -/
theorem part2 {g h : ℝ → ℝ} (hgh : Setting g h) {x₁ x₂ x₃ : ℝ} (hx : IsX h x₁ x₂ x₃) :
    x₁ = 2 - 2 * √3 ∧ x₂ = 2 ∧ x₃ = 2 + 2 * √3 ∧ f x₂ = 16 := by
  sorry

/-- (iii) (55)(56) f(x) - g(x) の 2 から 4 までの定積分は 12。 -/
theorem part3 {g h : ℝ → ℝ} (hgh : Setting g h) : ∫ x in 2..4, (f x - g x) = 12 := by
  sorry

/-- (iv) y = |g(x)| のグラフと C の共有点は (4, 16) と (ア) (0, 16) の 2 つで，
(イ) f(x) - |g(x)| の 0 から 4 までの定積分は 32。 -/
theorem part4 {g h : ℝ → ℝ} (hgh : Setting g h) :
    graph (fun x ↦ |g x|) ∩ C = {(4, 16), (0, 16)} ∧ ∫ x in 0..4, (f x - |g x|) = 32 := by
  sorry

/-- (v) (ウ) f(x) - h(x) の 0 から 2 までの定積分は 20。 -/
theorem part5 {g h : ℝ → ℝ} (hgh : Setting g h) : ∫ x in 0..2, (f x - h x) = 20 := by
  sorry

end NyushiMath.Keio.Y2026.Commerce.Problem03
