module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 教育学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Education/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Education.Problem03

open Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := !₂[0, 0, 0]

/-- 平面上のベクトル b→ = (2, 1)。 -/
def b : ℝ × ℝ := (2, 1)

/-- 平面上のベクトル c→ = (1, 0)。 -/
def c : ℝ × ℝ := (1, 0)

/-- ℓ_a：x a→ + y b→ + z c→ = 0→ を満たす実数 x，y，z を座標とする点 (x, y, z) の全体。 -/
def ℓ (a : ℝ × ℝ) : Set Space := {P | P 0 • a + P 1 • b + P 2 • c = 0}

/-- 直線 ℓ_a と線分 OQ が垂直：ℓ_a（O を通る）上のどの点 P についても OP→ と OQ→ の内積が 0。 -/
def IsPerp (a : ℝ × ℝ) (Q : Space) : Prop := ∀ P ∈ ℓ a, inner ℝ (P - O) (Q - O) = 0

/-- 問題文の前提：どの a→ についても，ℓ_a は原点 O を通る直線である。 -/
theorem exists_line_eq_ℓ (a : ℝ × ℝ) :
    ∃ L : AffineSubspace ℝ Space,
      Module.finrank ℝ L.direction = 1 ∧ O ∈ L ∧ (L : Set Space) = ℓ a := by
  sorry

/-- (1) a→ = (1, 2) のとき，OP = 1 を満たす ℓ_a 上の点 P は
(1/√14, -2/√14, 3/√14) と (-1/√14, 2/√14, -3/√14) の2点である。 -/
theorem part1 :
    {P | P ∈ ℓ (1, 2) ∧ dist O P = 1} =
      {!₂[1 / √14, -2 / √14, 3 / √14], !₂[-1 / √14, 2 / √14, -3 / √14]} := by
  sorry

/-- (2) すべての実数 t に対し，a→ = (t, 2t) として直線 ℓ_a と線分 OQ が垂直であり，OQ = 1 となる
点 Q は (0, 3/√13, 2/√13) と (0, -3/√13, -2/√13) の2点である。 -/
theorem part2 :
    {Q | (∀ t : ℝ, IsPerp (t, 2 * t) Q) ∧ dist O Q = 1} =
      {!₂[0, 3 / √13, 2 / √13], !₂[0, -3 / √13, -2 / √13]} := by
  sorry

/-- (3) 直線 ℓ_a 上のある点の O に関する位置ベクトルが (1, 1, 1) であるのは，
a→ = (-3, -1) のときである。 -/
theorem part3 (a : ℝ × ℝ) :
    (∃ P ∈ ℓ a, P - O = !₂[1, 1, 1]) ↔ a = (-3, -1) := by
  sorry

end NyushiMath.Waseda.Y2026.Education.Problem03
