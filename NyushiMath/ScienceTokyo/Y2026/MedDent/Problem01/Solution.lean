module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 医学科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/MedDent/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.MedDent.Problem01

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 O(0, 0, 0)。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(a, 0, 0)。 -/
def A (a : ℝ) : Space := !₂[a, 0, 0]

/-- 点 B(a, a, 0)。 -/
def B (a : ℝ) : Space := !₂[a, a, 0]

/-- 点 C(0, a, 0)。 -/
def C (a : ℝ) : Space := !₂[0, a, 0]

/-- 点 O'(0, 0, h)。 -/
def O' (h : ℝ) : Space := !₂[0, 0, h]

/-- 点 A'(b, 0, h)。 -/
def A' (b h : ℝ) : Space := !₂[b, 0, h]

/-- 点 B'(b, b, h)。 -/
def B' (b h : ℝ) : Space := !₂[b, b, h]

/-- 点 C'(0, b, h)。 -/
def C' (b h : ℝ) : Space := !₂[0, b, h]

/-- 8 点 O, A, B, C, O', A', B', C' を頂点とする多面体（8 点の凸包）の体積 V。 -/
noncomputable def V (a b h : ℝ) : ℝ :=
  (volume (convexHull ℝ
    ({O, A a, B a, C a, O' h, A' b h, B' b h, C' b h} : Set Space))).toReal

/-- 条件：a, b, h は正の実数で a ≤ b，OA + AA' = 1。 -/
def Cond (a b h : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < h ∧ a ≤ b ∧ dist O (A a) + dist (A a) (A' b h) = 1

/-- (2)(3) の条件：b - a = k AA'（(2) は k = 1/2）。 -/
def Slant (k a b h : ℝ) : Prop := b - a = k * dist (A a) (A' b h)

/-- (1) a = b のとき，V の最大値は 4/27。 -/
theorem part1 : IsGreatest {v | ∃ a b h, Cond a b h ∧ a = b ∧ V a b h = v} (4 / 27) := by
  sorry

/-- (2) の対象：b - a = AA'/2 のもとで a, b, h を動かしたときの V の値全体。 -/
def values2 : Set ℝ := {v | ∃ a b h, Cond a b h ∧ Slant (1 / 2) a b h ∧ V a b h = v}

/-- (2) の対象：b - a = AA'/2 のもとで，a のとき V が最大となる。 -/
def IsMaximizer2 (a : ℝ) : Prop :=
  ∃ b h, Cond a b h ∧ Slant (1 / 2) a b h ∧ IsGreatest values2 (V a b h)

/-- (2) b - a = AA'/2 のとき，V が最大となる a の値は (1 + 2√2)/7。 -/
theorem part2 (a : ℝ) : IsMaximizer2 a ↔ a = (1 + 2 * √2) / 7 := by
  sorry

/-- (3) k ≥ 0 を定数とし b - a = k AA' のとき，a が 0 < a < 1 で変化すると V は最大値を持つ。 -/
theorem part3 (k : ℝ) (hk : 0 ≤ k) (hex : ∃ a b h, Cond a b h ∧ Slant k a b h) :
    ∃ M, IsGreatest
      {v | ∃ a' b' h', a' ∈ Set.Ioo 0 1 ∧ Cond a' b' h' ∧ Slant k a' b' h' ∧ V a' b' h' = v} M := by
  sorry

end NyushiMath.ScienceTokyo.Y2026.MedDent.Problem01
