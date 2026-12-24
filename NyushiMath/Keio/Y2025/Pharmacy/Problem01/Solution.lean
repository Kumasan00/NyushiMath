module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 薬学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Pharmacy/Problem01/README.md)

(4) は大学が出題ミスを発表した（図形の設定が不十分で適切な解答が得られない）ので扱わない。主定理名は
問題の番号に合わせ，(5) を `part5_1`，`part5_2`，`part5_3` とする。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Pharmacy.Problem01

open MeasureTheory Filter
open scoped Topology

/-! ### (1) の設定 -/

/-- 2 次関数 f(x) = x² - ax + a + 2。 -/
def f (a x : ℝ) : ℝ := x ^ 2 - a * x + a + 2

/-- 条件：すべての実数 x に対して f(x) ≧ 0。 -/
def Nonneg (a : ℝ) : Prop := ∀ x, 0 ≤ f a x

/-- m は -2 ≦ x ≦ 3 における f(x) の最小値。 -/
def IsMinValue (a m : ℝ) : Prop := IsLeast (f a '' Set.Icc (-2) 3) m

/-- M は -2 ≦ x ≦ 3 における f(x) の最大値。 -/
def IsMaxValue (a M : ℝ) : Prop := IsGreatest (f a '' Set.Icc (-2) 3) M

/-- (1) (ii) (イ) の対象：条件を満たす a のうち，最小値 m が最大となるもの全体。 -/
def maximizers : Set ℝ :=
  {a | Nonneg a ∧ ∃ m, IsMinValue a m ∧ ∀ b n, Nonneg b → IsMinValue b n → n ≤ m}

/-- -2 ≦ x ≦ 3 における f(x) の最小値 m と最大値 M が存在する。 -/
theorem exists_isMinValue_isMaxValue (a : ℝ) :
    (∃ m, IsMinValue a m) ∧ ∃ M, IsMaxValue a M := by
  sorry

/-! ### (2) の設定 -/

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 多面体 S：6 点 (a, 0, 0)，(0, a, 0)，(0, 0, a)，(-a, 0, 0)，(0, -a, 0)，(0, 0, -a) を頂点とする。 -/
def S (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[a, 0, 0], !₂[0, a, 0], !₂[0, 0, a], !₂[-a, 0, 0], !₂[0, -a, 0], !₂[0, 0, -a]}

/-- 多面体 K の辺：K の露出面のうち1次元のもの。 -/
def edges (K : Set Space) : Set (Set Space) :=
  {e | IsExposed ℝ K e ∧ Module.finrank ℝ (affineSpan ℝ e).direction = 1}

/-- 立方体 ABCD-EFGH：辺 AB，AD，AE は長さが等しく（長さは 0 でない）互いに垂直で，ほかの頂点は
AC→ = AB→ + AD→，AF→ = AB→ + AE→，AG→ = AB→ + AD→ + AE→，AH→ = AD→ + AE→ で定まる。 -/
def IsCube (A B C D E F G H : Space) : Prop :=
  A ≠ B ∧ dist A D = dist A B ∧ dist A E = dist A B ∧
    inner ℝ (B - A) (D - A) = 0 ∧ inner ℝ (B - A) (E - A) = 0 ∧ inner ℝ (D - A) (E - A) = 0 ∧
    C - A = (B - A) + (D - A) ∧ F - A = (B - A) + (E - A) ∧
    G - A = (B - A) + (D - A) + (E - A) ∧ H - A = (D - A) + (E - A)

/-- (2) (ii) の設定：立方体 U = ABCD-EFGH のすべての頂点が S の辺上にある。 -/
def IsU (a : ℝ) (A B C D E F G H : Space) : Prop :=
  IsCube A B C D E F G H ∧ ∀ P ∈ ({A, B, C, D, E, F, G, H} : Set Space), ∃ e ∈ edges (S a), P ∈ e

/-- (2) (ii) の立方体 U が存在する。 -/
theorem exists_isU {a : ℝ} (ha : 0 < a) : ∃ A B C D E F G H, IsU a A B C D E F G H := by
  sorry

/-! ### (3) の設定 -/

/-- 関数 f(x) = |1 / (10⁻ˣ log 10⁻ˣ)|（問題では x > 0 に対して定める）。 -/
noncomputable def f₃ (x : ℝ) : ℝ :=
  |1 / ((10 : ℝ) ^ (-x) * Real.log ((10 : ℝ) ^ (-x)))|

/-- x の小数第 3 位を四捨五入して小数第 2 位まで求めた値。 -/
noncomputable def round₂ (x : ℝ) : ℝ := round (x * 100) / 100

/-! ### (5) の設定 -/

/-- 複素数 z = cos(2π/n) + i sin(2π/n)。 -/
noncomputable def z (n : ℕ) : ℂ :=
  Real.cos (2 * Real.pi / n) + Complex.I * Real.sin (2 * Real.pi / n)

/-- 点 P_k：複素数平面において zᵏ が表す点。 -/
noncomputable def P (n k : ℕ) : ℂ := z n ^ k

/-- P₀，P₁，…，P_{n-1} を頂点とする正 n 角形の面積 S_n。 -/
noncomputable def area (n : ℕ) : ℝ := (volume (convexHull ℝ (P n '' Set.Iio n))).toReal

/-- 三角形 ABC の重心を表す複素数。 -/
noncomputable def centroid (A B C : ℂ) : ℂ := (A + B + C) / 3

/-! ### 主定理 -/

/-- (1) (i) (ア) a の値の範囲は 2 - 2√3 ≦ a ≦ 2 + 2√3。 -/
theorem part1_1 (a : ℝ) : Nonneg a ↔ a ∈ Set.Icc (2 - 2 * √3) (2 + 2 * √3) := by
  sorry

/-- (1) (ii) (イ) m が最大となるのは a = 2 のときであり，このとき (ウ) m = 3，(エ) M = 12。 -/
theorem part1_2 : maximizers = {2} ∧ IsMinValue 2 3 ∧ IsMaxValue 2 12 := by
  sorry

/-- (2) (i) (オ) S の体積は (4/3)a³。 -/
theorem part2_1 {a : ℝ} (ha : 0 < a) : volume (S a) = ENNReal.ofReal (4 / 3 * a ^ 3) := by
  sorry

/-- (2) (ii) (カ) U の体積は (40√2 - 56)a³。 -/
theorem part2_2 {a : ℝ} (ha : 0 < a) {A B C D E F G H : Space} (hU : IsU a A B C D E F G H) :
    volume (convexHull ℝ {A, B, C, D, E, F, G, H}) =
      ENNReal.ofReal ((40 * √2 - 56) * a ^ 3) := by
  sorry

/-- (3) f(x) は x > 0 において，x = 1/log 10 のときに限り最小値 e をとる。小数第 2 位まで求めると
(キ) x = 0.43，(ク) 最小値 2.72。 -/
theorem part3 :
    {x | 0 < x ∧ IsMinOn f₃ (Set.Ioi 0) x} = {1 / Real.log 10} ∧
      IsLeast (f₃ '' Set.Ioi 0) (Real.exp 1) ∧
      round₂ (1 / Real.log 10) = 0.43 ∧ round₂ (Real.exp 1) = 2.72 := by
  sorry

/-- (5) (i) (シ) S_n = (n/2) sin(2π/n)，(ス) n → ∞ のとき S_n → π。 -/
theorem part5_1 :
    (∀ n : ℕ, 3 ≤ n → area n = n / 2 * Real.sin (2 * Real.pi / n)) ∧
      Tendsto area atTop (𝓝 Real.pi) := by
  sorry

/-- (5) (ii) (セ) z + z² + … + zⁿ⁻¹ = -1。 -/
theorem part5_2 {n : ℕ} (hn : 3 ≤ n) : ∑ k ∈ Finset.Icc 1 (n - 1), z n ^ k = -1 := by
  sorry

/-- (5) (iii) n = 7 のとき，三角形 P₁P₂P₄ の重心は (ソ) α = (-1 + √7 i)/6，三角形 P₃P₅P₆ の重心は
(タ) β = (-1 - √7 i)/6。 -/
theorem part5_3 :
    centroid (P 7 1) (P 7 2) (P 7 4) = (-1 + √7 * Complex.I) / 6 ∧
      centroid (P 7 3) (P 7 5) (P 7 6) = (-1 - √7 * Complex.I) / 6 := by
  sorry

end NyushiMath.Keio.Y2025.Pharmacy.Problem01
