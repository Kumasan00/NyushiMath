module

public import Mathlib
import NyushiMath.Lib.RegularPolygon

/-!
# 早稲田大学 2025年度入試 商学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Commerce/Problem01/README.md)

正九角形 P の頂点を順に `P 0`，`P 1`，…，`P 8` で表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Commerce.Problem01

open EuclideanGeometry Polynomial

/-! ### (1) -/

/-- 円 x² + (y - a)² = a²。 -/
def circle (a : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - a) ^ 2 = a ^ 2}

/-- 曲線 y = x³。 -/
def cubic : Set (ℝ × ℝ) := {p | p.2 = p.1 ^ 3}

/-- (1) (ア) 正の実数 a に対して，円 x² + (y - a)² = a² と曲線 y = x³ がちょうど 2 つの共有点をもつのは
a = 2/3^(3/4) のとき。 -/
theorem part1 {a : ℝ} (ha : 0 < a) :
    (circle a ∩ cubic).encard = 2 ↔ a = 2 / 3 ^ (3 / 4 : ℝ) := by
  sorry

/-! ### (2) -/

/-- 数列の条件：a₁ = a₂₀₂₅ = 0，a_{n+1} - 2a_n + a_{n-1} = -1（n = 2, 3, 4, …）。 -/
def IsSeq (a : ℕ → ℝ) : Prop :=
  a 1 = 0 ∧ a 2025 = 0 ∧ ∀ n, 2 ≤ n → a (n + 1) - 2 * a n + a (n - 1) = -1

/-- 条件を満たす数列が存在する：a_n = (n - 1)(2025 - n)/2。 -/
theorem exists_isSeq : ∃ a, IsSeq a := by
  refine ⟨fun n ↦ (n - 1) * (2025 - n) / 2, by norm_num, by norm_num, fun n hn ↦ ?_⟩
  simp only [Nat.cast_sub (show 1 ≤ n by omega)]
  push_cast
  ring

/-- (2) (イ) 一般項は a_n = (n - 1)(2025 - n)/2。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 / 2 * (n - 1) * (2025 - n) := by
  sorry

/-! ### (3) -/

/-- m，n は正の整数，f(x) は n 次関数で，∫_0^x {f(t)}^(m-1) dt = (2x)^m f(x) がすべての x で
成り立つ。 -/
def IsF (m n : ℕ) (f : ℝ[X]) : Prop :=
  1 ≤ m ∧ 1 ≤ n ∧ f.natDegree = n ∧
    ∀ x, ∫ t in (0 : ℝ)..x, f.eval t ^ (m - 1) = (2 * x) ^ m * f.eval x

/-- 条件を満たす m，n，f が存在する：m = 3，n = 2，f(x) = 40x²。 -/
theorem exists_isF : ∃ m n f, IsF m n f := by
  refine ⟨3, 2, C 40 * X ^ 2, by norm_num, by norm_num,
    natDegree_C_mul_X_pow 2 40 (by norm_num), fun x ↦ ?_⟩
  simp only [eval_mul, eval_C, eval_pow, eval_X, mul_pow, ← pow_mul, Nat.reduceSub,
    Nat.reduceMul, intervalIntegral.integral_const_mul, integral_pow]
  ring

/-- (3) (ウ) f(x) = 40x²。 -/
theorem part3 {m n : ℕ} {f : ℝ[X]} (hf : IsF m n f) (x : ℝ) : f.eval x = 40 * x ^ 2 := by
  sorry

/-! ### (4) -/

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- P₀P₁…P₈ は正九角形：へこみのない九角形（各辺を通る直線に関して，残りの頂点がすべて同じ側に
ある）で，辺の長さがすべて等しく，内角の大きさがすべて等しい。添字は mod 9 で考える。 -/
def IsRegularNonagon (P : Fin 9 → Plane) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, P i, P (i + 1)].SSameSide (P j) (P k)) ∧
    (∀ i j, dist (P i) (P (i + 1)) = dist (P j) (P (j + 1))) ∧
    ∀ i j, ∠ (P (i - 1)) (P i) (P (i + 1)) = ∠ (P (j - 1)) (P j) (P (j + 1))

/-- 正九角形が存在する：円に内接する正 N 角形の存在で，N = 9，半径 1 とする。 -/
theorem exists_isRegularNonagon : ∃ P : Fin 9 → Plane, IsRegularNonagon P := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨P, -, -, hconv, hside, hangle⟩ := NyushiMath.exists_regularPolygon 9 (by norm_num)
    (0 : Plane) (EuclideanSpace.single 0 1) one_pos (by simp)
  exact ⟨P, hconv, fun i j ↦ by rw [hside, hside], hangle⟩

/-- P の異なる 2 つの頂点を通る直線全体。 -/
def lines (P : Fin 9 → Plane) : Set (AffineSubspace ℝ Plane) :=
  {ℓ | ∃ i j, i ≠ j ∧ ℓ = line[ℝ, P i, P j]}

/-- 3 直線 ℓ₁，ℓ₂，ℓ₃ で囲まれた部分：どの直線上にもない点のうち，3 直線を横切らずに行ける範囲
（3 直線の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def enclosed (ℓ₁ ℓ₂ ℓ₃ : AffineSubspace ℝ Plane) : Set Plane :=
  closure {p | p ∉ (ℓ₁ ∪ ℓ₂ ∪ ℓ₃ : Set Plane) ∧
    Bornology.IsBounded (connectedComponentIn (ℓ₁ ∪ ℓ₂ ∪ ℓ₃ : Set Plane)ᶜ p)}

/-- 図形 T は正三角形（周と内部）：3 辺の長さが等しい三角形 ABC の 3 頂点の凸包。三角形なので
辺の長さは正（このとき 3 点は相異なり，同一直線上にない）。 -/
def IsEquilateralTriangle (T : Set Plane) : Prop :=
  ∃ A B C, 0 < dist A B ∧ dist A B = dist B C ∧ dist B C = dist C A ∧ T = convexHull ℝ {A, B, C}

/-- (4) の対象：P の異なる 2 つの頂点を通る直線のうちの（異なる）3 本により囲まれてできる正三角形
全体。平面の点集合として異なるもの（位置の異なるもの）を異なる正三角形とする。 -/
def equilateralTriangles (P : Fin 9 → Plane) : Set (Set Plane) :=
  {T | IsEquilateralTriangle T ∧ ∃ ℓ₁ ∈ lines P, ∃ ℓ₂ ∈ lines P, ∃ ℓ₃ ∈ lines P,
    ℓ₁ ≠ ℓ₂ ∧ ℓ₂ ≠ ℓ₃ ∧ ℓ₃ ≠ ℓ₁ ∧ T = enclosed ℓ₁ ℓ₂ ℓ₃}

/-- (4) (エ) 正三角形の総数は 174。 -/
theorem part4 {P : Fin 9 → Plane} (hP : IsRegularNonagon P) :
    (equilateralTriangles P).encard = 174 := by
  sorry

end NyushiMath.Waseda.Y2025.Commerce.Problem01
