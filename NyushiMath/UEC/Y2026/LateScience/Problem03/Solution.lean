module

public import Mathlib

/-!
# 電気通信大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/LateScience/Problem03/README.md)

座標空間を `ℝ × ℝ × ℝ`，格子点を整数の組 `p : ℤ × ℤ × ℤ` で表し，格子点 p が図形 K に含まれる
ことを `toSpace p ∈ K` で表す。四面体（内部・面・辺・頂点を含む）は4頂点の凸包 `convexHull` で表す。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.LateScience.Problem03

/-- 格子点 p = (x, y, z)（x, y, z は整数）を座標空間の点とみたもの。 -/
def toSpace (p : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ := ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))

/-- 図形 K に含まれる格子点全体。 -/
def latticePoints (K : Set (ℝ × ℝ × ℝ)) : Set (ℤ × ℤ × ℤ) := {p | toSpace p ∈ K}

/-- 四面体 U：4点 (0, 0, 0)，(2n, 0, 0)，(0, 2n, 0)，(0, 0, 2n) を頂点とする四面体（内部・面・辺・
頂点を含む）。 -/
def U (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ {(0, 0, 0), (2 * (n : ℝ), 0, 0), (0, 2 * (n : ℝ), 0), (0, 0, 2 * (n : ℝ))}

/-- 四面体 V：4点 (0, 2n + 1, 0)，(2n, 2n + 1, 0)，(0, 1, 0)，(0, 2n + 1, 2n) を頂点とする四面体
（内部・面・辺・頂点を含む）。 -/
def V (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ {(0, 2 * (n : ℝ) + 1, 0), (2 * (n : ℝ), 2 * (n : ℝ) + 1, 0), (0, 1, 0),
    (0, 2 * (n : ℝ) + 1, 2 * (n : ℝ))}

/-- U と V の共通部分 W。 -/
def W (n : ℕ) : Set (ℝ × ℝ × ℝ) := U n ∩ V n

/-- L(m)：x ≥ 0，y ≥ 0，x + y ≤ m を満たす整数の組 (x, y) の個数。 -/
noncomputable def L (m : ℕ) : ℕ := {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ m}.ncard

/-- S(k)：U に含まれる格子点のうち，平面 z = 2n - k 上にある格子点の個数。 -/
noncomputable def S (n k : ℕ) : ℕ :=
  (latticePoints (U n ∩ {q | q.2.2 = 2 * (n : ℝ) - k})).ncard

/-- T(n)：U に含まれる格子点の個数。 -/
noncomputable def T (n : ℕ) : ℕ := (latticePoints (U n)).ncard

/-- (4) の対象：W に含まれる格子点のうち，z 座標が最大となる格子点全体。 -/
def topPoints (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | p ∈ latticePoints (W n) ∧ ∀ q ∈ latticePoints (W n), q.2.2 ≤ p.2.2}

/-- α(n)：W に含まれる格子点の個数。 -/
noncomputable def α (n : ℕ) : ℕ := (latticePoints (W n)).ncard

/-- (1) L(m) = (m + 1)(m + 2)/2。 -/
theorem part1 (m : ℕ) : (L m : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 := by
  sorry

/-- (2) 0 ≤ k ≤ 2n のとき S(k) = (k + 1)(k + 2)/2。 -/
theorem part2 (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ 2 * n) :
    (S n k : ℚ) = ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2 := by
  sorry

/-- (3) T(n) = (2n + 1)(2n + 2)(2n + 3)/6。 -/
theorem part3 (n : ℕ) (hn : 0 < n) :
    (T n : ℚ) = (2 * (n : ℚ) + 1) * (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 3) / 6 := by
  sorry

/-- (4) W に含まれる格子点のうち z 座標が最大となるものは (0, n, n - 1) と (0, n + 1, n - 1)。 -/
theorem part4 (n : ℕ) (hn : 0 < n) :
    topPoints n = {(0, (n : ℤ), (n : ℤ) - 1), (0, (n : ℤ) + 1, (n : ℤ) - 1)} := by
  sorry

/-- (5) α(n) = n(n + 1)(n + 2)/3。 -/
theorem part5 (n : ℕ) (hn : 0 < n) :
    (α n : ℚ) = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 3 := by
  sorry

end NyushiMath.UEC.Y2026.LateScience.Problem03
