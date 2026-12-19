module

public import Mathlib

/-!
# ベクトルの成分計算

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 成分による相等・和・差・実数倍：(a, b, c) = (d, e, f) ⟺ a = d かつ b = e かつ c = f，
  (a, b, c) ± (d, e, f) = (a ± d, b ± e, c ± f)，t(a, b, c) = (ta, tb, tc)。
- 成分による内積・距離：(a, b, c)·(d, e, f) = ad + be + cf，(a, b, c) と (d, e, f) の距離は
  √((a - d)² + (b - e)² + (c - f)²)。

座標平面の点・ベクトルは `EuclideanSpace ℝ (Fin 2)` の `!₂[a, b]`，座標空間は
`EuclideanSpace ℝ (Fin 3)` の `!₂[a, b, c]` で書く（平面は `_fin_two`，空間は `_fin_three`）。
-/

@[expose] public section

namespace NyushiMath

open RealInnerProductSpace

/-! ### 座標平面 -/

/-- 成分による相等（平面）：(a, b) = (c, d) ⟺ a = c かつ b = d。 -/
theorem vec_eq_iff_fin_two {a b c d : ℝ} :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c, d] ↔ a = c ∧ b = d := by
  simp

/-- 成分による和（平面）：(a, b) + (c, d) = (a + c, b + d)。 -/
theorem vec_add_fin_two (a b c d : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) + !₂[c, d] = !₂[a + c, b + d] := by
  simp [← WithLp.toLp_add]

/-- 成分による差（平面）：(a, b) - (c, d) = (a - c, b - d)。 -/
theorem vec_sub_fin_two (a b c d : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d] = !₂[a - c, b - d] := by
  simp [← WithLp.toLp_sub]

/-- 成分による実数倍（平面）：t(a, b) = (ta, tb)。 -/
theorem vec_smul_fin_two (t a b : ℝ) :
    t • (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[t * a, t * b] := by
  simp [← WithLp.toLp_smul]

/-- 成分による内積（平面）：(a, b)·(c, d) = ac + bd。 -/
theorem vec_inner_fin_two (a b c d : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), !₂[c, d]⟫ = a * c + b * d := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

/-- 成分による距離（平面）：(a, b) と (c, d) の距離は √((a - c)² + (b - d)²)。 -/
theorem vec_dist_fin_two (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-! ### 座標空間 -/

/-- 成分による相等（空間）：(a, b, c) = (d, e, f) ⟺ a = d かつ b = e かつ c = f。 -/
theorem vec_eq_iff_fin_three {a b c d e f : ℝ} :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[d, e, f] ↔ a = d ∧ b = e ∧ c = f := by
  simp

/-- 成分による和（空間）：(a, b, c) + (d, e, f) = (a + d, b + e, c + f)。 -/
theorem vec_add_fin_three (a b c d e f : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) + !₂[d, e, f] = !₂[a + d, b + e, c + f] := by
  simp [← WithLp.toLp_add]

/-- 成分による差（空間）：(a, b, c) - (d, e, f) = (a - d, b - e, c - f)。 -/
theorem vec_sub_fin_three (a b c d e f : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) - !₂[d, e, f] = !₂[a - d, b - e, c - f] := by
  simp [← WithLp.toLp_sub]

/-- 成分による実数倍（空間）：t(a, b, c) = (ta, tb, tc)。 -/
theorem vec_smul_fin_three (t a b c : ℝ) :
    t • (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[t * a, t * b, t * c] := by
  simp [← WithLp.toLp_smul]

/-- 成分による内積（空間）：(a, b, c)·(d, e, f) = ad + be + cf。 -/
theorem vec_inner_fin_three (a b c d e f : ℝ) :
    ⟪(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)), !₂[d, e, f]⟫ = a * d + b * e + c * f := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- 成分による距離（空間）：(a, b, c) と (d, e, f) の距離は √((a - d)² + (b - e)² + (c - f)²)。 -/
theorem vec_dist_fin_three (a b c d e f : ℝ) :
    dist (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) !₂[d, e, f] =
      √((a - d) ^ 2 + (b - e) ^ 2 + (c - f) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

end NyushiMath
