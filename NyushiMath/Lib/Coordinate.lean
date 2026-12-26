module

public import Mathlib

/-!
# ベクトルの成分計算

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 成分による相等・和・差・実数倍：(a, b, c) = (d, e, f) ⟺ a = d かつ b = e かつ c = f，
  (a, b, c) ± (d, e, f) = (a ± d, b ± e, c ± f)，t(a, b, c) = (ta, tb, tc)。
- 成分による内積・距離：(a, b, c)·(d, e, f) = ad + be + cf，(a, b, c) と (d, e, f) の距離は
  √((a - d)² + (b - e)² + (c - f)²)。
- 一般の点・ベクトルの成分表示：u = (u₁, u₂, u₃)，v = (v₁, v₂, v₃) のとき u·v = u₁v₁ + u₂v₂ + u₃v₃，
  |u|² = u₁² + u₂² + u₃²，|u| = √(u₁² + u₂² + u₃²)，X = (a, b, c) ⟺ X の成分が a, b, c。
  2点 X，Y の距離の2乗は XY² = (X₀ - Y₀)² + (X₁ - Y₁)² + (X₂ - Y₂)²。
- 長さが等しく垂直 ⟺ ±90° の回転（座標平面）：|u| = |v| かつ u ⊥ v ⟺ v = (-u₂, u₁) または
  v = (u₂, -u₁)。複素数平面の形は `NyushiMath/Lib/ComplexPlane.lean` に置く。
- 中点の座標：(a, b, c) と (d, e, f) の中点は ((a + d)/2, (b + e)/2, (c + f)/2)。
- 直線 y = mx + n 上の x 座標 α, β の2点の距離は √(1 + m²)|α - β|。
- 2点を通る直線の方程式：2点 A(x₁, y₁)，B(x₂, y₂)（A ≠ B）を通る直線は
  (y₂ - y₁)(x - x₁) - (x₂ - x₁)(y - y₁) = 0。相異なる2点 B, C が直線 ax + by + c = 0 上にあれば，
  直線 BC はこの直線。

座標平面の点・ベクトルは `EuclideanSpace ℝ (Fin 2)`，座標空間は `EuclideanSpace ℝ (Fin 3)` で書き，
成分を与えた点は `!₂[a, b]`・`!₂[a, b, c]`，一般の点 X の成分は `X 0`，`X 1`，`X 2` で表す
（平面は `_fin_two`，空間は `_fin_three`）。

内積・大きさ・距離の n 次元の形は Mathlib にある（`PiLp.inner_apply`・`EuclideanSpace.real_norm_sq_eq`・
`EuclideanSpace.dist_sq_eq`）。ここには，それを平面・空間の成分に展開した形を置く。
-/

@[expose] public section

namespace NyushiMath

open RealInnerProductSpace

/-! ### 中点の座標 -/

/-- 中点の座標（n 次元の一般形）：PQ の中点の第 i 成分は (Pᵢ + Qᵢ)/2。 -/
theorem midpoint_apply {n : Type*} [Fintype n] (P Q : EuclideanSpace ℝ n) (i : n) :
    midpoint ℝ P Q i = (P i + Q i) / 2 := by
  simp [midpoint_eq_smul_add]
  ring

/-! ### 一般の点（座標平面） -/

/-- 内積の成分表示（平面）：u = (u₁, u₂)，v = (v₁, v₂) のとき u·v = u₁v₁ + u₂v₂。 -/
theorem inner_eq_fin_two (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- 大きさの2乗の成分表示（平面）：u = (u₁, u₂) のとき |u|² = u₁² + u₂²。 -/
theorem norm_sq_eq_fin_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- 大きさの成分表示（平面）：u = (u₁, u₂) のとき |u| = √(u₁² + u₂²)。 -/
theorem norm_eq_fin_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ = √(u 0 ^ 2 + u 1 ^ 2) := by
  rw [← norm_sq_eq_fin_two, Real.sqrt_sq (norm_nonneg u)]

/-- 距離の2乗の成分表示（平面）：X = (x₁, y₁)，Y = (x₂, y₂) のとき
XY² = (x₁ - x₂)² + (y₁ - y₂)²。 -/
theorem dist_sq_eq_fin_two (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- 成分による相等（平面）：X = (a, b) ⟺ X の x 座標が a かつ y 座標が b。 -/
theorem eq_vec_iff_fin_two {X : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} :
    X = !₂[a, b] ↔ X 0 = a ∧ X 1 = b := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-- 弦の長さ：直線 y = mx + n 上の2点 P，Q（x 座標 α, β）の距離は √(1 + m²)|α - β|。 -/
theorem dist_of_mem_line_fin_two {m n : ℝ} {P Q : EuclideanSpace ℝ (Fin 2)}
    (hP : P 1 = m * P 0 + n) (hQ : Q 1 = m * Q 0 + n) :
    dist P Q = √(1 + m ^ 2) * |P 0 - Q 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, hP, hQ,
    ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- 長さが等しく垂直 ⟺ ±90° の回転：座標平面のベクトル u，v について，|u| = |v| かつ u ⊥ v ⟺
v = (-u₂, u₁) または v = (u₂, -u₁)。 -/
theorem norm_eq_and_inner_eq_zero_iff_fin_two {u v : EuclideanSpace ℝ (Fin 2)} :
    ‖u‖ = ‖v‖ ∧ ⟪u, v⟫ = 0 ↔ v = !₂[-u 1, u 0] ∨ v = !₂[u 1, -u 0] := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_fin_two, norm_sq_eq_fin_two,
    inner_eq_fin_two, eq_vec_iff_fin_two, eq_vec_iff_fin_two]
  constructor
  · rintro ⟨hn, hi⟩
    -- |v - (-u₂, u₁)|²|v - (u₂, -u₁)|² = 0
    have h : ((v 0 + u 1) ^ 2 + (v 1 - u 0) ^ 2) * ((v 0 - u 1) ^ 2 + (v 1 + u 0) ^ 2) = 0 := by
      linear_combination (u 0 ^ 2 + u 1 ^ 2 - v 0 ^ 2 - v 1 ^ 2) * hn +
        4 * (u 0 * v 0 + u 1 * v 1) * hi
    rcases mul_eq_zero.1 h with h | h
    · left; constructor <;> nlinarith [sq_nonneg (v 0 + u 1), sq_nonneg (v 1 - u 0)]
    · right; constructor <;> nlinarith [sq_nonneg (v 0 - u 1), sq_nonneg (v 1 + u 0)]
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> rw [h₁, h₂] <;> constructor <;> ring

/-! ### 一般の点（座標空間） -/

/-- 内積の成分表示（空間）：u = (u₁, u₂, u₃)，v = (v₁, v₂, v₃) のとき u·v = u₁v₁ + u₂v₂ + u₃v₃。 -/
theorem inner_eq_fin_three (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- 大きさの2乗の成分表示（空間）：u = (u₁, u₂, u₃) のとき |u|² = u₁² + u₂² + u₃²。 -/
theorem norm_sq_eq_fin_three (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- 大きさの成分表示（空間）：u = (u₁, u₂, u₃) のとき |u| = √(u₁² + u₂² + u₃²)。 -/
theorem norm_eq_fin_three (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ = √(u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
  rw [← norm_sq_eq_fin_three, Real.sqrt_sq (norm_nonneg u)]

/-- 距離の2乗の成分表示（空間）：X = (x₁, y₁, z₁)，Y = (x₂, y₂, z₂) のとき
XY² = (x₁ - x₂)² + (y₁ - y₂)² + (z₁ - z₂)²。 -/
theorem dist_sq_eq_fin_three (X Y : EuclideanSpace ℝ (Fin 3)) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 + (X 2 - Y 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, sq_abs]

/-- 成分による相等（空間）：X = (a, b, c) ⟺ X の x，y，z 座標がそれぞれ a，b，c。 -/
theorem eq_vec_iff_fin_three {X : EuclideanSpace ℝ (Fin 3)} {a b c : ℝ} :
    X = !₂[a, b, c] ↔ X 0 = a ∧ X 1 = b ∧ X 2 = c := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> simp [h0, h1, h2]

/-! ### 成分を与えた点（座標平面） -/

/-- 成分による相等（平面）：(a, b) = (c, d) ⟺ a = c かつ b = d（`eq_vec_iff_fin_two` で
X = (a, b) の場合）。 -/
theorem vec_eq_iff_fin_two {a b c d : ℝ} :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c, d] ↔ a = c ∧ b = d := by
  rw [eq_vec_iff_fin_two]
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

/-- 成分による内積（平面）：(a, b)·(c, d) = ac + bd（`inner_eq_fin_two` で u = (a, b)，v = (c, d)
の場合）。 -/
theorem vec_inner_fin_two (a b c d : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), !₂[c, d]⟫ = a * c + b * d := by
  simp [inner_eq_fin_two]

/-- 成分による距離（平面）：(a, b) と (c, d) の距離は √((a - c)² + (b - d)²)。 -/
theorem vec_dist_fin_two (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- 中点の座標（平面）：(a, b) と (c, d) の中点は ((a + c)/2, (b + d)/2)。`midpoint_apply` で平面の場合。 -/
theorem vec_midpoint_fin_two (a b c d : ℝ) :
    midpoint ℝ (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] = !₂[(a + c) / 2, (b + d) / 2] := by
  simp [eq_vec_iff_fin_two, midpoint_apply]

/-! ### 成分を与えた点（座標空間） -/

/-- 成分による相等（空間）：(a, b, c) = (d, e, f) ⟺ a = d かつ b = e かつ c = f
（`eq_vec_iff_fin_three` で X = (a, b, c) の場合）。 -/
theorem vec_eq_iff_fin_three {a b c d e f : ℝ} :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[d, e, f] ↔ a = d ∧ b = e ∧ c = f := by
  rw [eq_vec_iff_fin_three]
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

/-- 成分による内積（空間）：(a, b, c)·(d, e, f) = ad + be + cf（`inner_eq_fin_three` で
u = (a, b, c)，v = (d, e, f) の場合）。 -/
theorem vec_inner_fin_three (a b c d e f : ℝ) :
    ⟪(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)), !₂[d, e, f]⟫ = a * d + b * e + c * f := by
  simp [inner_eq_fin_three]

/-- 成分による距離（空間）：(a, b, c) と (d, e, f) の距離は √((a - d)² + (b - e)² + (c - f)²)。 -/
theorem vec_dist_fin_three (a b c d e f : ℝ) :
    dist (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) !₂[d, e, f] =
      √((a - d) ^ 2 + (b - e) ^ 2 + (c - f) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- 中点の座標（空間）：(a, b, c) と (d, e, f) の中点は ((a + d)/2, (b + e)/2, (c + f)/2)。
`midpoint_apply` で空間の場合。 -/
theorem vec_midpoint_fin_three (a b c d e f : ℝ) :
    midpoint ℝ (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) !₂[d, e, f] =
      !₂[(a + d) / 2, (b + e) / 2, (c + f) / 2] := by
  simp [eq_vec_iff_fin_three, midpoint_apply]

/-! ### 直線の方程式（座標平面） -/

/-- 2点を通る直線の方程式：A ≠ B のとき，座標平面の2点 A(x₁, y₁)，B(x₂, y₂) を通る直線は
(y₂ - y₁)(x - x₁) - (x₂ - x₁)(y - y₁) = 0。 -/
theorem coe_affineSpan_pair_eq_fin_two {A B : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) :
    (line[ℝ, A, B] : Set (EuclideanSpace ℝ (Fin 2))) =
      {X | (B 1 - A 1) * (X 0 - A 0) - (B 0 - A 0) * (X 1 - A 1) = 0} := by
  have hAB' : B 0 - A 0 ≠ 0 ∨ B 1 - A 1 ≠ 0 := by
    by_contra! h
    refine hAB ?_
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp h.1).symm
    · exact (sub_eq_zero.mp h.2).symm
  ext X
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro h
    rcases hAB' with h0 | h1
    · refine ⟨(X 0 - A 0) / (B 0 - A 0), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring
      · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
        linear_combination h
    · refine ⟨(X 1 - A 1) / (B 1 - A 1), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
        linear_combination (-1 : ℝ) * h
      · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring

/-- 2点を通る直線の方程式：相異なる2点 B, C が直線 ax + by + c = 0（(a, b) ≠ (0, 0)）上にあれば，
直線 BC はこの直線。 -/
theorem line_eq_setOf_fin_two {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {B C : EuclideanSpace ℝ (Fin 2)}
    (hBC : B ≠ C) (hB : a * B 0 + b * B 1 + c = 0) (hC : a * C 0 + b * C 1 + c = 0) :
    (line[ℝ, B, C] : Set (EuclideanSpace ℝ (Fin 2))) = {X | a * X 0 + b * X 1 + c = 0} := by
  ext X
  simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq, Set.mem_ofPred_eq]
  constructor
  · -- X = B + t BC→ なら，aX₀ + bX₁ + c = (1 - t)(aB₀ + bB₁ + c) + t(aC₀ + bC₁ + c) = 0。
    rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 - t) * hB + t * hC
  · -- BX→，BC→ はともに (a, b) に垂直なので平行で，BX→ = t BC→（t = BX→·BC→/|BC→|²）。
    intro hX
    have hu : (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 ≠ 0 := by
      intro h
      refine hBC (PiLp.ext fun i ↦ ?_)
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (C 0 - B 0), sq_nonneg (C 1 - B 1)]
    have hcross : (X 0 - B 0) * (C 1 - B 1) - (X 1 - B 1) * (C 0 - B 0) = 0 := by
      rcases hab with ha | hb
      · refine (mul_eq_zero.1 ?_).resolve_left ha
        linear_combination (C 1 - B 1) * hX - (X 1 - B 1) * hC + (X 1 - C 1) * hB
      · refine (mul_eq_zero.1 ?_).resolve_left hb
        linear_combination -(C 0 - B 0) * hX + (X 0 - B 0) * hC - (X 0 - C 0) * hB
    set t := ((X 0 - B 0) * (C 0 - B 0) + (X 1 - B 1) * (C 1 - B 1)) /
      ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2)
    have h0 : t * (C 0 - B 0) = X 0 - B 0 := by
      rw [div_mul_eq_mul_div, div_eq_iff hu]
      linear_combination (-(C 1 - B 1)) * hcross
    have h1 : t * (C 1 - B 1) = X 1 - B 1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hu]
      linear_combination (C 0 - B 0) * hcross
    refine ⟨t, PiLp.ext fun i ↦ ?_⟩
    fin_cases i <;> simp [AffineMap.lineMap_apply_module]
    · linear_combination h0
    · linear_combination h1

end NyushiMath
