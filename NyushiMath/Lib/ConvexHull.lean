module

public import Mathlib

/-!
# 三角形・四面体・平行四辺形とベクトルの終点の存在範囲

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 三角形 ABC の周と内部は AX→ = s AB→ + t AC→（s, t ≥ 0，s + t ≤ 1）の点 X 全体。
  四面体 ABCD の周と内部は AX→ = s AB→ + t AC→ + u AD→（s, t, u ≥ 0，s + t + u ≤ 1）の点 X 全体。
  任意の点 O から見ると，三角形 ABC の周と内部は OX→ = a OA→ + b OB→ + c OC→（a, b, c ≥ 0，
  a + b + c = 1）の点 X 全体（四面体も同様）。
- 平面上の三角形 ABC の内部（周を除く）は AX→ = s AB→ + t AC→（s, t > 0，s + t < 1）の点 X 全体。
- 平行四辺形 ABCD の周と内部は AX→ = s AB→ + t AD→（0 ≤ s ≤ 1，0 ≤ t ≤ 1）の点 X 全体。

図形は頂点の凸包 `convexHull` で表し，実ベクトル空間 `E` で示す。内部は `interior` で表し，平面
（2次元の実内積空間 `V`。座標平面 `EuclideanSpace ℝ (Fin 2)` と複素数平面 `ℂ` を含む）で示す。
-/

@[expose] public section

namespace NyushiMath

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- 四面体の周と内部：四面体 ABCD の点は，AX→ = s AB→ + t AC→ + u AD→（s, t, u ≥ 0，
s + t + u ≤ 1）と表される点 X。 -/
theorem mem_convexHull_tetrahedron_iff {A B C D p : E} :
    p ∈ convexHull ℝ {A, B, C, D} ↔
      ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ s + t + u ≤ 1 ∧
        p = A + s • (B - A) + t • (C - A) + u • (D - A) := by
  constructor
  -- 右辺は4頂点を含む凸集合。
  · intro hp
    refine convexHull_min (t := {p | ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ s + t + u ≤ 1 ∧
      p = A + s • (B - A) + t • (C - A) + u • (D - A)}) ?_ ?_ hp
    · rintro q (rfl | rfl | rfl | rfl)
      · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    · rintro _ ⟨s, t, u, hs, ht, hu, h, rfl⟩ _ ⟨s', t', u', hs', ht', hu', h', rfl⟩ a b ha hb hab
      refine ⟨a * s + b * s', a * t + b * t', a * u + b * u', by positivity, by positivity,
        by positivity, ?_, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left h' hb]
      · linear_combination (norm := module) hab • A
  -- X = (1 - s - t - u)A + sB + tC + uD と4頂点の凸結合で書ける。
  · rintro ⟨s, t, u, hs, ht, hu, h, rfl⟩
    have := (convex_convexHull ℝ ({A, B, C, D} : Set E)).sum_mem
      (t := Finset.univ) (w := ![1 - s - t - u, s, t, u]) (z := ![A, B, C, D])
      (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four]; ring)
      (by simp [Fin.forall_fin_succ, subset_convexHull ℝ _ _])
    convert this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    module

/-- 四面体の周と内部：原点 O と P, Q, R を頂点とする四面体の点は，OX→ = a OP→ + b OQ→ + c OR→
（a, b, c ≥ 0，a + b + c ≤ 1）と表される点 X。`mem_convexHull_tetrahedron_iff` で A = O の場合。 -/
theorem mem_convexHull_tetrahedron_zero_iff {P Q R p : E} :
    p ∈ convexHull ℝ {0, P, Q, R} ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c ≤ 1 ∧ p = a • P + b • Q + c • R := by
  simp [mem_convexHull_tetrahedron_iff]

/-- 三角形の周と内部：三角形 ABC の点は，AX→ = s AB→ + t AC→（s, t ≥ 0，s + t ≤ 1）と表される
点 X。 -/
theorem mem_convexHull_triangle_iff {A B C p : E} :
    p ∈ convexHull ℝ {A, B, C} ↔
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ p = A + s • (B - A) + t • (C - A) := by
  constructor
  -- 右辺は3頂点を含む凸集合。
  · intro hp
    refine convexHull_min (t := {p | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
      p = A + s • (B - A) + t • (C - A)}) ?_ ?_ hp
    · rintro q (rfl | rfl | rfl)
      · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
    · rintro _ ⟨s, t, hs, ht, h, rfl⟩ _ ⟨s', t', hs', ht', h', rfl⟩ a b ha hb hab
      refine ⟨a * s + b * s', a * t + b * t', by positivity, by positivity, ?_, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left h' hb]
      · linear_combination (norm := module) hab • A
  -- X = (1 - s - t)A + sB + tC と3頂点の凸結合で書ける。
  · rintro ⟨s, t, hs, ht, h, rfl⟩
    have := (convex_convexHull ℝ ({A, B, C} : Set E)).sum_mem
      (t := Finset.univ) (w := ![1 - s - t, s, t]) (z := ![A, B, C])
      (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (by simp [Fin.forall_fin_succ, subset_convexHull ℝ _ _])
    convert this using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    module

/-- 三角形の周と内部：原点 O と P, Q を頂点とする三角形の点は，OX→ = a OP→ + b OQ→
（a, b ≥ 0，a + b ≤ 1）と表される点 X。`mem_convexHull_triangle_iff` で A = O の場合。 -/
theorem mem_convexHull_triangle_zero_iff {P Q p : E} :
    p ∈ convexHull ℝ {0, P, Q} ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ p = a • P + b • Q := by
  simp [mem_convexHull_triangle_iff]

/-- 三角形の周と内部（任意の点 O から見た形）：三角形 ABC の点は，
OX→ = a OA→ + b OB→ + c OC→（a, b, c ≥ 0，a + b + c = 1）と表される点 X。
`mem_convexHull_triangle_iff` で a = 1 - s - t，b = s，c = t とおいたもの。 -/
theorem mem_convexHull_triangle_iff_sub {O A B C p : E} :
    p ∈ convexHull ℝ {A, B, C} ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        p - O = a • (A - O) + b • (B - O) + c • (C - O) := by
  rw [mem_convexHull_triangle_iff]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨1 - s - t, s, t, by linarith, hs, ht, by ring, by module⟩
  · rintro ⟨a, b, c, ha, hb, hc, habc, hp⟩
    refine ⟨b, c, hb, hc, by linarith, ?_⟩
    rw [show a = 1 - b - c by linarith] at hp
    linear_combination (norm := module) hp

/-- 四面体の周と内部（任意の点 O から見た形）：四面体 ABCD の点は，
OX→ = a OA→ + b OB→ + c OC→ + d OD→（a, b, c, d ≥ 0，a + b + c + d = 1）と表される点 X。
`mem_convexHull_tetrahedron_iff` で a = 1 - s - t - u，b = s，c = t，d = u とおいたもの。 -/
theorem mem_convexHull_tetrahedron_iff_sub {O A B C D p : E} :
    p ∈ convexHull ℝ {A, B, C, D} ↔
      ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1 ∧
        p - O = a • (A - O) + b • (B - O) + c • (C - O) + d • (D - O) := by
  rw [mem_convexHull_tetrahedron_iff]
  constructor
  · rintro ⟨s, t, u, hs, ht, hu, hstu, rfl⟩
    exact ⟨1 - s - t - u, s, t, u, by linarith, hs, ht, hu, by ring, by module⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, habcd, hp⟩
    refine ⟨b, c, d, hb, hc, hd, by linarith, ?_⟩
    rw [show a = 1 - b - c - d by linarith] at hp
    linear_combination (norm := module) hp

section Interior

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- 三角形の内部：平面上の一直線上にない3点 A, B, C について，三角形 ABC の内部（周を除く）の点は，
AX→ = s AB→ + t AC→（s, t > 0，s + t < 1）と表される点 X。平面は2次元の実内積空間で表す。 -/
theorem mem_interior_convexHull_triangle_iff (hV : Module.finrank ℝ V = 2) {A B C p : V}
    (h : ¬ Collinear ℝ {A, B, C}) :
    p ∈ interior (convexHull ℝ {A, B, C}) ↔
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ p = A + s • (B - A) + t • (C - A) := by
  -- A, B, C はアフィン独立で，平面全体を張るので，アフィン基底をなす。
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have hind : AffineIndependent ℝ ![A, B, C] := affineIndependent_iff_not_collinear_set.2 h
  have htot : affineSpan ℝ (range ![A, B, C]) = ⊤ := by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one, hV]
    simp
  let b : AffineBasis (Fin 3) ℝ V := ⟨![A, B, C], hind, htot⟩
  have hb : range b = {A, B, C} := by
    change range ![A, B, C] = _
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union]
  -- 凸包の内部は，重心座標（A, B, C の重み）がすべて正の点全体。
  rw [← hb, b.interior_convexHull, mem_ofPred_eq]
  constructor
  -- p は重心座標を重みとする A, B, C の重み付き和。
  · intro hp
    have hw := b.sum_coord_apply_eq_one p
    have hp' := b.affineCombination_coord_eq_self p
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hp'
    simp only [Fin.sum_univ_three, show b 0 = A from rfl, show b 1 = B from rfl,
      show b 2 = C from rfl] at hw hp'
    refine ⟨b.coord 1 p, b.coord 2 p, hp 1, hp 2, by linarith [hp 0], ?_⟩
    calc p = b.coord 0 p • A + b.coord 1 p • B + b.coord 2 p • C := hp'.symm
      _ = A + b.coord 1 p • (B - A) + b.coord 2 p • (C - A) := by
        rw [show b.coord 0 p = 1 - b.coord 1 p - b.coord 2 p by linarith]
        module
  -- 逆に，p = (1 - s - t)A + sB + tC の重心座標は 1 - s - t, s, t。
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have hw : ∑ i, ![1 - s - t, s, t] i = 1 := by simp [Fin.sum_univ_three]; ring
    have hm : A + s • (B - A) + t • (C - A) =
        Finset.univ.affineCombination ℝ b ![1 - s - t, s, t] := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
      change _ = ∑ i, ![1 - s - t, s, t] i • ![A, B, C] i
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      module
    intro i
    rw [hm, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
    fin_cases i <;> simp <;> linarith

/-- 三角形の内部：平面上の一直線上にない3点 A, B, C について，三角形 ABC の内部（周を除く）の点は，
X = aA + bB + cC（a, b, c > 0，a + b + c = 1）と表される点 X。
`mem_interior_convexHull_triangle_iff` で a = 1 - s - t，b = s，c = t とおいたもの。 -/
theorem mem_interior_convexHull_triangle_iff_weights (hV : Module.finrank ℝ V = 2) {A B C p : V}
    (h : ¬ Collinear ℝ {A, B, C}) :
    p ∈ interior (convexHull ℝ {A, B, C}) ↔
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ p = a • A + b • B + c • C := by
  rw [mem_interior_convexHull_triangle_iff hV h]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨1 - s - t, s, t, by linarith, hs, ht, by ring, by module⟩
  · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
    refine ⟨b, c, hb, hc, by linarith, ?_⟩
    rw [show a = 1 - b - c by linarith]
    module

/-- 三角形の内部：平面上の原点 O と，O と一直線上にない P, Q を頂点とする三角形の内部（周を除く）
の点は，OX→ = a OP→ + b OQ→（a, b > 0，a + b < 1）と表される点 X。
`mem_interior_convexHull_triangle_iff` で A = O の場合。 -/
theorem mem_interior_convexHull_triangle_zero_iff (hV : Module.finrank ℝ V = 2) {P Q p : V}
    (h : ¬ Collinear ℝ {0, P, Q}) :
    p ∈ interior (convexHull ℝ {0, P, Q}) ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b < 1 ∧ p = a • P + b • Q := by
  simp [mem_interior_convexHull_triangle_iff hV h]

end Interior

/-- 平行四辺形の周と内部：平行四辺形 ABCD（AB→ = DC→）の点は，AX→ = s AB→ + t AD→
（0 ≤ s ≤ 1，0 ≤ t ≤ 1）と表される点 X。 -/
theorem mem_convexHull_parallelogram_iff {A B C D p : E} (h : B - A = C - D) :
    p ∈ convexHull ℝ {A, B, C, D} ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, p = A + s • (B - A) + t • (D - A) := by
  obtain rfl : C = D + (B - A) := by rw [h]; abel
  constructor
  -- 右辺は4頂点を含む凸集合。
  · intro hp
    refine convexHull_min (t := {p | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      p = A + s • (B - A) + t • (D - A)}) ?_ ?_ hp
    · rintro q (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, 0, by simp, by simp⟩
      · exact ⟨1, by simp, 0, by simp, by simp⟩
      · exact ⟨1, by simp, 1, by simp, by module⟩
      · exact ⟨0, by simp, 1, by simp, by simp⟩
    · rintro _ ⟨s, ⟨hs₀, hs₁⟩, t, ⟨ht₀, ht₁⟩, rfl⟩ _ ⟨s', ⟨hs₀', hs₁'⟩, t', ⟨ht₀', ht₁'⟩, rfl⟩
        a b ha hb hab
      refine ⟨a * s + b * s', ⟨by positivity, ?_⟩, a * t + b * t', ⟨by positivity, ?_⟩, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left hs₁ ha, mul_le_mul_of_nonneg_left hs₁' hb]
      · nlinarith [mul_le_mul_of_nonneg_left ht₁ ha, mul_le_mul_of_nonneg_left ht₁' hb]
      · linear_combination (norm := module) hab • A
  -- X = (1 - s)(1 - t)A + s(1 - t)B + stC + (1 - s)tD と4頂点の凸結合で書ける。
  · rintro ⟨s, ⟨hs₀, hs₁⟩, t, ⟨ht₀, ht₁⟩, rfl⟩
    have := (convex_convexHull ℝ ({A, B, D + (B - A), D} : Set E)).sum_mem
      (t := Finset.univ) (w := ![(1 - s) * (1 - t), s * (1 - t), s * t, (1 - s) * t])
      (z := ![A, B, D + (B - A), D])
      (fun i _ ↦ by
        fin_cases i <;> simp <;>
          nlinarith [mul_nonneg (sub_nonneg.2 hs₁) (sub_nonneg.2 ht₁),
            mul_nonneg hs₀ (sub_nonneg.2 ht₁), mul_nonneg hs₀ ht₀,
            mul_nonneg (sub_nonneg.2 hs₁) ht₀])
      (by simp [Fin.sum_univ_four]; ring)
      (by simp [Fin.forall_fin_succ, subset_convexHull ℝ _ _])
    convert this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    module

/-- 平行四辺形の周と内部：原点 O と P, P + Q, Q を頂点とする平行四辺形の点は，
OX→ = s OP→ + t OQ→（0 ≤ s ≤ 1，0 ≤ t ≤ 1）と表される点 X。
`mem_convexHull_parallelogram_iff` で A = O の場合。 -/
theorem mem_convexHull_parallelogram_zero_iff {P Q p : E} :
    p ∈ convexHull ℝ {0, P, P + Q, Q} ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, p = s • P + t • Q := by
  simp [mem_convexHull_parallelogram_iff (A := (0 : E)) (B := P) (C := P + Q) (D := Q)
    (by abel)]

/-- 平行四辺形は斜交座標が 0 以上 1 以下の部分：1次式 f, g が p = f(p) P + g(p) Q を与える
（P, Q を基底とする斜交座標）とき，平行四辺形 O, P, P + Q, Q は 0 ≤ f ≤ 1，0 ≤ g ≤ 1 の部分。
`mem_convexHull_parallelogram_zero_iff` で係数を f, g で表したもの。 -/
theorem convexHull_parallelogram {P Q : E} (f g : E →ₗ[ℝ] ℝ) (hfP : f P = 1) (hfQ : f Q = 0)
    (hgP : g P = 0) (hgQ : g Q = 1) (hrep : ∀ p, f p • P + g p • Q = p) :
    convexHull ℝ {0, P, P + Q, Q} = f ⁻¹' Icc 0 1 ∩ g ⁻¹' Icc 0 1 := by
  ext p
  rw [mem_convexHull_parallelogram_zero_iff]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    simpa [hfP, hfQ, hgP, hgQ] using And.intro hs ht
  · rintro ⟨hf, hg⟩
    exact ⟨f p, hf, g p, hg, (hrep p).symm⟩

end NyushiMath
