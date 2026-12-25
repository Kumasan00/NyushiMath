module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Vector

/-!
# 大阪医科薬科大学 2026年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/LateMedicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.LateMedicine.Problem03

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 O(0, 0, 0)。 -/
noncomputable def O : Space := !₂[0, 0, 0]

/-- 点 A(2, 0, 0)。 -/
noncomputable def A : Space := !₂[2, 0, 0]

/-- 点 B(0, 2, 0)。 -/
noncomputable def B : Space := !₂[0, 2, 0]

/-- 点 C(2, 2, 4)。 -/
noncomputable def C : Space := !₂[2, 2, 4]

/-- (1) の D：原点 O から平面 ABC に下ろした垂線 OD の足。D は平面 ABC 上にあり，OD は平面 ABC に
垂直（平面 ABC 上のどの点 X についても OD→ · DX→ = 0）。 -/
def IsD (D : Space) : Prop :=
  D ∈ affineSpan ℝ {A, B, C} ∧ ∀ X ∈ affineSpan ℝ {A, B, C}, inner ℝ (D - O) (X - D) = 0

/-- 四面体 OABC の4つの面：三角形 OAB，OBC，OCA，ABC（3頂点の凸包）。 -/
noncomputable def faces : Set (Set Space) :=
  {convexHull ℝ {O, A, B}, convexHull ℝ {O, B, C}, convexHull ℝ {O, C, A}, convexHull ℝ {A, B, C}}

/-- 球面 S が面 K に接する：K を含む平面と S の共有点がただ1つで，それが K 上にある。 -/
def Touches (S K : Set Space) : Prop := ∃ P ∈ K, (affineSpan ℝ K : Set Space) ∩ S = {P}

/-- 中心 I，半径 r の球が四面体 OABC に内接する：4つの面のそれぞれに，その面上の点で接する。 -/
def IsInscribed (I : Space) (r : ℝ) : Prop := ∀ K ∈ faces, Touches (Metric.sphere I r) K

/-- 平面 ABC 上の点 X は，AX→ = s AB→ + t AC→ より (2 - 2s, 2s + 2t, 4t) と表される点。 -/
theorem mem_plane_ABC_iff {X : Space} :
    X ∈ affineSpan ℝ {A, B, C} ↔ ∃ s t : ℝ, X = !₂[2 - 2 * s, 2 * s + 2 * t, 4 * t] := by
  rw [NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
  refine exists₂_congr fun s t ↦ ?_
  rw [vsub_eq_sub, sub_eq_iff_eq_add]
  simp only [A, B, C, vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_add_fin_three]
  ring_nf

/-- (1) 点 D の座標は (8/9, 8/9, -4/9)。 -/
theorem part1 (D : Space) : IsD D ↔ D = !₂[8 / 9, 8 / 9, -4 / 9] := by
  constructor
  · rintro ⟨hD, h⟩
    -- OD→ は AB→，AC→ に垂直
    have hA := h A (mem_affineSpan ℝ (by simp))
    have hB := h B (mem_affineSpan ℝ (by simp))
    have hC := h C (mem_affineSpan ℝ (by simp))
    obtain ⟨s, t, rfl⟩ := mem_plane_ABC_iff.1 hD
    simp only [O, A, B, C, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
      at hA hB hC
    have h₁ : 2 * s + t = 1 := by linear_combination (hB - hA) / 4
    have h₂ : s + 5 * t = 0 := by linear_combination (hC - hA) / 4
    rw [NyushiMath.vec_eq_iff_fin_three]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro rfl
    refine ⟨mem_plane_ABC_iff.2 ⟨5 / 9, -1 / 9, by norm_num⟩, fun X hX ↦ ?_⟩
    obtain ⟨s, t, rfl⟩ := mem_plane_ABC_iff.1 hX
    simp only [O, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring

/-- 中心 I，半径 r の球面が三角形 KLM に接する ⟺ 三角形 KLM 上の点 P で，IP = r かつ IP が平面 KLM に
垂直（PK→，PL→，PM→ に垂直）なものがある。 -/
theorem touches_triangle_iff {I K L M : Space} {r : ℝ} :
    Touches (Metric.sphere I r) (convexHull ℝ {K, L, M}) ↔
      ∃ P ∈ convexHull ℝ {K, L, M}, dist P I = r ∧ inner ℝ (K - P) (P - I) = 0 ∧
        inner ℝ (L - P) (P - I) = 0 ∧ inner ℝ (M - P) (P - I) = 0 := by
  refine exists_congr fun P ↦ and_congr_right fun hP ↦ ?_
  rw [affineSpan_convexHull]
  refine (NyushiMath.inter_sphere_eq_singleton_iff ⟨I, r⟩ _ P).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : ∀ X ∈ ({K, L, M} : Set Space), inner ℝ (X - P) (P - I) = 0 := fun X hX ↦
      EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.1
        (h.le_orthRadius (mem_affineSpan ℝ hX))
    exact ⟨h.mem_sphere, h' K (by simp), h' L (by simp), h' M (by simp)⟩
  · refine ⟨h.1, convexHull_subset_affineSpan _ hP, affineSpan_le.2 ?_⟩
    rintro X (rfl | rfl | rfl)
    · exact EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.2 h.2.1
    · exact EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.2 h.2.2.1
    · exact EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.2 h.2.2.2

/-- 内接することは，4つの面 OAB，OBC，OCA，ABC のそれぞれに接すること。 -/
theorem isInscribed_iff {I : Space} {r : ℝ} :
    IsInscribed I r ↔ Touches (Metric.sphere I r) (convexHull ℝ {O, A, B}) ∧
      Touches (Metric.sphere I r) (convexHull ℝ {O, B, C}) ∧
      Touches (Metric.sphere I r) (convexHull ℝ {O, C, A}) ∧
      Touches (Metric.sphere I r) (convexHull ℝ {A, B, C}) := by
  simp [IsInscribed, faces]

/-- 三角形 OAB（平面 z = 0）に接する条件：中心 (a, b, c) と平面の距離が r なので c² = r²。接点
(a, b, 0) は三角形 OAB 上にあるので，a ≧ 0，b ≧ 0，a + b ≦ 2。 -/
theorem touches_OAB {I : Space} {r : ℝ}
    (h : Touches (Metric.sphere I r) (convexHull ℝ {O, A, B})) :
    I 2 ^ 2 = r ^ 2 ∧ 0 ≤ I 0 ∧ 0 ≤ I 1 ∧ I 0 + I 1 ≤ 2 := by
  obtain ⟨P, hP, hr, h₁, h₂, h₃⟩ := touches_triangle_iff.1 h
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := NyushiMath.mem_convexHull_triangle_iff.1 hP
  rw [← hr, NyushiMath.dist_sq_eq_fin_three]
  simp only [O, A, B, NyushiMath.inner_eq_fin_three, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val] at h₁ h₂ h₃ ⊢
  have e₀ : I 0 = 2 * s := by linear_combination (h₁ - h₂) / 2
  have e₁ : I 1 = 2 * t := by linear_combination (h₁ - h₃) / 2
  rw [e₀, e₁]
  exact ⟨by ring, by linarith, by linarith, by linarith⟩

/-- 三角形 OBC（平面 2x - z = 0）に接する条件：中心 (a, b, c) と平面の距離が r なので
(2a - c)² = 5r²。接点の z 座標 c + (2a - c)/5 は 0 以上。 -/
theorem touches_OBC {I : Space} {r : ℝ}
    (h : Touches (Metric.sphere I r) (convexHull ℝ {O, B, C})) :
    (2 * I 0 - I 2) ^ 2 = 5 * r ^ 2 ∧ 0 ≤ I 2 + (2 * I 0 - I 2) / 5 := by
  obtain ⟨P, hP, hr, h₁, h₂, h₃⟩ := touches_triangle_iff.1 h
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := NyushiMath.mem_convexHull_triangle_iff.1 hP
  rw [← hr, NyushiMath.dist_sq_eq_fin_three]
  simp only [O, B, C, NyushiMath.inner_eq_fin_three, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val] at h₁ h₂ h₃ ⊢
  have e₁ : I 1 = 2 * s + 2 * t := by linear_combination (h₁ - h₂) / 2
  have e₀ : I 0 = 10 * t - 2 * I 2 := by linear_combination (h₁ - h₃) / 2 - e₁
  rw [e₀, e₁]
  exact ⟨by ring, by linarith⟩

/-- 三角形 OCA（平面 2y - z = 0）に接する条件：中心 (a, b, c) と平面の距離が r なので
(2b - c)² = 5r²。 -/
theorem touches_OCA {I : Space} {r : ℝ}
    (h : Touches (Metric.sphere I r) (convexHull ℝ {O, C, A})) :
    (2 * I 1 - I 2) ^ 2 = 5 * r ^ 2 := by
  obtain ⟨P, hP, hr, h₁, h₂, h₃⟩ := touches_triangle_iff.1 h
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := NyushiMath.mem_convexHull_triangle_iff.1 hP
  rw [← hr, NyushiMath.dist_sq_eq_fin_three]
  simp only [O, A, C, NyushiMath.inner_eq_fin_three, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val] at h₁ h₂ h₃ ⊢
  have e₀ : I 0 = 2 * s + 2 * t := by linear_combination (h₁ - h₃) / 2
  have e₁ : I 1 = 10 * s - 2 * I 2 := by linear_combination (h₁ - h₂) / 2 - e₀
  rw [e₀, e₁]
  ring

/-- 三角形 ABC（平面 2x + 2y - z = 4）に接する条件：中心 (a, b, c) と平面の距離が r なので
(4 - 2a - 2b + c)² = 9r²。 -/
theorem touches_ABC {I : Space} {r : ℝ}
    (h : Touches (Metric.sphere I r) (convexHull ℝ {A, B, C})) :
    (4 - 2 * I 0 - 2 * I 1 + I 2) ^ 2 = 9 * r ^ 2 := by
  obtain ⟨P, hP, hr, h₁, h₂, h₃⟩ := touches_triangle_iff.1 h
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := NyushiMath.mem_convexHull_triangle_iff.1 hP
  rw [← hr, NyushiMath.dist_sq_eq_fin_three]
  simp only [A, B, C, NyushiMath.inner_eq_fin_three, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val] at h₁ h₂ h₃ ⊢
  -- PI→ は AB→，AC→ に垂直なので，法線ベクトル (2, 2, -1) に平行
  have e₀ : I 0 = 2 - 4 * s - 2 * t + I 1 := by linear_combination (h₂ - h₁) / 2
  have e₁ : I 1 = 2 * s + 10 * t - 2 * I 2 := by linear_combination (h₁ - h₃) / 2
  rw [e₀, e₁]
  ring

/-- 内接球の中心 (a, b, c) は，4つの面のどれについても四面体 OABC と同じ側（内部または面上）にある：
c ≧ 0，2a - c ≧ 0，2b - c ≧ 0，4 - 2a - 2b + c ≧ 0。ある面について外側にあれば，中心から別の面への
接点までの距離が r より大きくなってしまう。 -/
theorem center_inside {I : Space} {r : ℝ} (h : IsInscribed I r) :
    0 ≤ I 2 ∧ 0 ≤ 2 * I 0 - I 2 ∧ 0 ≤ 2 * I 1 - I 2 ∧ 0 ≤ 4 - 2 * I 0 - 2 * I 1 + I 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isInscribed_iff.1 h
  obtain ⟨h₁, ha, hb, hab⟩ := touches_OAB h₁
  obtain ⟨h₂, hz⟩ := touches_OBC h₂
  have h₃ := touches_OCA h₃
  have h₄ := touches_ABC h₄
  have hc : 0 ≤ I 2 := by
    by_contra! hc
    nlinarith
  refine ⟨hc, ?_, ?_, ?_⟩
  · by_contra! hn
    nlinarith
  · by_contra! hn
    nlinarith
  · by_contra! hn
    nlinarith

/-- 半径が 0 以上であること：接点と中心の距離が r。 -/
theorem radius_nonneg {I : Space} {r : ℝ} (h : IsInscribed I r) : 0 ≤ r := by
  obtain ⟨P, -, hr, -⟩ := touches_triangle_iff.1 (isInscribed_iff.1 h).1
  exact hr ▸ dist_nonneg

/-- 内接球の存在：r = 2√5 - 4 のとき，中心 ((√5 + 1)r/2, (√5 + 1)r/2, r) = (3 - √5, 3 - √5, 2√5 - 4)，
半径 r の球は四面体 OABC に内接する。 -/
theorem isInscribed_center :
    IsInscribed !₂[3 - √5, 3 - √5, 2 * √5 - 4] (2 * √5 - 4) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hl : 2 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu : √5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hr : 0 ≤ 2 * √5 - 4 := by linarith
  -- 三角形 KLM 上の点 P = K + s KL→ + t KM→ が接点になることを確かめればよい
  have key {K L M : Space} (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) {P : Space}
      (hP : P = K + s • (L - K) + t • (M - K))
      (hd : dist P !₂[3 - √5, 3 - √5, 2 * √5 - 4] ^ 2 = (2 * √5 - 4) ^ 2)
      (h₁ : inner ℝ (K - P) (P - !₂[3 - √5, 3 - √5, 2 * √5 - 4]) = 0)
      (h₂ : inner ℝ (L - P) (P - !₂[3 - √5, 3 - √5, 2 * √5 - 4]) = 0)
      (h₃ : inner ℝ (M - P) (P - !₂[3 - √5, 3 - √5, 2 * √5 - 4]) = 0) :
      Touches (Metric.sphere !₂[3 - √5, 3 - √5, 2 * √5 - 4] (2 * √5 - 4))
        (convexHull ℝ {K, L, M}) :=
    touches_triangle_iff.2 ⟨P, NyushiMath.mem_convexHull_triangle_iff.2 ⟨s, t, hs, ht, hst, hP⟩,
      (sq_eq_sq₀ dist_nonneg hr).1 hd, h₁, h₂, h₃⟩
  refine isInscribed_iff.2 ⟨?_, ?_, ?_, ?_⟩
  -- 接点は (3 - √5, 3 - √5, 0)
  · refine key (P := !₂[3 - √5, 3 - √5, 0]) ((3 - √5) / 2) ((3 - √5) / 2)
      (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_
    · simp only [O, A, B, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
        NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · rw [NyushiMath.dist_sq_eq_fin_three]
      simp only [Matrix.cons_val]
      ring
    all_goals
      simp only [O, A, B, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
      ring
  -- 接点は (3√5/5 - 1, 3 - √5, 6√5/5 - 2)
  · refine key (P := !₂[3 * √5 / 5 - 1, 3 - √5, 6 * √5 / 5 - 2])
      (2 - 4 * √5 / 5) (3 * √5 / 10 - 1 / 2)
      (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_
    · simp only [O, B, C, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
        NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · rw [NyushiMath.dist_sq_eq_fin_three]
      simp only [Matrix.cons_val]
      linear_combination -(4 / 5) * h5
    all_goals
      simp only [O, B, C, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
      ring
  -- 接点は (3 - √5, 3√5/5 - 1, 6√5/5 - 2)
  · refine key (P := !₂[3 - √5, 3 * √5 / 5 - 1, 6 * √5 / 5 - 2])
      (3 * √5 / 10 - 1 / 2) (2 - 4 * √5 / 5)
      (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_
    · simp only [O, A, C, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
        NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · rw [NyushiMath.dist_sq_eq_fin_three]
      simp only [Matrix.cons_val]
      linear_combination -(4 / 5) * h5
    all_goals
      simp only [O, A, C, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
      ring
  -- 接点は ((1 + √5)/3, (1 + √5)/3, (4√5 - 8)/3)
  · refine key (P := !₂[(1 + √5) / 3, (1 + √5) / 3, (4 * √5 - 8) / 3])
      ((5 - √5) / 6) ((√5 - 2) / 3)
      (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_
    · simp only [A, B, C, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
        NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · rw [NyushiMath.dist_sq_eq_fin_three]
      simp only [Matrix.cons_val]
      ring
    all_goals
      simp only [A, B, C, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
      ring

open MeasureTheory RealInnerProductSpace

/-- 四面体 KLMN の内部または面上の点 X と4つの面で，四面体 KLMN は4つの四面体に分けられる：
V(KLMN) = V(KLMX) + V(KMNX) + V(KNLX) + V(LMNX)。KX→ = s KL→ + t KM→ + u KN→ とおくと，右辺の体積は順に
V(KLMN) の u 倍，s 倍，t 倍，1 - s - t - u 倍。 -/
theorem volume_eq_add {K L M N X : Space} (hX : X ∈ convexHull ℝ {K, L, M, N}) :
    (volume (convexHull ℝ {K, L, M, N})).toReal =
      (volume (convexHull ℝ {K, L, M, X})).toReal + (volume (convexHull ℝ {K, M, N, X})).toReal +
        (volume (convexHull ℝ {K, N, L, X})).toReal +
        (volume (convexHull ℝ {L, M, N, X})).toReal := by
  obtain ⟨s, t, u, hs, ht, hu, hstu, rfl⟩ := NyushiMath.mem_convexHull_tetrahedron_iff.1 hX
  simp only [NyushiMath.volume_tetrahedron, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  have key {d x y z w : ℝ} (hx : x = u * d) (hy : y = s * d) (hz : z = t * d)
      (hw : w = -((1 - s - t - u) * d)) :
      |d| / 6 = |x| / 6 + |y| / 6 + |z| / 6 + |w| / 6 := by
    rw [hx, hy, hz, hw, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu,
      abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ 1 - s - t - u)]
    ring
  refine key ?_ ?_ ?_ ?_ <;> ring

/-- 球の中心 I と，球が接する面 KLM を含む平面との距離は，半径 r。 -/
theorem infDist_eq_radius {I K L M : Space} {r : ℝ}
    (h : Touches (Metric.sphere I r) (convexHull ℝ {K, L, M})) :
    Metric.infDist I (affineSpan ℝ {K, L, M}) = r := by
  obtain ⟨P, hP, hPs⟩ := h
  rw [affineSpan_convexHull] at hPs
  have ht := (NyushiMath.inter_sphere_eq_singleton_iff ⟨I, r⟩ _ P).1 hPs
  rw [NyushiMath.infDist_eq_dist_of_inner_eq_zero ht.mem_space fun X hX ↦ ?_, dist_comm]
  · exact ht.mem_sphere
  · have := EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.1 (ht.le_orthRadius hX)
    rw [vsub_eq_sub, vsub_eq_sub] at this
    rw [← neg_sub P I, inner_neg_left, real_inner_comm, this, neg_zero]

/-- 球の中心 I を頂点，球が接する面 KLM を底面とする四面体の体積は (1/3) △KLM r。 -/
theorem volume_eq_area_mul_radius {I K L M : Space} {r S : ℝ}
    (h : Touches (Metric.sphere I r) (convexHull ℝ {K, L, M})) (hS : 0 ≤ S)
    (hKLM : ‖L -ᵥ K‖ ^ 2 * ‖M -ᵥ K‖ ^ 2 - ⟪L -ᵥ K, M -ᵥ K⟫ ^ 2 = (2 * S) ^ 2) :
    (volume (convexHull ℝ {K, L, M, I})).toReal = 1 / 3 * S * r := by
  rw [NyushiMath.volume_tetrahedron_base_height, infDist_eq_radius h, hKLM,
    Real.sqrt_sq (by positivity)]
  ring

/-- 内接球の中心は四面体 OABC の内部または面上にある。 -/
theorem center_mem {I : Space} {r : ℝ} (h : IsInscribed I r) : I ∈ convexHull ℝ {O, A, B, C} := by
  obtain ⟨hc, ha, hb, hd⟩ := center_inside h
  refine NyushiMath.mem_convexHull_tetrahedron_iff.2
    ⟨(2 * I 0 - I 2) / 4, (2 * I 1 - I 2) / 4, I 2 / 4, by linarith, by linarith, by linarith,
      by linarith, ?_⟩
  simp only [O, A, B, C, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_add_fin_three, NyushiMath.eq_vec_iff_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- (2) 四面体 OABC に内接する球の半径は 2√5 - 4。 -/
theorem part2 (r : ℝ) : (∃ I, IsInscribed I r) ↔ r = 2 * √5 - 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨I, h⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := isInscribed_iff.1 h
    -- 四面体 OABC の体積は 8/3
    have hV : (volume (convexHull ℝ {O, A, B, C})).toReal = 8 / 3 := by
      rw [NyushiMath.volume_tetrahedron, Matrix.det_fin_three]
      norm_num [O, A, B, C]
    -- △OAB = 2，△OBC = △OCA = 2√5，△ABC = 6
    have v₁ := volume_eq_area_mul_radius (S := 2) h₁ (by norm_num) (by
      simp only [NyushiMath.norm_sq_eq_fin_three, NyushiMath.inner_eq_fin_three]
      norm_num [O, A, B])
    have v₂ := volume_eq_area_mul_radius (S := 2 * √5) h₂ (by positivity) (by
      simp only [NyushiMath.norm_sq_eq_fin_three, NyushiMath.inner_eq_fin_three, mul_pow, h5]
      norm_num [O, B, C])
    have v₃ := volume_eq_area_mul_radius (S := 2 * √5) h₃ (by positivity) (by
      simp only [NyushiMath.norm_sq_eq_fin_three, NyushiMath.inner_eq_fin_three, mul_pow, h5]
      norm_num [O, A, C])
    have v₄ := volume_eq_area_mul_radius (S := 6) h₄ (by norm_num) (by
      simp only [NyushiMath.norm_sq_eq_fin_three, NyushiMath.inner_eq_fin_three]
      norm_num [A, B, C])
    -- 体積を比べて 8/3 = (1/3)(2 + 2√5 + 2√5 + 6)r
    have e := volume_eq_add (center_mem h)
    rw [hV, v₁, v₂, v₃, v₄] at e
    linear_combination (2 - √5) * 3 / 4 * e - r * h5
  · rintro rfl
    exact ⟨_, isInscribed_center⟩

namespace Alt.Distance

/-- (2) 別解（点と平面の距離）：四面体 OABC に内接する球の半径は 2√5 - 4。 -/
theorem part2 (r : ℝ) : (∃ I, IsInscribed I r) ↔ r = 2 * √5 - 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨I, h⟩
    have hr := radius_nonneg h
    obtain ⟨hc, ha, hb, hd⟩ := center_inside h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := isInscribed_iff.1 h
    -- 中心と4つの面の距離が r で，中心は四面体の側にあるので，絶対値が外れる
    have e₁ : I 2 = r := (sq_eq_sq₀ hc hr).1 (touches_OAB h₁).1
    have e₂ : 2 * I 0 - I 2 = √5 * r :=
      (sq_eq_sq₀ ha (by positivity)).1 (by rw [(touches_OBC h₂).1, mul_pow, h5])
    have e₃ : 2 * I 1 - I 2 = √5 * r :=
      (sq_eq_sq₀ hb (by positivity)).1 (by rw [touches_OCA h₃, mul_pow, h5])
    have e₄ : 4 - 2 * I 0 - 2 * I 1 + I 2 = 3 * r :=
      (sq_eq_sq₀ hd (by positivity)).1 (by rw [touches_ABC h₄]; ring)
    -- 辺々を加えて (2√5 + 4)r = 4
    have e : (2 * √5 + 4) * r = 4 := by linear_combination -e₁ - e₂ - e₃ - e₄
    linear_combination (√5 - 2) / 2 * e - 2 * r * h5 / 2
  · rintro rfl
    exact ⟨_, isInscribed_center⟩

end Alt.Distance

end NyushiMath.OMPU.Y2026.LateMedicine.Problem03
