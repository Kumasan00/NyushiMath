module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Vector
import NyushiMath.Lib.Volume

/-!
# 北海道大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.LateScience.Problem04

open MeasureTheory Real EuclideanGeometry RealInnerProductSpace

/-- -1 < t < 1 で -(1/3)(1 - t²)^{3/2} の導関数は t√(1 - t²)。 -/
theorem hasDerivAt_antideriv {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ -(1 / 3) * (1 - t ^ 2) ^ ((3 : ℝ) / 2)) (t * √(1 - t ^ 2)) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub 1)
  have h2 := (h1.rpow_const (p := (3 : ℝ) / 2) (Or.inl hpos.ne')).const_mul (-(1 / 3))
  convert h2 using 1
  rw [Real.sqrt_eq_rpow]
  norm_num
  ring

/-- (1) ∫ t√(1 - t²) dt = -(1/3)(1 - t²)^{3/2} + K（K は積分定数）。 -/
theorem part1 (F : ℝ → ℝ) :
    (∀ t ∈ Set.Ioo (-1) 1, HasDerivAt F (t * √(1 - t ^ 2)) t) ↔
      ∃ K, ∀ t ∈ Set.Ioo (-1) 1, F t = -(1 / 3) * (1 - t ^ 2) ^ ((3 : ℝ) / 2) + K := by
  constructor
  · intro hF
    obtain ⟨K, hK⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f := fun t ↦ F t - -(1 / 3) * (1 - t ^ 2) ^ ((3 : ℝ) / 2))
      (fun t ht ↦ ((hF t ht).sub (hasDerivAt_antideriv ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ((hF t ht).sub (hasDerivAt_antideriv ht)).deriv.trans (sub_self _))
    refine ⟨K, fun t ht ↦ ?_⟩
    have := hK t ht
    linarith
  · rintro ⟨K, hK⟩ t ht
    refine ((hasDerivAt_antideriv ht).add_const K).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact hK y hy

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 中心 c，半径 1 で，ベクトル n に垂直な平面上の円板：c を通り n に垂直な平面上の点で，
c からの距離が 1 以下のもの全体。 -/
def disk (c n : Space) : Set Space := {X | ⟪X - c, n⟫ = 0 ∧ dist X c ≤ 1}

/-- 円板 `disk c n` の周：c を通り n に垂直な平面上の点で，c からの距離が 1 のもの全体。 -/
def rim (c n : Space) : Set Space := {X | ⟪X - c, n⟫ = 0 ∧ dist X c = 1}

/-- 底面 T：中心 O，半径 1 で，直線 OO' に垂直な円板（O' は U の中心）。 -/
def T (O O' : Space) : Set Space := disk O (O' - O)

/-- 底面 U：中心 O'，半径 1 で，直線 OO' に垂直な円板。 -/
def U (O O' : Space) : Set Space := disk O' (O' - O)

/-- 底面 T，U をもつ直円柱 S：T 上の点 X と U 上の点 Y で，XY が中心を結ぶ線分 OO' と平行で同じ
長さ（Y - X = O' - O）であるものを結ぶ線分（母線）の和集合。 -/
def S (O O' : Space) : Set Space :=
  {P | ∃ X ∈ T O O', ∃ Y ∈ U O O', Y - X = O' - O ∧ P ∈ segment ℝ X Y}

/-- 設定：S の高さは 1（OO' = 1），A，B は T の周上の 2 点で直線 AB と O との距離は √2/2，
C は O から直線 AB に下ろした垂線と直線 AB の交点，D は U の周上の点で CD ⊥ AB かつ ∠OCD は鋭角。 -/
def Setting (O O' A B C D : Space) : Prop :=
  dist O O' = 1 ∧
    A ∈ rim O (O' - O) ∧ B ∈ rim O (O' - O) ∧ A ≠ B ∧
    Metric.infDist O (line[ℝ, A, B] : Set Space) = √2 / 2 ∧
    C ∈ line[ℝ, A, B] ∧ ⟪O - C, B - A⟫ = 0 ∧
    D ∈ rim O' (O' - O) ∧ ⟪D - C, B - A⟫ = 0 ∧ ∠ O C D < π / 2

/-- 3 点 A，B，D を含む平面 α。 -/
noncomputable def α (A B D : Space) : AffineSubspace ℝ Space := affineSpan ℝ {A, B, D}

/-- S を α で分割してできる 2 つの立体のうち O を含む方 V：S から α を除いた集合の，O を含む
連結成分の閉包（切り口を含める）。 -/
noncomputable def V (O O' A B D : Space) : Set Space :=
  closure (connectedComponentIn (S O O' \ (α A B D : Set Space)) O)

/-- 点 E において直線 OC と垂直に交わる平面 β：E を通り，方向が直線 OC の方向の直交補空間である
平面。 -/
noncomputable def β (O C E : Space) : AffineSubspace ℝ Space :=
  AffineSubspace.mk' E (line[ℝ, O, C]).directionᗮ

/-- 直線 AB 上の点 C が O から AB に下ろした垂線の足（OC ⊥ AB）ならば，O と直線 AB の距離は OC。 -/
theorem infDist_line_eq_dist {O A B C : Space} (hC : C ∈ line[ℝ, A, B])
    (hOC : ⟪O - C, B - A⟫ = 0) :
    Metric.infDist O (line[ℝ, A, B] : Set Space) = dist O C := by
  have : Nonempty (line[ℝ, A, B]) := ⟨⟨C, hC⟩⟩
  have hproj : (orthogonalProjection line[ℝ, A, B] O : Space) = C := by
    refine coe_orthogonalProjection_eq_iff_mem.2 ⟨hC, ?_⟩
    rw [direction_affineSpan, vectorSpan_pair_rev,
      Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, vsub_eq_sub,
      real_inner_comm, hOC]
  rw [← dist_orthogonalProjection_eq_infDist, hproj]

/-- 条件を満たす配置が存在する。 -/
theorem exists_setting : ∃ O O' A B C D : Space, Setting O O' A B C D := by
  set h : ℝ := √2 / 2 with hh
  have h2 : h ^ 2 = 1 / 2 := by rw [hh, div_pow, sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 < h := by positivity
  refine ⟨0, !₂[0, 0, 1], !₂[-h, h, 0], !₂[-h, -h, 0], !₂[-h, 0, 0], !₂[1, 0, 1], ?_⟩
  have hC : (!₂[-h, 0, 0] : Space) ∈ line[ℝ, !₂[-h, h, 0], !₂[-h, -h, 0]] := by
    convert AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) (!₂[-h, h, 0] : Space)
      !₂[-h, -h, 0] using 1
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply]; ring
  have hOC : ⟪(0 : Space) - !₂[-h, 0, 0], !₂[-h, -h, 0] - !₂[-h, h, 0]⟫ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, hC, hOC, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_three]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_three, h2]; norm_num
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_three, h2]; norm_num
  · intro hAB
    have := congrArg (fun p : Space ↦ p 1) hAB
    simp at this
    linarith
  · rw [infDist_line_eq_dist hC hOC, EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_three, h2]
    field_simp
    rw [sq_sqrt (by norm_num)]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_three]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  · rw [EuclideanGeometry.angle, ← not_le,
      ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
    nlinarith

/-- 正規直交基底 b₀, b₁, b₂ の内積：⟪bᵢ, bⱼ⟫ は i = j なら 1，そうでなければ 0。 -/
theorem inner_basis (b : OrthonormalBasis (Fin 3) ℝ Space) (i j : Fin 3) :
    ⟪b i, b j⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 b.orthonormal i j

/-- 正規直交基底 b₀, b₁, b₂ による成分表示：x = ⟪b₀, x⟫b₀ + ⟪b₁, x⟫b₁ + ⟪b₂, x⟫b₂。 -/
theorem eq_sum_basis (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) :
    x = ⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • b 1 + ⟪b 2, x⟫ • b 2 := by
  conv_lhs => rw [← b.sum_repr x]
  simp [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply]

/-- 正規直交基底 b₀, b₁, b₂ の成分による大きさ：‖x‖² = ⟪b₀, x⟫² + ⟪b₁, x⟫² + ⟪b₂, x⟫²。 -/
theorem norm_sq_eq_basis (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) :
    ‖x‖ ^ 2 = ⟪b 0, x⟫ ^ 2 + ⟪b 1, x⟫ ^ 2 + ⟪b 2, x⟫ ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [OrthonormalBasis.repr_apply_apply, sq_abs]

/-- 座標の設定：O を原点とし，C から O へ向かう向きを x 軸（b₀），AB の向きを y 軸（b₁），O から
O' へ向かう向きを z 軸（b₂）とする正規直交基底がとれる。このとき C = (-√2/2, 0, 0)，
A = (-√2/2, -√2/2, 0)，B = (-√2/2, √2/2, 0)，O' = (0, 0, 1)，D = (1, 0, 1)。 -/
theorem exists_frame {O O' A B C D : Space} (h : Setting O O' A B C D) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
      b 2 = O' - O ∧ O - C = (√2 / 2) • b 0 ∧ B - C = (√2 / 2) • b 1 ∧
        A - C = -(√2 / 2) • b 1 ∧ D - O' = b 0 := by
  obtain ⟨hOO', ⟨hA1, hA2⟩, ⟨hB1, hB2⟩, hAB, hinf, hC, hOC, ⟨hD1, hD2⟩, hDC, hang⟩ := h
  have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  -- 底面の法線 w = O' - O
  have hw : ‖O' - O‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hOO'
  -- C = A + r(B - A)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, C - A = r • (B - A) := by
    have := AffineSubspace.vsub_mem_direction hC (left_mem_affineSpan_pair ℝ A B)
    rw [direction_affineSpan, vectorSpan_pair_rev] at this
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨r, hr.symm⟩
  have hCw : ⟪C - O, O' - O⟫ = 0 := by
    have : C - O = (1 - r) • (A - O) + r • (B - O) := by
      rw [show C = C - A + A by abel, hr]; module
    rw [this, inner_add_left, inner_smul_left, inner_smul_left, hA1, hB1]; simp
  have hOCn : ‖O - C‖ = √2 / 2 := by
    rw [← dist_eq_norm, ← infDist_line_eq_dist hC hOC, hinf]
  have hBA : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
  -- |A - C|² = |B - C|² = 1/2 より r = 1/2
  have hAO : ‖A - O‖ = 1 := by rw [← dist_eq_norm]; exact hA2
  have hBO : ‖B - O‖ = 1 := by rw [← dist_eq_norm]; exact hB2
  have hA' : ‖A - O‖ ^ 2 = r ^ 2 * ‖B - A‖ ^ 2 + 1 / 2 := by
    have : A - O = -(r • (B - A)) - (O - C) := by rw [← hr]; abel
    rw [this, norm_sub_sq_real, inner_neg_left, inner_smul_left, real_inner_comm, hOC, norm_neg,
      norm_smul, hOCn, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, hs2]
    simp; ring
  have hB' : ‖B - O‖ ^ 2 = (1 - r) ^ 2 * ‖B - A‖ ^ 2 + 1 / 2 := by
    have : B - O = (1 - r) • (B - A) - (O - C) := by
      rw [sub_smul, one_smul, ← hr]; abel
    rw [this, norm_sub_sq_real, inner_smul_left, real_inner_comm, hOC,
      norm_smul, hOCn, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, hs2]
    norm_num
  have hr2 : r = 1 / 2 := by
    have hn : 0 < ‖B - A‖ ^ 2 := by positivity
    rw [hAO] at hA'; rw [hBO] at hB'
    have : (r ^ 2 - (1 - r) ^ 2) * ‖B - A‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  subst hr2
  have hBC : B - C = (1 / 2 : ℝ) • (B - A) := by
    rw [show B - C = (B - A) - (C - A) by abel, hr]; module
  have hAC : A - C = -((1 / 2 : ℝ) • (B - A)) := by rw [← hr]; abel
  have hBAn : ‖B - A‖ ^ 2 = 2 := by rw [hAO] at hA'; linarith
  -- 正規直交系 u = √2(O - C)，v = √2(B - C)，w = O' - O
  set u := √2 • (O - C) with hu
  set v := √2 • (B - C) with hv
  set w := O' - O with hw'
  have hBAw : ⟪B - A, w⟫ = 0 := by
    rw [show B - A = (B - O) - (A - O) by abel, inner_sub_left, hA1, hB1, sub_zero]
  have hss : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, hOCn, Real.norm_eq_abs, abs_of_pos hs0]
    linear_combination hss / 2
  have hBAn' : ‖B - A‖ = √2 := by rw [← hBAn, Real.sqrt_sq (norm_nonneg _)]
  have hvn : ‖v‖ = 1 := by
    rw [hv, hBC, smul_smul, norm_smul, Real.norm_eq_abs, hBAn', abs_of_pos (by positivity)]
    linear_combination hss / 2
  have huv : ⟪u, v⟫ = 0 := by
    rw [hu, hv, hBC, inner_smul_left, inner_smul_right, inner_smul_right, hOC]; simp
  have huw : ⟪u, w⟫ = 0 := by
    rw [hu, inner_smul_left, show O - C = -(C - O) by abel, inner_neg_left, hCw]; simp
  have hvw : ⟪v, w⟫ = 0 := by
    rw [hv, hBC, smul_smul, inner_smul_left, hBAw]; simp
  have hon : Orthonormal ℝ ![u, v, w] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hun, hvn, hw, huv, huw, hvw, real_inner_comm u, real_inner_comm v]
  let b : OrthonormalBasis (Fin 3) ℝ Space :=
    (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hb : ⇑b = ![u, v, w] := by
    simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hb0 : b 0 = u := by rw [hb]; rfl
  have hb1 : b 1 = v := by rw [hb]; rfl
  have hb2 : b 2 = w := by rw [hb]; rfl
  have hhs : √2 / 2 * √2 = 1 := by linear_combination hss / 2
  refine ⟨b, hb2, ?_, ?_, ?_, ?_⟩
  · rw [hb0, hu, smul_smul, hhs, one_smul]
  · rw [hb1, hv, smul_smul, hhs, one_smul]
  · rw [hb1, hv, smul_smul, neg_mul, hhs, neg_one_smul, hAC, hBC]
  -- D - O' = u
  set d := D - O' with hd
  have hdv : ⟪v, d⟫ = 0 := by
    have h1 : D - C = d + w + (O - C) := by rw [hd, hw']; abel
    have hwBA : ⟪w, B - A⟫ = 0 := by rw [real_inner_comm]; exact hBAw
    rw [h1, inner_add_left, inner_add_left, hwBA, hOC, add_zero, add_zero] at hDC
    rw [hv, hBC, smul_smul, inner_smul_left, real_inner_comm, hDC, mul_zero]
  have hdw : ⟪w, d⟫ = 0 := by rw [real_inner_comm]; exact hD1
  have hdn : ‖d‖ = 1 := by rw [hd, ← dist_eq_norm]; exact hD2
  have hsum := b.sum_repr d
  simp only [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply, hb0, hb1, hb2, hdv, hdw,
    zero_smul, add_zero] at hsum
  have habs : |⟪u, d⟫| = 1 := by
    have := congrArg norm hsum
    rwa [norm_smul, hun, mul_one, Real.norm_eq_abs, hdn] at this
  -- ∠OCD が鋭角より ⟪u, d⟫ = 1
  have hpos : 0 < ⟪O - C, D - C⟫ := by
    rw [EuclideanGeometry.angle, ← not_le,
      ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle] at hang
    simpa using hang
  have hOCu : O - C = (√2 / 2) • u := by rw [hu, smul_smul, hhs, one_smul]
  have hDCu : D - C = d + w + (√2 / 2) • u := by rw [← hOCu, hd, hw']; abel
  rw [hDCu, hOCu, inner_smul_left, inner_add_right, inner_add_right, inner_smul_right, huw,
    real_inner_self_eq_norm_sq, hun] at hpos
  simp only [RCLike.conj_to_real] at hpos
  have hc : ⟪u, d⟫ = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 habs with h1 | h1
    · exact h1
    · rw [h1] at hpos
      have : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      have : √2 / 2 * (-1 + 0 + √2 / 2 * 1 ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      exact absurd hpos (not_lt.2 this.le)
  rw [hb0, ← hsum, hc, one_smul]

/-- 直円柱 S は x² + y² ≤ 1，0 ≤ z ≤ 1（座標は `exists_frame` の基底による）。 -/
theorem mem_S_iff {O O' : Space} {b : OrthonormalBasis (Fin 3) ℝ Space} (hb2 : b 2 = O' - O)
    (P : Space) :
    P ∈ S O O' ↔ ⟪b 0, P - O⟫ ^ 2 + ⟪b 1, P - O⟫ ^ 2 ≤ 1 ∧ 0 ≤ ⟪b 2, P - O⟫ ∧
      ⟪b 2, P - O⟫ ≤ 1 := by
  have hin := inner_basis b
  constructor
  · rintro ⟨X, ⟨hX1, hX2⟩, Y, -, hXY, hP⟩
    rw [segment_eq_image'] at hP
    obtain ⟨θ, hθ, rfl⟩ := hP
    rw [hXY, ← hb2] at *
    have hX3 : ⟪b 2, X - O⟫ = 0 := by rw [real_inner_comm]; exact hX1
    have hXn := norm_sq_eq_basis b (X - O)
    rw [← dist_eq_norm, hX3] at hXn
    have : X + θ • b 2 - O = (X - O) + θ • b 2 := by abel
    simp only [this, inner_add_right, inner_smul_right, hin, hX3]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_one, zero_add]
    refine ⟨?_, hθ.1, hθ.2⟩
    nlinarith [dist_nonneg (x := X) (y := O)]
  · rintro ⟨h1, h2, h3⟩
    set z := ⟪b 2, P - O⟫
    have hX : P - z • b 2 - O = (P - O) - z • b 2 := by abel
    have hY : P - z • b 2 + b 2 - O' = (P - O) - z • b 2 := by
      rw [show O' = O + b 2 by rw [hb2]; abel]; abel
    have hi0 : ⟪b 0, (P - O) - z • b 2⟫ = ⟪b 0, P - O⟫ := by
      simp [inner_sub_right, inner_smul_right, hin]
    have hi1 : ⟪b 1, (P - O) - z • b 2⟫ = ⟪b 1, P - O⟫ := by
      simp [inner_sub_right, inner_smul_right, hin]
    have hi2 : ⟪b 2, (P - O) - z • b 2⟫ = 0 := by
      simp [inner_sub_right, inner_smul_right, z]
    have hn : ‖(P - O) - z • b 2‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq_basis b, hi0, hi1, hi2]
      linarith
    refine ⟨P - z • b 2, ⟨?_, ?_⟩, P - z • b 2 + b 2, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hX, ← hb2, real_inner_comm, hi2]
    · rw [dist_eq_norm, hX]; exact hn
    · rw [hY, ← hb2, real_inner_comm, hi2]
    · rw [dist_eq_norm, hY]; exact hn
    · rw [← hb2]; abel
    · rw [segment_eq_image']
      exact ⟨z, ⟨h2, h3⟩, by module⟩

/-- 平面 α は (1 + √2/2)z = x + √2/2（座標は `exists_frame` の基底による）。 -/
theorem mem_α_iff {O O' A B C D : Space} {b : OrthonormalBasis (Fin 3) ℝ Space}
    (hb2 : b 2 = O' - O) (hOC : O - C = (√2 / 2) • b 0) (hBC : B - C = (√2 / 2) • b 1)
    (hAC : A - C = -(√2 / 2) • b 1) (hD : D - O' = b 0) (P : Space) :
    P ∈ (α A B D : Set Space) ↔ (1 + √2 / 2) * ⟪b 2, P - O⟫ = ⟪b 0, P - O⟫ + √2 / 2 := by
  have hAO : A - O = -(√2 / 2) • b 0 - (√2 / 2) • b 1 := by
    rw [show A - O = (A - C) - (O - C) by abel, hAC, hOC]; module
  have hBO : B - O = -(√2 / 2) • b 0 + (√2 / 2) • b 1 := by
    rw [show B - O = (B - C) - (O - C) by abel, hBC, hOC]; module
  have hDO : D - O = b 0 + b 2 := by
    rw [show D - O = (D - O') + (O' - O) by abel, hD, hb2]
  have hh : (0 : ℝ) < √2 / 2 := by positivity
  constructor
  · intro hP
    let L : Space →ₗ[ℝ] ℝ := (1 + √2 / 2) • innerₛₗ ℝ (b 2) - innerₛₗ ℝ (b 0)
    have hL : ∀ X : Space, X ∈ AffineSubspace.mk' A (LinearMap.ker L) ↔
        (1 + √2 / 2) * ⟪b 2, X - O⟫ = ⟪b 0, X - O⟫ + √2 / 2 := by
      intro X
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub,
        show X - A = (X - O) - (A - O) by abel, hAO]
      simp only [Fin.isValue, neg_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        innerₛₗ_apply_apply, inner_sub_right, inner_neg_right, inner_smul_right, ne_eq,
        Fin.reduceEq, not_false_eq_true, OrthonormalBasis.inner_eq_zero, mul_zero, neg_zero,
        sub_self, sub_zero, smul_eq_mul, inner_self_eq_norm_sq_to_K,
        OrthonormalBasis.norm_eq_one, ringHom_apply, one_pow, mul_one, zero_ne_one,
        sub_neg_eq_add, L]
      constructor <;> intro h <;> linarith
    have hsub : (α A B D : AffineSubspace ℝ Space) ≤ AffineSubspace.mk' A (LinearMap.ker L) := by
      refine affineSpan_le.2 ?_
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rw [SetLike.mem_coe, hL]
      rcases hX with rfl | rfl | rfl
      · rw [hAO]; simp [inner_sub_right, inner_smul_right]
      · rw [hBO]; simp [inner_add_right, inner_smul_right]
      · rw [hDO]; simp [inner_add_right]
    exact (hL P).1 (hsub hP)
  · intro hP
    set x := ⟪b 0, P - O⟫
    set y := ⟪b 1, P - O⟫
    set z := ⟪b 2, P - O⟫
    refine NyushiMath.mem_affineSpan_of_vsub_eq (O := O) (a := (1 - z - y / (√2 / 2)) / 2)
      (b := (1 - z + y / (√2 / 2)) / 2) (c := z) (by ring) ?_
    simp only [vsub_eq_sub]
    rw [hAO, hBO, hDO, eq_sum_basis b (P - O)]
    have hx : x = (1 + √2 / 2) * z - √2 / 2 := by linarith
    change x • b 0 + y • b 1 + z • b 2 = _
    rw [hx]
    match_scalars <;> field_simp <;> ring

/-- V は x² + y² ≤ 1，0 ≤ z，(1 + √2/2)z ≤ x + √2/2 で表される立体（S のうち平面 α の O の側の
部分に切り口を加えたもの）。 -/
theorem V_eq {O O' A B C D : Space} {b : OrthonormalBasis (Fin 3) ℝ Space}
    (hb2 : b 2 = O' - O) (hOC : O - C = (√2 / 2) • b 0) (hBC : B - C = (√2 / 2) • b 1)
    (hAC : A - C = -(√2 / 2) • b 1) (hD : D - O' = b 0) :
    V O O' A B D = {P | ⟪b 0, P - O⟫ ^ 2 + ⟪b 1, P - O⟫ ^ 2 ≤ 1 ∧ 0 ≤ ⟪b 2, P - O⟫ ∧
      (1 + √2 / 2) * ⟪b 2, P - O⟫ ≤ ⟪b 0, P - O⟫ + √2 / 2} := by
  have hh : (0 : ℝ) < √2 / 2 := by positivity
  have hh1 : √2 / 2 < 1 := by
    have : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  -- O を中心に縮小した点の成分
  have hsc : ∀ (P : Space) (θ : ℝ) (i : Fin 3),
      ⟪b i, (1 - θ) • O + θ • P - O⟫ = θ * ⟪b i, P - O⟫ := by
    intro P θ i
    rw [show (1 - θ) • O + θ • P - O = θ • (P - O) by module, inner_smul_right]
  set K : Set Space := {P | ⟪b 0, P - O⟫ ^ 2 + ⟪b 1, P - O⟫ ^ 2 ≤ 1 ∧ 0 ≤ ⟪b 2, P - O⟫ ∧
      ⟪b 2, P - O⟫ ≤ 1 ∧ (1 + √2 / 2) * ⟪b 2, P - O⟫ < ⟪b 0, P - O⟫ + √2 / 2} with hK
  have hOK : O ∈ K := by simp [hK, hh]
  have hKS : K ⊆ S O O' \ (α A B D : Set Space) := by
    rintro P ⟨h1, h2, h3, h4⟩
    refine ⟨(mem_S_iff hb2 P).2 ⟨h1, h2, h3⟩, fun hP ↦ ?_⟩
    rw [mem_α_iff hb2 hOC hBC hAC hD] at hP
    linarith
  have hKc : IsPreconnected K := by
    refine (StarConvex.isPathConnected ?_ hOK).isConnected.isPreconnected
    rintro P ⟨h1, h2, h3, h4⟩ a θ ha hθ hab
    rw [show a = 1 - θ by linarith]
    simp only [hK, Set.mem_ofPred_eq, hsc]
    have hθ1 : θ ≤ 1 := by linarith
    refine ⟨?_, by positivity, by nlinarith, ?_⟩
    · nlinarith [sq_nonneg θ, sq_nonneg ⟪b 0, P - O⟫, sq_nonneg ⟪b 1, P - O⟫,
        mul_le_mul_of_nonneg_left hθ1 hθ]
    · rcases eq_or_lt_of_le hθ1 with rfl | hlt
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_left h4.le hθ]
  have hcomp : connectedComponentIn (S O O' \ (α A B D : Set Space)) O = K := by
    refine Set.Subset.antisymm ?_ (hKc.subset_connectedComponentIn hOK hKS)
    have hu : IsOpen {P : Space | (1 + √2 / 2) * ⟪b 2, P - O⟫ < ⟪b 0, P - O⟫ + √2 / 2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have hv : IsOpen {P : Space | ⟪b 0, P - O⟫ + √2 / 2 < (1 + √2 / 2) * ⟪b 2, P - O⟫} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have hsub := isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv
      (Set.disjoint_left.2 fun P h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; linarith)
      (fun P hP ↦ by
        have hP' := connectedComponentIn_subset _ _ hP
        have hne : ¬ (1 + √2 / 2) * ⟪b 2, P - O⟫ = ⟪b 0, P - O⟫ + √2 / 2 := by
          rw [← mem_α_iff hb2 hOC hBC hAC hD]; exact hP'.2
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl h
        · exact Or.inr h)
      ⟨O, mem_connectedComponentIn (hKS hOK), by simp [hh]⟩
    intro P hP
    have hPS := (mem_S_iff hb2 P).1 (connectedComponentIn_subset _ _ hP).1
    exact ⟨hPS.1, hPS.2.1, hPS.2.2, hsub hP⟩
  rw [V, hcomp]
  apply Set.Subset.antisymm
  · refine closure_minimal (fun P hP ↦ ⟨hP.1, hP.2.1, hP.2.2.2.le⟩) ?_
    simp only [Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  · rintro P ⟨h1, h2, h3⟩
    have hx1 : ⟪b 0, P - O⟫ ≤ 1 := by nlinarith [sq_nonneg ⟪b 1, P - O⟫]
    refine mem_closure_of_tendsto (f := fun θ : ℝ ↦ (1 - θ) • O + θ • P)
      (b := nhdsWithin 1 (Set.Iio 1))
      ?_ ?_
    · have : Continuous fun θ : ℝ ↦ (1 - θ) • O + θ • P := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
      simp only [hK, Set.mem_ofPred_eq, hsc]
      obtain ⟨hθ0, hθ1⟩ := hθ
      refine ⟨?_, by positivity, ?_, ?_⟩
      · nlinarith [sq_nonneg ⟪b 0, P - O⟫, sq_nonneg ⟪b 1, P - O⟫, mul_pos hθ0 hθ0]
      · nlinarith
      · nlinarith

/-- 直線 OC は x 軸：E が直線 OC 上にあることと E - O = ⟪b₀, E - O⟫b₀ は同値。 -/
theorem mem_line_OC_iff {O C : Space} {b : OrthonormalBasis (Fin 3) ℝ Space}
    (hOC : O - C = (√2 / 2) • b 0) (E : Space) :
    E ∈ line[ℝ, O, C] ↔ E - O = ⟪b 0, E - O⟫ • b 0 := by
  have hh : (√2 / 2 : ℝ) ≠ 0 := by positivity
  have hdir : (line[ℝ, O, C]).direction = ℝ ∙ b 0 := by
    rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub, hOC, Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ hh)]
  constructor
  · intro hE
    have := AffineSubspace.vsub_mem_direction hE (left_mem_affineSpan_pair ℝ O C)
    rw [hdir, vsub_eq_sub] at this
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 this
    rw [← hk]
    simp [inner_smul_right]
  · intro hE
    have : E = (E - O) +ᵥ O := by simp
    rw [this]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (left_mem_affineSpan_pair ℝ O C)
    rw [hdir, hE]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- x 軸上の点 E = (k, 0, 0) と C = (-√2/2, 0, 0) の距離は |k + √2/2|。 -/
theorem dist_C_eq {O C E : Space} {b : OrthonormalBasis (Fin 3) ℝ Space}
    (hOC : O - C = (√2 / 2) • b 0) {k : ℝ} (hE : E - O = k • b 0) :
    dist C E = |k + √2 / 2| := by
  rw [dist_comm, dist_eq_norm, show E - C = (E - O) + (O - C) by abel, hE, hOC, ← add_smul,
    norm_smul, b.orthonormal.1 0, mul_one, Real.norm_eq_abs]

/-- 点 E を通り直線 OC に垂直な平面 β は，x 座標が E と等しい点全体。 -/
theorem mem_β_iff {O C E : Space} {b : OrthonormalBasis (Fin 3) ℝ Space}
    (hOC : O - C = (√2 / 2) • b 0) (P : Space) :
    P ∈ β O C E ↔ ⟪b 0, P - O⟫ = ⟪b 0, E - O⟫ := by
  have hh : (√2 / 2 : ℝ) ≠ 0 := by positivity
  rw [β, AffineSubspace.mem_mk', direction_affineSpan, vectorSpan_pair, vsub_eq_sub, vsub_eq_sub,
    hOC, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hh),
    Submodule.mem_orthogonal_singleton_iff_inner_right,
    show P - E = (P - O) - (E - O) by abel, inner_sub_right, sub_eq_zero]

/-- -√2/2 ≤ t ≤ 1 のとき，平面 x = t による V の切り口は横 2√(1 - t²)，縦 (t + √2/2)/(1 + √2/2) の
長方形で，面積はその積。 -/
theorem volume_rect {t : ℝ} (ht : t ∈ Set.Icc (-(√2 / 2)) 1) :
    volume {w : ℝ × ℝ | t ^ 2 + w.1 ^ 2 ≤ 1 ∧ 0 ≤ w.2 ∧ (1 + √2 / 2) * w.2 ≤ t + √2 / 2} =
      ENNReal.ofReal (2 * √(1 - t ^ 2) * ((t + √2 / 2) / (1 + √2 / 2))) := by
  have hh : (0 : ℝ) < 1 + √2 / 2 := by positivity
  have hh1 : √2 / 2 < 1 := by
    have : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have h1 : 0 ≤ 1 - t ^ 2 := by
    have := mul_nonneg (sub_nonneg.2 ht.2) (show 0 ≤ 1 + t by linarith [ht.1])
    nlinarith
  have hset : {w : ℝ × ℝ | t ^ 2 + w.1 ^ 2 ≤ 1 ∧ 0 ≤ w.2 ∧ (1 + √2 / 2) * w.2 ≤ t + √2 / 2} =
      Set.Icc (-√(1 - t ^ 2)) (√(1 - t ^ 2)) ×ˢ Set.Icc 0 ((t + √2 / 2) / (1 + √2 / 2)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, le_div_iff₀ hh, ← Real.sq_le h1]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h2, by linarith⟩
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith [Real.sqrt_nonneg (1 - t ^ 2)])]
  congr 1
  ring

/-- 平面 x = t 上の点 (t, p₀, p₁) を (p₀, p₁) で表す写像は距離を保つ。 -/
theorem isometry_section (b : OrthonormalBasis (Fin 3) ℝ Space) (O : Space) (t : ℝ) :
    Isometry (fun p : EuclideanSpace ℝ (Fin 2) ↦ O + t • b 0 + p 0 • b 1 + p 1 • b 2) := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  conv_lhs => rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_basis b]
  rw [EuclideanSpace.dist_eq p q, Fin.sum_univ_two]
  congr 1
  simp [inner_add_right, inner_sub_right, inner_smul_right, Real.dist_eq, sq_abs]

/-- 平面 β（x = t）による V の切り口は，平面 x = t 上の長方形。 -/
theorem section_eq {O O' A B C D : Space} {b : OrthonormalBasis (Fin 3) ℝ Space}
    (hb2 : b 2 = O' - O) (hOC : O - C = (√2 / 2) • b 0) (hBC : B - C = (√2 / 2) • b 1)
    (hAC : A - C = -(√2 / 2) • b 1) (hD : D - O' = b 0) {E : Space} {t : ℝ}
    (hE : E - O = t • b 0) :
    (β O C E : Set Space) ∩ V O O' A B D =
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ O + t • b 0 + p 0 • b 1 + p 1 • b 2) ''
        {p | t ^ 2 + p 0 ^ 2 ≤ 1 ∧ 0 ≤ p 1 ∧ (1 + √2 / 2) * p 1 ≤ t + √2 / 2} := by
  have htE : ⟪b 0, E - O⟫ = t := by rw [hE]; simp [inner_smul_right]
  ext P
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_β_iff hOC, V_eq hb2 hOC hBC hAC hD,
    Set.mem_ofPred_eq, Set.mem_image, htE]
  constructor
  · rintro ⟨hx, h1, h2, h3⟩
    refine ⟨!₂[⟪b 1, P - O⟫, ⟪b 2, P - O⟫], ?_, ?_⟩
    · simp only [hx] at h1 h3
      simpa using ⟨h1, h2, h3⟩
    · have := eq_sum_basis b (P - O)
      rw [hx] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_assoc, add_assoc, ← add_assoc (t • b 0), ← this]
      abel
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    have hc : ∀ i, ⟪b i, O + t • b 0 + p 0 • b 1 + p 1 • b 2 - O⟫ =
        ⟪b i, t • b 0 + p 0 • b 1 + p 1 • b 2⟫ := fun i ↦ by congr 1; abel
    simp only [hc, inner_add_right, inner_smul_right]
    simp only [Fin.isValue, inner_self_eq_norm_sq_to_K, OrthonormalBasis.norm_eq_one, ringHom_apply,
      one_pow, mul_one, ne_eq, zero_ne_one, not_false_eq_true, OrthonormalBasis.inner_eq_zero,
      mul_zero, add_zero, Fin.reduceEq, one_ne_zero, zero_add, true_and]
    exact ⟨h1, h2, h3⟩

/-- 平面 β（x = t）による V の切り口の面積は 2√(1 - t²)(t + √2/2)/(1 + √2/2)。 -/
theorem area_section {O O' A B C D : Space} {b : OrthonormalBasis (Fin 3) ℝ Space}
    (hb2 : b 2 = O' - O) (hOC : O - C = (√2 / 2) • b 0) (hBC : B - C = (√2 / 2) • b 1)
    (hAC : A - C = -(√2 / 2) • b 1) (hD : D - O' = b 0) {E : Space} {t : ℝ}
    (ht : t ∈ Set.Icc (-(√2 / 2)) 1) (hE : E - O = t • b 0) :
    (μHE[2] ((β O C E : Set Space) ∩ V O O' A B D)).toReal =
      2 * √(1 - t ^ 2) * ((t + √2 / 2) / (1 + √2 / 2)) := by
  rw [section_eq hb2 hOC hBC hAC hD hE, (isometry_section b O t).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← NyushiMath.volume_preimage_toLp_fin_two]
  have : (fun w : ℝ × ℝ ↦ (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2))) ⁻¹'
      {p | t ^ 2 + p 0 ^ 2 ≤ 1 ∧ 0 ≤ p 1 ∧ (1 + √2 / 2) * p 1 ≤ t + √2 / 2} =
      {w : ℝ × ℝ | t ^ 2 + w.1 ^ 2 ≤ 1 ∧ 0 ≤ w.2 ∧ (1 + √2 / 2) * w.2 ≤ t + √2 / 2} := by
    ext w; simp
  rw [this, volume_rect ht, ENNReal.toReal_ofReal]
  have h1 : 0 ≤ t + √2 / 2 := by linarith [ht.1]
  positivity

/-- (2) 直線 OC と V の共通部分の点 E について，t = CE - √2/2 のとりうる値の範囲は
-√2/2 ≤ t ≤ 1 で，β による V の切り口の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は
2(√2t + 1)√(1 - t²)/(√2 + 1)。 -/
theorem part2 {O O' A B C D : Space} (h : Setting O O' A B C D) :
    (∀ t, (∃ E ∈ (line[ℝ, O, C] : Set Space) ∩ V O O' A B D, dist C E - √2 / 2 = t) ↔
      t ∈ Set.Icc (-(√2 / 2)) 1) ∧
    ∀ E ∈ (line[ℝ, O, C] : Set Space) ∩ V O O' A B D, ∀ t, dist C E - √2 / 2 = t →
      (μHE[2] ((β O C E : Set Space) ∩ V O O' A B D)).toReal =
        2 * (√2 * t + 1) * √(1 - t ^ 2) / (√2 + 1) := by
  obtain ⟨b, hb2, hOC, hBC, hAC, hD⟩ := exists_frame h
  -- 直線 OC と V の共通部分の点 E は E - O = t b₀（-√2/2 ≤ t ≤ 1）で，CE - √2/2 = t
  have key : ∀ E ∈ (line[ℝ, O, C] : Set Space) ∩ V O O' A B D,
      E - O = ⟪b 0, E - O⟫ • b 0 ∧ ⟪b 0, E - O⟫ ∈ Set.Icc (-(√2 / 2)) 1 ∧
        dist C E - √2 / 2 = ⟪b 0, E - O⟫ := by
    rintro E ⟨hE1, hE2⟩
    have hE := (mem_line_OC_iff hOC E).1 hE1
    rw [V_eq hb2 hOC hBC hAC hD] at hE2
    obtain ⟨h1, -, h3⟩ := hE2
    rw [hE] at h1 h3
    simp only [Fin.isValue, inner_smul_right, inner_self_eq_norm_sq_to_K,
      OrthonormalBasis.norm_eq_one, ringHom_apply, one_pow, mul_one, ne_eq, one_ne_zero,
      not_false_eq_true, OrthonormalBasis.inner_eq_zero, mul_zero, OfNat.ofNat_ne_zero, zero_pow,
      add_zero, sq_le_one_iff_abs_le_one, Fin.reduceEq] at h1 h3
    have hx : -(√2 / 2) ≤ ⟪b 0, E - O⟫ := by linarith
    refine ⟨hE, ⟨hx, (abs_le.1 h1).2⟩, ?_⟩
    rw [dist_C_eq hOC hE, abs_of_nonneg (by linarith)]
    ring
  refine ⟨fun t ↦ ⟨?_, fun ht ↦ ?_⟩, ?_⟩
  · rintro ⟨E, hE, rfl⟩
    rw [(key E hE).2.2]
    exact (key E hE).2.1
  · have hE : (O + t • b 0) - O = t • b 0 := by abel
    have htE : ⟪b 0, (O + t • b 0) - O⟫ = t := by rw [hE]; simp [inner_smul_right]
    refine ⟨O + t • b 0, ⟨?_, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, mem_line_OC_iff hOC, htE, hE]
    · rw [V_eq hb2 hOC hBC hAC hD]
      simp only [Set.mem_ofPred_eq, hE, inner_smul_right]
      simp only [Fin.isValue, inner_self_eq_norm_sq_to_K, OrthonormalBasis.norm_eq_one,
        ringHom_apply, one_pow, mul_one, ne_eq, one_ne_zero, not_false_eq_true,
        OrthonormalBasis.inner_eq_zero, mul_zero, OfNat.ofNat_ne_zero, zero_pow, add_zero,
        sq_le_one_iff_abs_le_one, Fin.reduceEq, Std.le_refl, true_and]
      have hh1 : √2 / 2 < 1 := by
        have : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
        linarith
      exact ⟨abs_le.2 ⟨by linarith [ht.1], ht.2⟩, by linarith [ht.1]⟩
    · rw [dist_C_eq hOC hE, abs_of_nonneg (by linarith [ht.1])]
      ring
  · rintro E hE t rfl
    obtain ⟨hE1, hE2, hE3⟩ := key E hE
    rw [hE3, area_section hb2 hOC hBC hAC hD hE2 hE1]
    have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    field_simp
    linear_combination (√(1 - ⟪b 0, E - O⟫ ^ 2) * (1 - ⟪b 0, E - O⟫)) * hs

/-- (1) の不定積分より ∫_{-√2/2}^1 t√(1 - t²) dt = √2/12。 -/
theorem integral_t_sqrt :
    ∫ t in -(√2 / 2)..1, t * √(1 - t ^ 2) = √2 / 12 := by
  have hh1 : √2 / 2 < 1 := by
    have : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hh0 : 0 ≤ √2 / 2 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
    (f := fun t : ℝ ↦ -(1 / 3) * (1 - t ^ 2) ^ ((3 : ℝ) / 2))
    ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)).const_mul _).continuousOn
    (fun t ht ↦ hasDerivAt_antideriv ⟨by linarith [ht.1], ht.2⟩)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have h1 : (1 : ℝ) - (-(√2 / 2)) ^ 2 = 1 / 2 := by rw [neg_sq, div_pow, hs]; norm_num
  have h2 : ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) = √2 / 4 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow, show (1 : ℝ) / 2 = (√2 / 2) ^ 2 by rw [div_pow, hs]; norm_num,
      Real.sqrt_sq (by positivity)]
    linear_combination (√2 / 8) * hs
  simp only [one_pow, sub_self, h1, h2]
  rw [Real.zero_rpow (by norm_num)]
  ring

/-- ∫_{-√2/2}^1 √(1 - t²) dt = 3π/8 + 1/4：0 から 1 までは四分円 π/4，-√2/2 から 0 までは対称性より
0 から √2/2 までと同じで，中心角 π/4 の扇形と直角三角形の面積の和 π/8 + 1/4。 -/
theorem integral_sqrt :
    ∫ t in -(√2 / 2)..1, √(1 - t ^ 2) = 3 * π / 8 + 1 / 4 := by
  have hc : Continuous fun t : ℝ ↦ √(1 - t ^ 2) := by fun_prop
  -- 0 から 1 までは四分円
  have hq : ∫ t in (0 : ℝ)..1, √(1 - t ^ 2) = π / 4 := by
    simpa using NyushiMath.integral_sqrt_sq_sub_sq_zero (r := 1) zero_le_one
  -- -√2/2 から √2/2 までは中心角 π/2 の扇形と2つの直角三角形
  have hs : ∫ t in -(√2 / 2)..√2 / 2, √(1 - t ^ 2) = π / 4 + 1 / 2 := by
    have := NyushiMath.integral_sqrt_sq_sub_sq (r := 1) (θ := π / 4) zero_le_one
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    simp only [one_mul, one_pow, Real.sin_pi_div_four, Real.cos_pi_div_four] at this
    rw [this]
    have : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
    linear_combination this / 4
  -- 対称性より -√2/2 から 0 までは 0 から √2/2 までと同じ
  have he := NyushiMath.integral_of_even (f := fun t ↦ √(1 - t ^ 2)) (fun t ↦ by simp)
    (hc.intervalIntegrable 0 (√2 / 2))
  have hn : ∫ t in -(√2 / 2)..0, √(1 - t ^ 2) = ∫ t in (0 : ℝ)..√2 / 2, √(1 - t ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := √2 / 2) (fun t ↦ √(1 - t ^ 2))
    simp only [neg_sq, neg_zero] at this
    exact this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hq, hn]
  linarith

/-- 断面積の積分：∫_{-√2/2}^1 2√(1 - t²)(t + √2/2)/(1 + √2/2) dt = (√2 - 1)(3π/4 + 5/6)。 -/
theorem integral_area :
    ∫ t in -(√2 / 2)..1, 2 * √(1 - t ^ 2) * ((t + √2 / 2) / (1 + √2 / 2)) =
      (√2 - 1) * (3 * π / 4 + 5 / 6) := by
  have hc1 : Continuous fun t : ℝ ↦ t * √(1 - t ^ 2) := by fun_prop
  have hc2 : Continuous fun t : ℝ ↦ √(1 - t ^ 2) := by fun_prop
  have heq : (fun t : ℝ ↦ 2 * √(1 - t ^ 2) * ((t + √2 / 2) / (1 + √2 / 2))) = fun t ↦
      2 / (1 + √2 / 2) * (t * √(1 - t ^ 2)) + 2 * (√2 / 2) / (1 + √2 / 2) * √(1 - t ^ 2) := by
    ext t; ring
  rw [heq, intervalIntegral.integral_add ((hc1.intervalIntegrable _ _).const_mul _)
    ((hc2.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_t_sqrt, integral_sqrt]
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  field_simp
  linear_combination (-1920 - 1728 * π) * hs

/-- 座標で表した V の体積：V の体積は，`exists_frame` の基底による座標 (x, y, z) で
x² + y² ≤ 1，0 ≤ z，(1 + √2/2)z ≤ x + √2/2 と表される立体の体積に等しい（座標変換は体積を変えない）。 -/
theorem volume_V_eq {O O' A B C D : Space} (h : Setting O O' A B C D) :
    volume (V O O' A B D) = volume {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧
      0 ≤ q 2 ∧ (1 + √2 / 2) * q 2 ≤ q 0 + √2 / 2} := by
  obtain ⟨b, hb2, hOC, hBC, hAC, hD⟩ := exists_frame h
  set Vq : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ 0 ≤ q 2 ∧
    (1 + √2 / 2) * q 2 ≤ q 0 + √2 / 2} with hVq
  have hpre : V O O' A B D = (fun P ↦ b.repr (P - O)) ⁻¹' Vq := by
    rw [V_eq hb2 hOC hBC hAC hD]
    ext P
    simp only [hVq, Set.mem_preimage, Set.mem_ofPred_eq, OrthonormalBasis.repr_apply_apply]
  have hmp : MeasurePreserving (fun P ↦ b.repr (P - O)) volume volume :=
    b.repr.measurePreserving.comp (measurePreserving_sub_right volume O)
  have hVqc : IsClosed Vq := by
    simp only [hVq, Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  rw [hpre, hmp.measure_preimage hVqc.measurableSet.nullMeasurableSet]

/-- (3) V の体積は (√2 - 1)(3π/4 + 5/6)。 -/
theorem part3 {O O' A B C D : Space} (h : Setting O O' A B C D) :
    (volume (V O O' A B D)).toReal = (√2 - 1) * (3 * π / 4 + 5 / 6) := by
  have hh : (0 : ℝ) < 1 + √2 / 2 := by positivity
  have hh1 : √2 / 2 < 1 := by
    have : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  rw [volume_V_eq h, ← NyushiMath.volume_preimage_toLp_fin_three]
  set W : Set (ℝ × ℝ × ℝ) := {q | q.1 ^ 2 + q.2.1 ^ 2 ≤ 1 ∧ 0 ≤ q.2.2 ∧
    (1 + √2 / 2) * q.2.2 ≤ q.1 + √2 / 2} with hW
  have hWeq : (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
      {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ 0 ≤ q 2 ∧
        (1 + √2 / 2) * q 2 ≤ q 0 + √2 / 2} = W := by
    ext q; simp [hW]
  have hWc : IsClosed W := by
    simp only [hW, Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  have hWx : ∀ q ∈ W, q.1 ∈ Set.Icc (-(√2 / 2)) 1 := by
    rintro q ⟨h1, h2, h3⟩
    exact ⟨by nlinarith, by nlinarith [sq_nonneg q.2.1]⟩
  have hWb : Bornology.IsBounded W := by
    refine ((Metric.isBounded_Icc (-1 : ℝ) 1).prod ((Metric.isBounded_Icc (-1 : ℝ) 1).prod
      (Metric.isBounded_Icc (0 : ℝ) 1))).subset ?_
    rintro q hq
    obtain ⟨h1, h2, h3⟩ := hq
    have hx := hWx q ⟨h1, h2, h3⟩
    refine ⟨⟨by linarith [hx.1], hx.2⟩, ⟨?_, ?_⟩, h2, ?_⟩
    · nlinarith [sq_nonneg q.1]
    · nlinarith [sq_nonneg q.1]
    · nlinarith [hx.2]
  rw [hWeq, NyushiMath.volume_eq_integral_slice hWc.measurableSet hWb (by linarith) hWx,
    ← integral_area]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  simp only [hW, Set.mem_ofPred_eq]
  rw [volume_rect ht, ENNReal.toReal_ofReal]
  have : 0 ≤ t + √2 / 2 := by linarith [ht.1]
  positivity

namespace Alt.HorizontalSlice

/-- 弓形の面積：0 ≤ φ ≤ π のとき，単位円の x ≥ cos φ の部分の面積
∫_{cos φ}^1 2√(1 - x²) dx は φ - sin φ cos φ（中心角 2φ の扇形から三角形を除いたもの）。
x = cos u と置換する。 -/
theorem integral_segment {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    ∫ x in cos φ..1, 2 * √(1 - x ^ 2) = φ - sin φ * cos φ := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := φ) (b := 0)
    (f := cos) (f' := fun u ↦ -sin u) (g := fun x ↦ 2 * √(1 - x ^ 2))
    (fun u _ ↦ hasDerivAt_cos u) (by fun_prop) (by fun_prop)
  rw [cos_zero] at h
  rw [← h]
  have hc : ∀ u ∈ Set.uIcc φ 0,
      ((fun x ↦ 2 * √(1 - x ^ 2)) ∘ cos) u * -sin u = -(2 * sin u ^ 2) := by
    intro u hu
    rw [Set.uIcc_of_ge hφ.1] at hu
    have hs : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans hφ.2)
    simp only [Function.comp_apply]
    rw [show 1 - cos u ^ 2 = sin u ^ 2 by rw [← sin_sq_add_cos_sq u]; ring, Real.sqrt_sq hs]
    ring
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [sin_zero, cos_zero]
  ring

/-- 高さ z（0 ≤ z ≤ 1）の平面による V の切り口：座標で x² + y² ≤ 1，(1 + √2/2)z ≤ x + √2/2 の部分は
2曲線 y = ±√(1 - x²) で挟まれた (1 + √2/2)z - √2/2 ≤ x ≤ 1 の部分で，面積は
∫_{(1 + √2/2)z - √2/2}^1 2√(1 - x²) dx。 -/
theorem area_slice {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    (volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ 1 ∧ 0 ≤ z ∧
      (1 + √2 / 2) * z ≤ w.1 + √2 / 2}).toReal =
      ∫ x in (1 + √2 / 2) * z - √2 / 2..1, 2 * √(1 - x ^ 2) := by
  have hh1 : √2 / 2 < 1 := by
    have : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hh0 : 0 ≤ √2 / 2 := by positivity
  have hc1 : (1 + √2 / 2) * z - √2 / 2 ≤ 1 := by nlinarith [hz.2]
  have hc0 : -(√2 / 2) ≤ (1 + √2 / 2) * z - √2 / 2 := by nlinarith [hz.1]
  have hset : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ 1 ∧ 0 ≤ z ∧ (1 + √2 / 2) * z ≤ w.1 + √2 / 2} =
      {w : ℝ × ℝ | w.1 ∈ Set.Icc ((1 + √2 / 2) * z - √2 / 2) 1 ∧
        w.2 ∈ Set.Icc (-√(1 - w.1 ^ 2)) (√(1 - w.1 ^ 2))} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩
      have h0 : 0 ≤ 1 - w.1 ^ 2 := by nlinarith [sq_nonneg w.2]
      have := (Real.sq_le h0).1 (by linarith)
      exact ⟨⟨by linarith, by nlinarith [sq_nonneg w.2]⟩, this⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h0 : 0 ≤ 1 - w.1 ^ 2 := by nlinarith
      have := (Real.sq_le h0).2 h3
      exact ⟨by linarith, hz.1, by linarith⟩
  have hc : Continuous fun x : ℝ ↦ √(1 - x ^ 2) := by fun_prop
  have := NyushiMath.area_between (f := fun x ↦ -√(1 - x ^ 2)) (g := fun x ↦ √(1 - x ^ 2))
    (by fun_prop) (by fun_prop) hc1 (hc.neg.integrableOn_Icc) hc.integrableOn_Icc
    (fun x _ ↦ by linarith [Real.sqrt_nonneg (1 - x ^ 2)])
  rw [hset, this]
  congr 1
  ext x
  ring

/-- ∫_0^{3π/4} (φ - sin φ cos φ) sin φ dφ = (√2/2)(3π/4 + 5/6)：原始関数は
-φ cos φ + sin φ - sin³φ/3（第1項は部分積分，第2項は u = sin φ の置換）。 -/
theorem integral_segment_sin :
    ∫ φ in (0 : ℝ)..3 * π / 4, (φ - sin φ * cos φ) * sin φ = √2 / 2 * (3 * π / 4 + 5 / 6) := by
  have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) (3 * π / 4),
      HasDerivAt (fun φ ↦ -φ * cos φ + sin φ - sin φ ^ 3 / 3) ((φ - sin φ * cos φ) * sin φ) φ := by
    intro φ _
    have e1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) φ := (hasDerivAt_id' φ).neg
    have := ((e1.mul (hasDerivAt_cos φ)).add (hasDerivAt_sin φ)).sub
      (((hasDerivAt_sin φ).pow 3).div_const 3)
    convert this using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have h1 : cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  have h2 : sin (3 * π / 4) = √2 / 2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  simp only [h1, h2, sin_zero, cos_zero]
  linear_combination (-(√2 / 24)) * hs

/-- (3) 別解（水平な断面）：V の体積は (√2 - 1)(3π/4 + 5/6)。 -/
theorem part3 {O O' A B C D : Space} (h : Setting O O' A B C D) :
    (volume (V O O' A B D)).toReal = (√2 - 1) * (3 * π / 4 + 5 / 6) := by
  have hh : (0 : ℝ) < 1 + √2 / 2 := by positivity
  have hh1 : √2 / 2 < 1 := by
    have : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  rw [volume_V_eq h, ← NyushiMath.volume_preimage_toLp_fin_three_rotate]
  set W : Set (ℝ × ℝ × ℝ) := {q | q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 ∧ 0 ≤ q.1 ∧
    (1 + √2 / 2) * q.1 ≤ q.2.1 + √2 / 2} with hW
  have hWeq : (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.2.1, q.2.2, q.1] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
      {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ 0 ≤ q 2 ∧
        (1 + √2 / 2) * q 2 ≤ q 0 + √2 / 2} = W := by
    ext q; simp [hW]
  have hWc : IsClosed W := by
    simp only [hW, Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  have hWz : ∀ q ∈ W, q.1 ∈ Set.Icc 0 1 := by
    rintro q ⟨h1, h2, h3⟩
    have hx : q.2.1 ≤ 1 := by nlinarith [sq_nonneg q.2.2, sq_nonneg (q.2.1 - 1)]
    exact ⟨h2, by nlinarith⟩
  have hWb : Bornology.IsBounded W := by
    refine ((Metric.isBounded_Icc (0 : ℝ) 1).prod ((Metric.isBounded_Icc (-1 : ℝ) 1).prod
      (Metric.isBounded_Icc (-1 : ℝ) 1))).subset ?_
    rintro q hq
    have hz := hWz q hq
    obtain ⟨h1, h2, h3⟩ := hq
    exact ⟨hz, ⟨by nlinarith [sq_nonneg q.2.2], by nlinarith [sq_nonneg q.2.2]⟩,
      by nlinarith [sq_nonneg q.2.1], by nlinarith [sq_nonneg q.2.1]⟩
  -- 高さ z の断面積を z の関数 g(z) とする
  set g : ℝ → ℝ := fun z ↦ ∫ x in (1 + √2 / 2) * z - √2 / 2..1, 2 * √(1 - x ^ 2) with hg
  have hcF : Continuous fun x : ℝ ↦ 2 * √(1 - x ^ 2) := by fun_prop
  have hgc : Continuous g := by
    have : g = fun z ↦ -∫ x in (1 : ℝ)..(1 + √2 / 2) * z - √2 / 2, 2 * √(1 - x ^ 2) := by
      ext z; simp only [hg]; exact intervalIntegral.integral_symm _ _
    rw [this]
    exact ((intervalIntegral.continuous_primitive (fun a b ↦ hcF.intervalIntegrable a b) 1).comp
      (by fun_prop)).neg
  rw [hWeq, NyushiMath.volume_eq_integral_slice hWc.measurableSet hWb zero_le_one hWz]
  rw [intervalIntegral.integral_congr (g := g) fun z hz ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hz
    exact area_slice hz]
  -- z = (cos φ + √2/2)/(1 + √2/2) と置換する（φ は 3π/4 から 0 まで）
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 3 * π / 4) (b := 0)
    (f := fun φ ↦ (cos φ + √2 / 2) / (1 + √2 / 2)) (f' := fun φ ↦ -sin φ / (1 + √2 / 2)) (g := g)
    (fun φ _ ↦ ((hasDerivAt_cos φ).add_const _).div_const _) (by fun_prop) hgc
  have hz0 : (cos (3 * π / 4) + √2 / 2) / (1 + √2 / 2) = 0 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]; simp
  have hz1 : (cos 0 + √2 / 2) / (1 + √2 / 2) = 1 := by rw [cos_zero]; field_simp
  simp only [hz0, hz1] at hsub
  rw [← hsub]
  have hc : ∀ φ ∈ Set.uIcc (3 * π / 4) 0, (g ∘ fun φ ↦ (cos φ + √2 / 2) / (1 + √2 / 2)) φ *
      (-sin φ / (1 + √2 / 2)) = -((φ - sin φ * cos φ) * sin φ / (1 + √2 / 2)) := by
    intro φ hφ
    rw [Set.uIcc_of_ge (by positivity)] at hφ
    simp only [Function.comp_apply, hg]
    rw [show (1 + √2 / 2) * ((cos φ + √2 / 2) / (1 + √2 / 2)) - √2 / 2 = cos φ by field_simp; ring,
      integral_segment ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩]
    ring
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg,
    intervalIntegral.integral_symm,
    neg_neg, intervalIntegral.integral_div, integral_segment_sin]
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  field_simp
  linear_combination (-1 : ℝ) * hs

end Alt.HorizontalSlice

end NyushiMath.Hokkaido.Y2025.LateScience.Problem04
