module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.MeanInequality
import NyushiMath.Lib.RegularPolygon
import NyushiMath.Lib.Sum
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Vector

/-!
# 早稲田大学 2025年度入試 教育学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Education/Problem01/README.md)

(3) の角柱の頂点は，一方の底面の頂点 `P 0`，…，`P 4` と，もう一方の底面の頂点 `Q 0`，…，`Q 4`
（`P i` と `Q i` を結ぶ線分が側面の辺）で表す。4点の選び方は，10個の頂点の番号（`P i` は `Sum.inl i`，`Q i` は
`Sum.inr i`）の4元部分集合で表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Education.Problem01

open EuclideanGeometry MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- (1) の数：-1² + 2² - 3² + 4² - … - (2k - 1)² + (2k)²。 -/
def altSum (k : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 (2 * k), (-1) ^ i * (i : ℤ) ^ 2

/-- 点 A(1, 0)。 -/
noncomputable def A : Plane := !₂[1, 0]

/-- 点 B(0, -1)。 -/
noncomputable def B : Plane := !₂[0, -1]

/-- 点 C(-1, 1)。 -/
noncomputable def C : Plane := !₂[-1, 1]

/-- O は △PQR の外心：P，Q，R から等距離な点。 -/
def IsCircumcenter (P Q R O : Plane) : Prop := dist O P = dist O Q ∧ dist O Q = dist O R

/-- 点 X を点 O を中心として反時計回りに θ だけ回転した点。 -/
noncomputable def rotate (O : Plane) (θ : ℝ) (X : Plane) : Plane :=
  !₂[O 0 + (cos θ * (X 0 - O 0) - sin θ * (X 1 - O 1)),
    O 1 + (sin θ * (X 0 - O 0) + cos θ * (X 1 - O 1))]

/-- 頂点 P から対辺 QR またはその延長に下ろした垂線（P を通り QR に垂直な直線）。 -/
def perpendicular (P Q R : Plane) : Set Plane := {X | inner ℝ (X - P) (R - Q) = 0}

/-- H は △PQR の垂心：3頂点から対辺またはその延長に下ろした3本の垂線の交点。 -/
def IsOrthocenter (P Q R H : Plane) : Prop :=
  H ∈ perpendicular P Q R ∧ H ∈ perpendicular Q R P ∧ H ∈ perpendicular R P Q

/-- (2) の対象：△ABC をその外心 O を中心として反時計回りに π/3 だけ回転して得られる三角形の垂心
全体。 -/
def rotatedOrthocenters : Set Plane :=
  {H | ∃ O, IsCircumcenter A B C O ∧
    IsOrthocenter (rotate O (π / 3) A) (rotate O (π / 3) B) (rotate O (π / 3) C) H}

/-- P₀P₁P₂P₃P₄ は空間内の正5角形：同一平面上にあるへこみのない5角形（各辺を通る直線に関して，残りの
頂点がすべて同じ側にある）で，辺の長さがすべて等しく，内角の大きさがすべて等しい。添字は mod 5 で
考える。 -/
def IsRegularPentagon (P : Fin 5 → Space) : Prop :=
  Coplanar ℝ (Set.range P) ∧
    (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, P i, P (i + 1)].SSameSide (P j) (P k)) ∧
    (∀ i j, dist (P i) (P (i + 1)) = dist (P j) (P (j + 1))) ∧
    ∀ i j, ∠ (P (i - 1)) (P i) (P (i + 1)) = ∠ (P (j - 1)) (P j) (P (j + 1))

/-- P₀…P₄ と Q₀…Q₄ は，底面が正5角形である5角柱の2つの底面：P₀…P₄ は正5角形で，Q₀…Q₄ は
それを底面に平行でないベクトル v だけ平行移動したもの。 -/
def IsPentagonalPrism (P Q : Fin 5 → Space) : Prop :=
  IsRegularPentagon P ∧ ∃ v ∉ vectorSpan ℝ (Set.range P), ∀ i, Q i = P i + v

/-- 5角柱の10個の頂点。 -/
def vertex (P Q : Fin 5 → Space) : Fin 5 ⊕ Fin 5 → Space := Sum.elim P Q

/-- 5角柱の頂点から相異なる4点を選ぶ選び方：頂点の番号の4元部分集合（どれも同様に確からしい）。 -/
def choices : Finset (Finset (Fin 5 ⊕ Fin 5)) := Finset.univ.powersetCard 4

open scoped Classical in
/-- (3) の確率：選んだ4点が同一平面上にある選び方の，選び方全体に対する割合。 -/
noncomputable def coplanarProb (P Q : Fin 5 → Space) : ℚ :=
  (choices.filter fun s : Finset (Fin 5 ⊕ Fin 5) ↦
    Coplanar ℝ (vertex P Q '' s)).card / choices.card

/-- (4) の条件：ABCD は四面体（4点は同一平面上にない）で，辺 AB，BC，CD，DA の長さは 1。 -/
def IsTetrahedron (A B C D : Space) : Prop :=
  ¬ Coplanar ℝ ({A, B, C, D} : Set Space) ∧
    dist A B = 1 ∧ dist B C = 1 ∧ dist C D = 1 ∧ dist D A = 1

/-- 四面体 ABCD（4点 A，B，C，D の凸包）の体積。 -/
noncomputable def tetraVolume (A B C D : Space) : ℝ :=
  (volume (convexHull ℝ ({A, B, C, D} : Set Space))).toReal

/-- (4) の対象：条件を満たす四面体 ABCD の体積のとりうる値全体。 -/
def volumes : Set ℝ := {V | ∃ A B C D, IsTetrahedron A B C D ∧ tetraVolume A B C D = V}

/-- 座標平面を空間の平面 z = 0 とみなす等長写像 (x, y) ↦ (x, y, 0)。 -/
noncomputable def toSpace : Plane →ₗᵢ[ℝ] Space where
  toFun X := !₂[X 0, X 1, 0]
  map_add' X Y := by simp [NyushiMath.vec_add_fin_three]
  map_smul' t X := by simp [NyushiMath.vec_smul_fin_three]
  norm_map' X := by
    simp [NyushiMath.norm_eq_fin_three, NyushiMath.norm_eq_fin_two]

/-- 底面が正5角形である5角柱は存在する。 -/
theorem exists_isPentagonalPrism : ∃ P Q, IsPentagonalPrism P Q := by
  -- 平面 z = 0 の上の正5角形を，(0, 0, 1) だけ平行移動する。
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩
  obtain ⟨V, -, -, hside, hlen, hang⟩ := NyushiMath.exists_regularPolygon (E := Plane) 5
    (by norm_num) 0 !₂[1, 0] one_pos (by simp [NyushiMath.norm_eq_fin_two])
  refine ⟨fun i ↦ toSpace (V i), fun i ↦ toSpace (V i) + !₂[0, 0, 1],
    ⟨?_, fun i j k h₁ h₂ h₃ h₄ ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩, !₂[0, 0, 1], fun hv ↦ ?_,
    fun _ ↦ rfl⟩
  · have hc : Coplanar ℝ (Set.range V) := coplanar_of_finrank_eq_two _ (by simp)
    rw [show (Set.range fun i ↦ toSpace (V i)) = toSpace.toLinearMap.toAffineMap '' Set.range V from
      Set.range_comp _ V]
    rw [Coplanar, ← AffineMap.map_vectorSpan]
    exact (rank_map_le _ _).trans hc
  · have h := (Function.Injective.sSameSide_map_iff (f := toSpace.toLinearMap.toAffineMap)
      toSpace.injective).2 (hside i j k h₁ h₂ h₃ h₄)
    rw [AffineSubspace.map_span, Set.image_pair] at h
    exact h
  · rw [toSpace.dist_map, toSpace.dist_map, hlen, hlen]
  · have h (X Y Z : Plane) : ∠ (toSpace X) (toSpace Y) (toSpace Z) = ∠ X Y Z :=
      toSpace.toAffineIsometry.angle_map X Y Z
    rw [h, h, hang i j]
  · have hle : vectorSpan ℝ (Set.range fun i ↦ toSpace (V i)) ≤ toSpace.toLinearMap.range := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨V i - V j, map_sub toSpace _ _⟩
    obtain ⟨X, hX⟩ := hle hv
    simpa [toSpace] using congrArg (fun Y : Space ↦ Y 2) hX


/-- (1) -(2i - 1)² + (2i)² = 4i - 1 なので，2項ずつまとめると (1) の数は ∑ (4i - 1)。 -/
theorem altSum_eq_sum (k : ℕ) : altSum k = ∑ i ∈ Finset.Icc 1 k, (4 * (i : ℤ) - 1) := by
  unfold altSum
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    have h₁ : (-1 : ℤ) ^ (2 * k + 1) = -1 := by simp [pow_succ]
    have h₂ : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by simp [pow_succ]
    rw [h₁, h₂]
    push_cast
    ring

/-- (1) -1² + 2² - 3² + 4² - … - (2k - 1)² + (2k)² = 2k² + k。 -/
theorem part1 (k : ℕ) (_hk : 0 < k) : altSum k = 2 * (k : ℤ) ^ 2 + k := by
  have h : (∑ i ∈ Finset.Icc 1 k, (i : ℚ)) = k * (k + 1) / 2 := NyushiMath.sum_Icc_id k
  rw [altSum_eq_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  qify
  rw [h]
  simp
  ring

/-- (2) △ABC の外心は (-1/6, 1/6)。 -/
theorem isCircumcenter_iff {O : Plane} : IsCircumcenter A B C O ↔ O = !₂[-1 / 6, 1 / 6] := by
  rw [IsCircumcenter, ← sq_eq_sq₀ dist_nonneg dist_nonneg, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    NyushiMath.dist_sq_eq_fin_two, NyushiMath.dist_sq_eq_fin_two, NyushiMath.dist_sq_eq_fin_two,
    NyushiMath.eq_vec_iff_fin_two]
  simp only [A, B, C, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]
    norm_num

/-- (2) △ABC の垂心は (1/3, -1/3)。 -/
theorem isOrthocenter_iff {H : Plane} : IsOrthocenter A B C H ↔ H = !₂[1 / 3, -1 / 3] := by
  simp only [IsOrthocenter, perpendicular, Set.mem_ofPred_eq, NyushiMath.inner_eq_fin_two,
    NyushiMath.eq_vec_iff_fin_two, A, B, C, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]
    norm_num

/-- 回転は内積を変えない。 -/
theorem inner_rotate_sub_rotate (O : Plane) (θ : ℝ) (X Y Z W : Plane) :
    inner ℝ (rotate O θ X - rotate O θ Y) (rotate O θ Z - rotate O θ W) =
      inner ℝ (X - Y) (Z - W) := by
  simp only [NyushiMath.inner_eq_fin_two, rotate, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination ((X 0 - Y 0) * (Z 0 - W 0) + (X 1 - Y 1) * (Z 1 - W 1)) *
    sin_sq_add_cos_sq θ

/-- (2) 回転した三角形の垂心は，もとの三角形の垂心を回転した点。 -/
theorem isOrthocenter_rotate_iff {O P Q R H : Plane} {θ : ℝ} :
    IsOrthocenter (rotate O θ P) (rotate O θ Q) (rotate O θ R) (rotate O θ H) ↔
      IsOrthocenter P Q R H := by
  simp only [IsOrthocenter, perpendicular, Set.mem_ofPred_eq, inner_rotate_sub_rotate]

/-- 角 -θ だけ回転してから角 θ だけ回転すると，もとの点に戻る。 -/
theorem rotate_rotate_neg (O : Plane) (θ : ℝ) (X : Plane) :
    rotate O θ (rotate O (-θ) X) = X := by
  refine (NyushiMath.eq_vec_iff_fin_two.2 ⟨?_, ?_⟩).symm <;>
    simp only [rotate, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cos_neg, sin_neg]
  · linear_combination (O 0 - X 0) * sin_sq_add_cos_sq θ
  · linear_combination (O 1 - X 1) * sin_sq_add_cos_sq θ

/-- (2) △ABC の垂心を，外心を中心として反時計回りに π/3 だけ回転した点の座標。 -/
theorem rotate_orthocenter : rotate !₂[-1 / 6, 1 / 6] (π / 3) !₂[1 / 3, -1 / 3] =
    !₂[√3 / 4 + 1 / 12, √3 / 4 - 1 / 12] := by
  simp only [rotate, Matrix.cons_val_zero, Matrix.cons_val_one, cos_pi_div_three,
    sin_pi_div_three, NyushiMath.vec_eq_iff_fin_two]
  constructor <;> ring

/-- (2) 垂心の座標は (√3/4 + 1/12, √3/4 - 1/12)。 -/
theorem part2 : rotatedOrthocenters = {!₂[√3 / 4 + 1 / 12, √3 / 4 - 1 / 12]} := by
  ext H'
  constructor
  · rintro ⟨O, hO, hH⟩
    rw [← rotate_rotate_neg O (π / 3) H', isOrthocenter_rotate_iff, isOrthocenter_iff] at hH
    rw [Set.mem_singleton_iff, ← rotate_rotate_neg O (π / 3) H', hH, isCircumcenter_iff.1 hO,
      rotate_orthocenter]
  · rintro rfl
    refine ⟨_, isCircumcenter_iff.2 rfl, ?_⟩
    rw [← rotate_orthocenter, isOrthocenter_rotate_iff, isOrthocenter_iff]

/-- 正5角形の隣り合う2頂点と，ほかの1頂点は同一直線上にない。 -/
theorem not_collinear_side {P : Fin 5 → Space} (h : IsRegularPentagon P) {i k : Fin 5}
    (h₁ : k ≠ i) (h₂ : k ≠ i + 1) : ¬ Collinear ℝ {P i, P (i + 1), P k} := by
  obtain ⟨-, hside, hlen, -⟩ := h
  -- 辺の長さは 0 でない。
  have hne : P i ≠ P (i + 1) := by
    intro he
    have h0 : P (i + 1) = P (i + 1 + 1) := by
      rw [← dist_eq_zero, hlen (i + 1) i, he, dist_self]
    have hi := (by decide : ∀ i : Fin 5, i + 1 + 1 ≠ i ∧ i + 1 + 1 ≠ i + 1) i
    refine (hside i _ _ hi.1 hi.2 hi.1 hi.2).left_notMem ?_
    rw [← h0]
    exact right_mem_affineSpan_pair ℝ _ _
  exact fun hc ↦ (hside i k k h₁ h₂ h₁ h₂).left_notMem
    (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne)

/-- 正5角形のどの3頂点も同一直線上にない（3頂点のうちどれか2つは隣り合う）。 -/
theorem affineIndependent_vertices {P : Fin 5 → Space} (h : IsRegularPentagon P) {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : AffineIndependent ℝ ![P i, P j, P k] := by
  have key : ∃ a b : Fin 5, b ≠ a ∧ b ≠ a + 1 ∧
      ({i, j, k} : Finset (Fin 5)) = {a, a + 1, b} := by decide +revert
  obtain ⟨a, b, h₁, h₂, he⟩ := key
  rw [affineIndependent_iff_not_collinear_set]
  have he' : ({P i, P j, P k} : Set Space) = {P a, P (a + 1), P b} := by
    simpa [Set.image_insert_eq] using congrArg (fun s : Finset (Fin 5) ↦ P '' s) he
  rw [he']
  exact not_collinear_side h h₁ h₂

/-- 正5角形の相異なる3頂点について，PᵢPₖ→ は PᵢPⱼ→ の実数倍でない。 -/
theorem sub_ne_smul_sub {P : Fin 5 → Space} (h : IsRegularPentagon P) {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : ℝ) : P k - P i ≠ t • (P j - P i) := by
  intro he
  have := (NyushiMath.eq_zero_of_affineIndependent (affineIndependent_vertices h hij hik hjk)
    (x := t) (y := -1) (by rw [vsub_eq_sub, vsub_eq_sub, he]; module)).2
  norm_num at this

/-- 正5角形の相異なる頂点は異なる点。 -/
theorem vertex_ne {P : Fin 5 → Space} (h : IsRegularPentagon P) {i j : Fin 5} (hij : i ≠ j) :
    P i ≠ P j := by
  obtain ⟨k, h₁, h₂⟩ : ∃ k, i ≠ k ∧ k ≠ j := by decide +revert
  intro he
  exact sub_ne_smul_sub h h₁ hij h₂ 0 (by rw [he]; simp)

/-- 等脚台形：|a| = |d|，d·e = -a·e で，直線の同じ側にある（d = ka + te，k > 0）なら，
e に垂直な成分は等しい（k = 1）。 -/
theorem coeff_eq_one_of_isosceles {a d e : Space} {k t : ℝ} (hk : 0 < k)
    (hd : d = k • a + t • e) (hn : ‖a‖ = ‖d‖) (hi : inner ℝ d e = -inner ℝ a e)
    (hae : ∀ s : ℝ, a ≠ s • e) : k = 1 := by
  by_contra hk1
  -- a + d は e にも d - a = (k - 1)a + te にも垂直なので，a にも垂直。
  have h₁ : inner ℝ (a + d) e = 0 := by rw [inner_add_left, hi]; ring
  have h₂ : inner ℝ (a + d) (d - a) = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hn, real_inner_comm]
    ring
  have h₃ : inner ℝ (a + d) a = 0 := by
    have he : d - a = (k - 1) • a + t • e := by rw [hd]; module
    rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right, h₁, mul_zero,
      add_zero] at h₂
    exact (mul_eq_zero.1 h₂).resolve_left (sub_ne_zero.2 hk1)
  -- a + d = (k + 1)a + te は自分自身に垂直なので 0。
  have he : a + d = (k + 1) • a + t • e := by rw [hd]; module
  have h₄ : a + d = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 2 [he]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h₁, h₃]
    ring
  have hk0 : k + 1 ≠ 0 := by positivity
  refine hae (-t / (k + 1)) ?_
  rw [he] at h₄
  have h₅ : (k + 1) • a = (-t) • e := by linear_combination (norm := module) h₄
  rw [div_eq_inv_mul, mul_smul, ← h₅, inv_smul_smul₀ hk0]

/-- 正5角形の辺 PᵢPᵢ₊₁ は対角線 Pᵢ₋₁Pᵢ₊₂ と平行。 -/
theorem diagonal_parallel_side {P : Fin 5 → Space} (h : IsRegularPentagon P) (i : Fin 5) :
    ∃ t : ℝ, P (i + 2) - P (i - 1) = t • (P (i + 1) - P i) := by
  have hs : i - 1 ≠ i ∧ i - 1 ≠ i + 1 ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧ i ≠ i + 1 ∧
      i - 1 + 1 = i ∧ i + 1 + 1 = i + 2 ∧ i + 1 - 1 = i := by decide +revert
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hs
  obtain ⟨-, hside, hlen, hang⟩ := id h
  -- 辺 PᵢPᵢ₊₁ に関して Pᵢ₋₁ と Pᵢ₊₂ は同じ側にある。
  obtain ⟨-, hD, p, hp, hray⟩ := (AffineSubspace.sSameSide_iff_exists_left
    (left_mem_affineSpan_pair ℝ (P i) (P (i + 1)))).1 (hside i _ _ h₁ h₂ h₃ h₄)
  obtain ⟨k, hk, hkp⟩ := hray.exists_pos_left (vsub_ne_zero.2 (vertex_ne h h₁))
    (vsub_ne_zero.2 fun he ↦ hD (he ▸ hp))
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hp
  have hd : P (i + 2) - P (i + 1) = k • (P (i - 1) - P i) + (r - 1) • (P (i + 1) - P i) := by
    simp only [vsub_eq_sub, AffineMap.lineMap_apply, vadd_eq_add] at hkp
    rw [hkp]
    module
  -- 辺の長さと内角が等しい。
  have hn : ‖P (i - 1) - P i‖ = ‖P (i + 2) - P (i + 1)‖ := by
    have := hlen (i - 1) (i + 1)
    rwa [h₆, h₇, dist_eq_norm, dist_eq_norm, norm_sub_rev (P (i + 1))] at this
  have hi : inner ℝ (P (i + 2) - P (i + 1)) (P (i + 1) - P i) =
      -inner ℝ (P (i - 1) - P i) (P (i + 1) - P i) := by
    have := hang i (i + 1)
    rw [h₇, h₈, EuclideanGeometry.angle, EuclideanGeometry.angle] at this
    simp only [vsub_eq_sub] at this
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm (P (i - 1) - P i), this, hn,
      real_inner_comm, norm_sub_rev (P (i + 1)) (P i), mul_comm ‖P (i + 2) - P (i + 1)‖,
      InnerProductGeometry.cos_angle_mul_norm_mul_norm, ← inner_neg_left, neg_sub]
  have hk1 := coeff_eq_one_of_isosceles hk hd hn hi
    (sub_ne_smul_sub h h₅ h₁.symm h₂.symm)
  refine ⟨r, ?_⟩
  rw [hk1] at hd
  linear_combination (norm := module) hd

/-- 正5角形の2頂点を結ぶ線分 PᵢPⱼ は，s = 3(i + j) + 2（2s + 1 = i + j）とおくと，辺 PₛPₛ₊₁ か，
それと平行な対角線 Pₛ₋₁Pₛ₊₂ である。 -/
theorem exists_sub_eq_smul_side {P : Fin 5 → Space} (h : IsRegularPentagon P) {i j : Fin 5}
    (hij : i ≠ j) :
    ∃ t : ℝ, P j - P i = t • (P (3 * (i + j) + 2 + 1) - P (3 * (i + j) + 2)) := by
  have key : ∀ i j : Fin 5, i ≠ j → (i = 3 * (i + j) + 2 ∧ j = 3 * (i + j) + 2 + 1) ∨
      (j = 3 * (i + j) + 2 ∧ i = 3 * (i + j) + 2 + 1) ∨
      (i = 3 * (i + j) + 2 - 1 ∧ j = 3 * (i + j) + 2 + 2) ∨
      (j = 3 * (i + j) + 2 - 1 ∧ i = 3 * (i + j) + 2 + 2) := by decide
  obtain ⟨t, ht⟩ := diagonal_parallel_side h (3 * (i + j) + 2)
  replace key := key i j hij
  generalize 3 * (i + j) + 2 = s at key ht ⊢
  rcases key with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨1, by rw [← h₂, ← h₁, one_smul]⟩
  · exact ⟨-1, by rw [← h₂, ← h₁]; module⟩
  · exact ⟨t, by rw [← ht, ← h₁, ← h₂]⟩
  · refine ⟨-t, ?_⟩
    rw [neg_smul, ← ht, ← h₁, ← h₂, neg_sub]

/-- 正5角形の2頂点を結ぶ線分 PᵢPⱼ と PₖPₗ が平行（一致を含む）⟺ i + j ≡ k + l (mod 5)。 -/
theorem parallel_iff {P : Fin 5 → Space} (h : IsRegularPentagon P) {i j k l : Fin 5}
    (hij : i ≠ j) (hkl : k ≠ l) :
    (∃ t : ℝ, P l - P k = t • (P j - P i)) ↔ i + j = k + l := by
  have hpar {i j k l : Fin 5} (hij : i ≠ j) (hkl : k ≠ l) (hs : i + j = k + l) :
      ∃ t : ℝ, P l - P k = t • (P j - P i) := by
    obtain ⟨t₁, h₁⟩ := exists_sub_eq_smul_side h hij
    obtain ⟨t₂, h₂⟩ := exists_sub_eq_smul_side h hkl
    have ht : t₁ ≠ 0 := by
      rintro rfl
      exact vertex_ne h hij.symm (sub_eq_zero.1 (by rw [h₁, zero_smul]))
    refine ⟨t₂ / t₁, ?_⟩
    rw [h₁, h₂, ← hs, smul_smul, div_mul_cancel₀ _ ht]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, hpar hij hkl⟩
  -- 和が異なれば，Pᵢ か Pⱼ を通り PₖPₗ に平行な別の線分があり，3頂点が同一直線上に並ぶ。
  by_contra hs
  have key : ∀ i j s : Fin 5, i ≠ j → i + j ≠ s →
      (i ≠ s - i ∧ j ≠ s - i ∧ s = i + (s - i)) ∨
        (j ≠ s - j ∧ i ≠ s - j ∧ s = j + (s - j)) := by decide
  rcases key i j (k + l) hij hs with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · obtain ⟨s, hs'⟩ := hpar hkl h₁ h₃
    exact sub_ne_smul_sub h hij h₁ h₂ (s * t) (by rw [hs', ht, smul_smul])
  · obtain ⟨s, hs'⟩ := hpar hkl h₁ h₃
    refine sub_ne_smul_sub h hij.symm h₁ h₂ (-(s * t)) ?_
    rw [hs', ht]
    module

/-- 5角柱の頂点の2点の差（P の頂点どうし）は，底面に平行。 -/
theorem sub_mem_vectorSpan (P : Fin 5 → Space) (i j : Fin 5) :
    P j - P i ∈ vectorSpan ℝ (Set.range P) :=
  vsub_mem_vectorSpan ℝ ⟨j, rfl⟩ ⟨i, rfl⟩

/-- 底面に平行な平面上の3点 X，Y，Z（同一直線上にない）と，その平面上にない点 T は
同一平面上にない。 -/
theorem not_coplanar_three_one {W : Submodule ℝ Space} {X Y Z T : Space}
    (hi : AffineIndependent ℝ ![X, Y, Z]) (hY : Y - X ∈ W) (hZ : Z - X ∈ W) (hT : T - X ∉ W) :
    ¬ Coplanar ℝ ({X, Y, Z, T} : Set Space) := by
  intro hc
  obtain ⟨s, u, h⟩ := NyushiMath.exists_eq_add_of_coplanar hc
    (NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub.1 hi)
  exact hT (by
    rw [← vsub_eq_sub, h]
    exact W.add_mem (W.smul_mem _ hY) (W.smul_mem _ hZ))

/-- (3) (ii) 一方の底面の2点 Pᵢ，Pⱼ と他方の底面の2点 Qₖ，Qₗ が同一平面上にある ⟺
PᵢPⱼ ∥ PₖPₗ ⟺ i + j ≡ k + l (mod 5)。 -/
theorem coplanar_two_two_iff {P Q : Fin 5 → Space} (h : IsPentagonalPrism P Q) {i j k l : Fin 5}
    (hij : i ≠ j) (hkl : k ≠ l) :
    Coplanar ℝ ({P i, P j, Q k, Q l} : Set Space) ↔ i + j = k + l := by
  obtain ⟨hP, v, hv, hQ⟩ := h
  rw [← parallel_iff hP hij hkl]
  -- 底面に平行なベクトルと cv の和が 0 なら c = 0。
  have hc {w : Space} {c : ℝ} (hw : w ∈ vectorSpan ℝ (Set.range P)) (he : c • v = w) : c = 0 := by
    by_contra hc
    exact hv (by rw [← inv_smul_smul₀ hc v, he]; exact Submodule.smul_mem _ _ hw)
  constructor
  · intro hco
    have hli : LinearIndependent ℝ ![P j -ᵥ P i, Q k -ᵥ P i] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      simp only [vsub_eq_sub, hQ] at hst
      have ht : t = 0 := hc (w := -(s • (P j - P i) + t • (P k - P i)))
        (Submodule.neg_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (sub_mem_vectorSpan P i j))
          (Submodule.smul_mem _ _ (sub_mem_vectorSpan P i k))))
        (by linear_combination (norm := module) hst)
      rw [ht, zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.1 hst).resolve_right (sub_ne_zero.2 (vertex_ne hP hij.symm)), ht⟩
    obtain ⟨s, u, hsu⟩ := NyushiMath.exists_eq_add_of_coplanar hco hli
    simp only [vsub_eq_sub, hQ] at hsu
    have hu : 1 - u = 0 := hc (w := s • (P j - P i) + u • (P k - P i) - (P l - P i))
      (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (sub_mem_vectorSpan P i j))
        (Submodule.smul_mem _ _ (sub_mem_vectorSpan P i k))) (sub_mem_vectorSpan P i l))
      (by linear_combination (norm := module) hsu)
    obtain rfl : u = 1 := by linarith
    exact ⟨s, by linear_combination (norm := module) hsu⟩
  · rintro ⟨t, ht⟩
    refine NyushiMath.coplanar_of_vsub_eq (s := t) (t := 1) ?_
    simp only [vsub_eq_sub, hQ]
    linear_combination (norm := module) ht

/-- (3) 底面 P から a の番号の頂点，底面 Q から b の番号の頂点を，合わせて4点選んだとき，
同一平面上にある ⟺ 4点とも一方の底面から選ぶか，2点ずつ選んで番号の和が mod 5 で等しい。 -/
theorem coplanar_iff {P Q : Fin 5 → Space} (h : IsPentagonalPrism P Q) {a b : Finset (Fin 5)}
    (hab : a.card + b.card = 4) :
    Coplanar ℝ (P '' a ∪ Q '' b) ↔ (a.card = 4 ∧ b.card = 0) ∨ (a.card = 0 ∧ b.card = 4) ∨
      (a.card = 2 ∧ b.card = 2) ∧ ∑ i ∈ a, i = ∑ i ∈ b, i := by
  obtain ⟨hP, v, hv, hQ⟩ := id h
  have hvec (i l : Fin 5) : Q l - P i ∉ vectorSpan ℝ (Set.range P) := fun hm ↦ hv (by
    have := Submodule.sub_mem _ hm (sub_mem_vectorSpan P i l)
    rwa [hQ, show P l + v - P i - (P l - P i) = v by abel] at this)
  have hQsub (i j : Fin 5) : Q j - Q i = P j - P i := by rw [hQ, hQ]; abel
  obtain h4 | h4 | h4 | h4 | h4 : a.card = 0 ∨ a.card = 1 ∨ a.card = 2 ∨ a.card = 3 ∨
      a.card = 4 := by omega
  · -- 4点とも Q から選ぶ。
    have hb : b.card = 4 := by omega
    have hQc : Coplanar ℝ (Set.range Q) := by
      have hr : Set.range Q = AffineEquiv.constVAdd ℝ Space v '' Set.range P := by
        rw [← Set.range_comp]
        exact congrArg _ (funext fun i ↦ by simp [hQ, add_comm])
      rw [Coplanar, hr, ← AffineEquiv.coe_toAffineMap, ← AffineMap.map_vectorSpan]
      exact (rank_map_le _ _).trans hP.1
    rw [Finset.card_eq_zero] at h4
    subst h4
    simpa [hb] using hQc.subset (Set.image_subset_range Q b)
  · -- P から1点，Q から3点を選ぶ。
    obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 h4
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 (show b.card = 3 by omega)
    have hi : AffineIndependent ℝ ![Q i, Q j, Q k] := by
      rw [NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub, vsub_eq_sub, vsub_eq_sub,
        hQsub, hQsub]
      exact NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub.1
        (affineIndependent_vertices hP hij hik hjk)
    have := not_coplanar_three_one (T := P l) hi (hQsub i j ▸ sub_mem_vectorSpan P i j)
      (hQsub i k ▸ sub_mem_vectorSpan P i k)
      (fun hm ↦ hvec l i (by simpa using Submodule.neg_mem _ hm))
    rw [show P '' ↑({l} : Finset (Fin 5)) ∪ Q '' ↑({i, j, k} : Finset (Fin 5)) =
      {Q i, Q j, Q k, P l} by ext; simp [Set.image_insert_eq]]
    simp [this]
  · -- 2点ずつ選ぶ。
    have hb : b.card = 2 := by omega
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h4
    obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.1 hb
    rw [show P '' ↑({i, j} : Finset (Fin 5)) ∪ Q '' ↑({k, l} : Finset (Fin 5)) =
      {P i, P j, Q k, Q l} by ext; simp [Set.image_insert_eq]; tauto,
      coplanar_two_two_iff h hij hkl, Finset.sum_pair hij, Finset.sum_pair hkl]
    simp [h4, hb]
  · -- P から3点，Q から1点を選ぶ。
    obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 (show b.card = 1 by omega)
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 h4
    have := not_coplanar_three_one (T := Q l) (affineIndependent_vertices hP hij hik hjk)
      (sub_mem_vectorSpan P i j) (sub_mem_vectorSpan P i k) (hvec i l)
    rw [show P '' ↑({i, j, k} : Finset (Fin 5)) ∪ Q '' ↑({l} : Finset (Fin 5)) =
      {P i, P j, P k, Q l} by ext; simp [Set.image_insert_eq]; tauto]
    simp [this]
  · -- 4点とも P から選ぶ。
    have hb : b.card = 0 := by omega
    rw [Finset.card_eq_zero] at hb
    subst hb
    simpa [h4] using hP.1.subset (Set.image_subset_range P a)

/-- 番号の和が c (mod 5) となる2頂点の選び方は，どの c についても2通り（辺が1つと，それに平行な
対角線が1つ）。 -/
theorem card_pairs_sum_eq (c : Fin 5) :
    ((Finset.univ.powersetCard 2).filter fun b : Finset (Fin 5) ↦ ∑ i ∈ b, i = c).card = 2 := by
  decide +revert

/-- (3) (ii) 2点ずつ選んで番号の和が等しくなる選び方は ₅C₂ × 2 = 20 通り。 -/
theorem card_two_two :
    ((Finset.univ.powersetCard 2 ×ˢ Finset.univ.powersetCard 2).filter
      fun p : Finset (Fin 5) × Finset (Fin 5) ↦ ∑ i ∈ p.1, i = ∑ i ∈ p.2, i).card = 20 := by
  have h (a : Finset (Fin 5)) : ((Finset.univ.powersetCard 2).filter
      fun b : Finset (Fin 5) ↦ ∑ i ∈ a, i = ∑ i ∈ b, i).card = 2 := by
    simpa only [eq_comm] using card_pairs_sum_eq (∑ i ∈ a, i)
  rw [Finset.card_filter, Finset.sum_product]
  simp_rw [← Finset.card_filter, h]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp [Nat.choose]

open scoped Classical in
/-- (3) 同一平面上にある4点の選び方は ₅C₄ × 2 + ₅C₂ × 2 = 30 通り。 -/
theorem card_coplanar {P Q : Fin 5 → Space} (h : IsPentagonalPrism P Q) :
    (choices.filter fun s : Finset (Fin 5 ⊕ Fin 5) ↦ Coplanar ℝ (vertex P Q '' s)).card = 30 := by
  let U (n : ℕ) : Finset (Finset (Fin 5)) := Finset.univ.powersetCard n
  -- 選び方を，P から選ぶ番号と Q から選ぶ番号の組に分ける。
  have he : (choices.filter fun s : Finset (Fin 5 ⊕ Fin 5) ↦ Coplanar ℝ (vertex P Q '' s)) =
      ((U 4 ×ˢ U 0 ∪ U 0 ×ˢ U 4) ∪ (U 2 ×ˢ U 2).filter
        fun p ↦ ∑ i ∈ p.1, i = ∑ i ∈ p.2, i).map Finset.sumEquiv.symm.toEquiv.toEmbedding := by
    ext s
    have hs : vertex P Q '' s = P '' s.toLeft ∪ Q '' s.toRight := by
      ext X
      simp [vertex]
    have hcard := Finset.card_toLeft_add_card_toRight (u := s)
    rw [Finset.mem_map_equiv]
    simp only [choices, U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_union, Finset.mem_product, hs, or_assoc]
    change _ ↔ (s.toLeft.card = 4 ∧ s.toRight.card = 0) ∨ (s.toLeft.card = 0 ∧ s.toRight.card = 4) ∨
      (s.toLeft.card = 2 ∧ s.toRight.card = 2) ∧ ∑ i ∈ s.toLeft, i = ∑ i ∈ s.toRight, i
    constructor
    · rintro ⟨h4, hc⟩
      exact (coplanar_iff h (by omega)).1 hc
    · intro hc
      have h4 : s.toLeft.card + s.toRight.card = 4 := by omega
      exact ⟨by omega, (coplanar_iff h h4).2 hc⟩
  rw [he, Finset.card_map, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    card_two_two]
  · simp [U, Finset.card_powersetCard]
  · rw [Finset.disjoint_left]
    simp +contextual [U, Finset.mem_powersetCard]
  · rw [Finset.disjoint_left]
    simp only [U, Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    omega

/-- (3) 4点が同一平面上にある確率は 1/7。 -/
theorem part3 {P Q : Fin 5 → Space} (h : IsPentagonalPrism P Q) : coplanarProb P Q = 1 / 7 := by
  have hall : choices.card = 210 := by
    rw [choices, Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    simp [Nat.choose]
  rw [coplanarProb, hall, card_coplanar h]
  norm_num

/-- XA = XC = 1 のとき，辺 AC の中点 M について XM² = 1 - (AC/2)²。 -/
theorem dist_midpoint_sq {A C X : Space} (hA : dist X A = 1) (hC : dist X C = 1) :
    dist X (midpoint ℝ A C) ^ 2 = 1 - (dist A C / 2) ^ 2 := by
  have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    X A C
  rw [hA, hC] at h
  linarith

/-- (4) 辺 AC の中点を M とし BM = x とおくと，AC = 2√(1 - x²)，DM = x，△ACD = x√(1 - x²)。
△ACD を底面とみると高さは BM 以下なので，体積は (1/3)x²√(1 - x²) 以下。 -/
theorem tetraVolume_le {A B C D : Space} (h : IsTetrahedron A B C D) :
    tetraVolume A B C D ≤ 1 / 3 * (dist B (midpoint ℝ A C) ^ 2 *
      √(1 - dist B (midpoint ℝ A C) ^ 2)) := by
  obtain ⟨-, hAB, hBC, hCD, hDA⟩ := h
  set x := dist B (midpoint ℝ A C)
  have hx : 0 ≤ x := dist_nonneg
  have hx2 : x ^ 2 = 1 - (dist A C / 2) ^ 2 := dist_midpoint_sq (dist_comm A B ▸ hAB) hBC
  have hp : √(1 - x ^ 2) = dist A C / 2 := by
    rw [hx2, sub_sub_cancel, Real.sqrt_sq (by positivity)]
  -- △ACD の面積
  have harea : √(‖C -ᵥ A‖ ^ 2 * ‖D -ᵥ A‖ ^ 2 - inner ℝ (C -ᵥ A) (D -ᵥ A) ^ 2) =
      2 * (x * √(1 - x ^ 2)) := by
    have hin : inner ℝ (C -ᵥ A) (D -ᵥ A) = dist A C ^ 2 / 2 := by
      have := real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two
        (C -ᵥ A) (D -ᵥ A)
      rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
        ← dist_eq_norm_vsub, hCD, hDA, dist_comm C A] at this
      rw [this]
      ring
    rw [hin, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hDA, dist_comm C A, hp,
      ← Real.sqrt_sq (show 0 ≤ 2 * (x * (dist A C / 2)) by positivity)]
    congr 1
    linear_combination (-dist A C ^ 2) * hx2
  -- 高さは BM 以下
  have hh : Metric.infDist B (affineSpan ℝ {A, C, D}) ≤ x := by
    refine Metric.infDist_le_dist_of_mem ?_
    exact (affineSpan_mono ℝ (by simp [Set.insert_subset_iff]) :
      line[ℝ, A, C] ≤ affineSpan ℝ {A, C, D}) (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
  rw [tetraVolume, show ({A, B, C, D} : Set Space) = {A, C, D, B} by ext; simp; tauto,
    NyushiMath.volume_tetrahedron_base_height, harea]
  calc _ ≤ 1 / 3 * (1 / 2 * (2 * (x * √(1 - x ^ 2)))) * x := by gcongr
    _ = _ := by ring

/-- (4) 0 ≤ x ≤ 1 のとき (1/3)x²√(1 - x²) ≤ 2√3/27（t = √(1 - x²) とおくと，差は
(1/3)(t - √3/3)²(t + 2√3/3)）。 -/
theorem sq_mul_sqrt_le {x : ℝ} (hx : x ^ 2 ≤ 1) :
    1 / 3 * (x ^ 2 * √(1 - x ^ 2)) ≤ 2 * √3 / 27 := by
  have ht := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by linarith)
  have ht0 := Real.sqrt_nonneg (1 - x ^ 2)
  set t := √(1 - x ^ 2)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : 0 ≤ (t - √3 / 3) ^ 2 * (t + 2 * √3 / 3) := by positivity
  have hx2 : x ^ 2 = 1 - t ^ 2 := by linarith
  have he : (t - √3 / 3) ^ 2 * (t + 2 * √3 / 3) = t ^ 3 - t + 2 * √3 / 9 := by
    linear_combination (-t / 3 + 2 * √3 / 27) * h3
  rw [hx2]
  linarith

/-- (4) 体積が 2√3/27 となる四面体：BM ⊥ DM で BM² = 2/3 のとき。 -/
theorem max_mem_volumes : 2 * √3 / 27 ∈ volumes := by
  have hr : (√3 / 3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hq : √(2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hr0 : √3 / 3 ≠ 0 := by positivity
  have hq0 : √(2 / 3) ≠ 0 := by positivity
  have hrq : (√3 / 3) ^ 2 + √(2 / 3) ^ 2 = 1 := by rw [hr, hq]; norm_num
  have hdist {X Y : Space} (h : dist X Y ^ 2 = 1) : dist X Y = 1 :=
    (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).1 h
  refine ⟨!₂[-(√3 / 3), 0, 0], !₂[0, √(2 / 3), 0], !₂[√3 / 3, 0, 0], !₂[0, 0, √(2 / 3)],
    ⟨?_, hdist ?_, hdist ?_, hdist ?_, hdist ?_⟩, ?_⟩
  · rw [NyushiMath.not_coplanar_iff]
    intro x y z h
    have h0 := congrArg (fun X : Space ↦ X 0) h
    have h1 := congrArg (fun X : Space ↦ X 1) h
    have h2 := congrArg (fun X : Space ↦ X 2) h
    simp only [vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val, smul_eq_mul, sub_zero, mul_zero, add_zero, zero_add,
      sub_neg_eq_add] at h0 h1 h2
    have hx : x = 0 := (mul_eq_zero.1 h1).resolve_right hq0
    have hz : z = 0 := (mul_eq_zero.1 h2).resolve_right hq0
    subst hx hz
    refine ⟨rfl, (mul_eq_zero.1 (?_ : y * (√3 / 3) = 0)).resolve_right hr0, rfl⟩
    linarith
  all_goals
    try
      rw [NyushiMath.dist_sq_eq_fin_three]
      simp only [Matrix.cons_val]
      linear_combination hrq
  rw [tetraVolume, NyushiMath.volume_tetrahedron, Matrix.det_fin_three]
  simp only [Matrix.cons_val, Matrix.of_apply]
  rw [show ∀ r q : ℝ, (0 - -r) * (0 - 0) * (q - 0) - (0 - -r) * (0 - 0) * (0 - 0) -
    (q - 0) * (r - -r) * (q - 0) + (q - 0) * (0 - 0) * (0 - -r) + (0 - 0) * (r - -r) * (0 - 0) -
    (0 - 0) * (0 - 0) * (0 - -r) = -(2 * r * q ^ 2) from fun r q ↦ by ring, hq, abs_neg,
    abs_of_nonneg (by positivity)]
  ring

/-- (4) 四面体 ABCD の体積の最大値は 2√3/27。 -/
theorem part4 : IsGreatest volumes (2 * √3 / 27) := by
  refine ⟨max_mem_volumes, ?_⟩
  rintro _ ⟨A, B, C, D, h, rfl⟩
  refine (tetraVolume_le h).trans (sq_mul_sqrt_le ?_)
  rw [dist_midpoint_sq (dist_comm A B ▸ h.2.1) h.2.2.1]
  linarith [sq_nonneg (dist A C / 2)]

namespace Alt.Induction

/-- (1) 別解（数学的帰納法）：k を 1 増やすと，左辺も右辺も 4k + 3 増える。 -/
theorem part1 (k : ℕ) (_hk : 0 < k) : altSum k = 2 * (k : ℤ) ^ 2 + k := by
  unfold altSum
  induction k, _hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih,
      show (-1 : ℤ) ^ (2 * k + 1) = -1 by simp [pow_succ],
      show (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 by simp [pow_succ]]
    push_cast
    ring

end Alt.Induction

namespace Alt.EulerLine

/-- O が △PQR の外心のとき，OH→ = OP→ + OQ→ + OR→ をみたす点 H は △PQR の垂心。 -/
theorem isOrthocenter_of_isCircumcenter {O P Q R : Plane} (h : IsCircumcenter P Q R O) :
    IsOrthocenter P Q R (O + ((P - O) + (Q - O) + (R - O))) := by
  obtain ⟨h₁, h₂⟩ := h
  have h₁ := congrArg (· ^ 2) h₁
  have h₂ := congrArg (· ^ 2) h₂
  simp only [NyushiMath.dist_sq_eq_fin_two] at h₁ h₂
  simp only [IsOrthocenter, perpendicular, Set.mem_ofPred_eq, NyushiMath.inner_eq_fin_two,
    PiLp.sub_apply, PiLp.add_apply]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -h₂
  · linear_combination h₁ + h₂
  · linear_combination -h₁

/-- 3点 P，Q，R が同一直線上にないとき，△PQR の垂心はただ1つ。 -/
theorem isOrthocenter_unique {P Q R H H' : Plane}
    (hne : (R 0 - Q 0) * (P 1 - R 1) - (R 1 - Q 1) * (P 0 - R 0) ≠ 0)
    (h : IsOrthocenter P Q R H) (h' : IsOrthocenter P Q R H') : H = H' := by
  simp only [IsOrthocenter, perpendicular, Set.mem_ofPred_eq, NyushiMath.inner_eq_fin_two,
    PiLp.sub_apply] at h h'
  obtain ⟨h₁, h₂, -⟩ := h
  obtain ⟨h₁', h₂', -⟩ := h'
  have e0 : H 0 - H' 0 = 0 := (mul_eq_zero.1 (?_ : _ * ((R 0 - Q 0) * (P 1 - R 1) -
    (R 1 - Q 1) * (P 0 - R 0)) = 0)).resolve_right hne
  · have e1 : H 1 - H' 1 = 0 := (mul_eq_zero.1 (?_ : _ * ((R 0 - Q 0) * (P 1 - R 1) -
      (R 1 - Q 1) * (P 0 - R 0)) = 0)).resolve_right hne
    · ext i
      fin_cases i
      · exact sub_eq_zero.1 e0
      · exact sub_eq_zero.1 e1
    · linear_combination (R 0 - Q 0) * (h₂ - h₂') - (P 0 - R 0) * (h₁ - h₁')
  · linear_combination (P 1 - R 1) * (h₁ - h₁') - (R 1 - Q 1) * (h₂ - h₂')

/-- (2) 別解（外心を始点とする位置ベクトル）：外心 O は回転しても外心のままなので，回転した三角形
A'B'C' の垂心 H' は OH'→ = OA'→ + OB'→ + OC'→ で求まる。 -/
theorem part2 : rotatedOrthocenters = {!₂[√3 / 4 + 1 / 12, √3 / 4 - 1 / 12]} := by
  -- 回転した三角形の外心も O
  have hO : IsCircumcenter (rotate !₂[-1 / 6, 1 / 6] (π / 3) A)
      (rotate !₂[-1 / 6, 1 / 6] (π / 3) B) (rotate !₂[-1 / 6, 1 / 6] (π / 3) C)
      !₂[-1 / 6, 1 / 6] := by
    have hd (X : Plane) : dist !₂[-1 / 6, 1 / 6] (rotate !₂[-1 / 6, 1 / 6] (π / 3) X) =
        dist !₂[-1 / 6, 1 / 6] X := by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, NyushiMath.dist_sq_eq_fin_two,
        NyushiMath.dist_sq_eq_fin_two]
      simp only [rotate, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((X 0 + 1 / 6) ^ 2 + (X 1 - 1 / 6) ^ 2) * sin_sq_add_cos_sq (π / 3)
    unfold IsCircumcenter
    rw [hd, hd, hd]
    exact isCircumcenter_iff.2 rfl
  have hH := isOrthocenter_of_isCircumcenter hO
  have he : (!₂[-1 / 6, 1 / 6] : Plane) +
      ((rotate !₂[-1 / 6, 1 / 6] (π / 3) A - !₂[-1 / 6, 1 / 6]) +
      (rotate !₂[-1 / 6, 1 / 6] (π / 3) B - !₂[-1 / 6, 1 / 6]) +
      (rotate !₂[-1 / 6, 1 / 6] (π / 3) C - !₂[-1 / 6, 1 / 6])) =
      !₂[√3 / 4 + 1 / 12, √3 / 4 - 1 / 12] := by
    simp only [rotate, A, B, C, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      cos_pi_div_three, sin_pi_div_three, NyushiMath.vec_sub_fin_two, NyushiMath.vec_add_fin_two,
      NyushiMath.vec_eq_iff_fin_two]
    constructor <;> ring
  rw [he] at hH
  ext H'
  constructor
  · rintro ⟨O, hO', hH'⟩
    rw [isCircumcenter_iff.1 hO'] at hH'
    refine isOrthocenter_unique ?_ hH' hH
    simp only [rotate, A, B, C, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h0
    have : (3 : ℝ) = 0 := by linear_combination -h0 - 3 * sin_sq_add_cos_sq (π / 3)
    norm_num at this
  · rintro rfl
    exact ⟨_, isCircumcenter_iff.2 rfl, hH⟩

end Alt.EulerLine

namespace Alt.CommonPerpendicular

/-- (4) 辺 AC，BD の中点を E，F とすると，AC，BD，EF は互いに垂直で，
(AC/2)² + (BD/2)² + EF² = 1。 -/
theorem midpoints {A B C D : Space} (h : IsTetrahedron A B C D) :
    inner ℝ (midpoint ℝ B D - midpoint ℝ A C) (C - A) = 0 ∧
      inner ℝ (midpoint ℝ B D - midpoint ℝ A C) (D - B) = 0 ∧
      inner ℝ (C - A) (D - B) = 0 ∧
      (‖C - A‖ / 2) ^ 2 + (‖D - B‖ / 2) ^ 2 + ‖midpoint ℝ B D - midpoint ℝ A C‖ ^ 2 = 1 := by
  obtain ⟨-, hAB, hBC, hCD, hDA⟩ := h
  have hAB := congrArg (· ^ 2) hAB
  have hBC := congrArg (· ^ 2) hBC
  have hCD := congrArg (· ^ 2) hCD
  have hDA := congrArg (· ^ 2) hDA
  simp only [NyushiMath.dist_sq_eq_fin_three] at hAB hBC hCD hDA
  have hm (X Y : Space) (i : Fin 3) : midpoint ℝ X Y i = (X i + Y i) / 2 := by
    simp [midpoint_eq_smul_add]
    ring
  simp only [NyushiMath.inner_eq_fin_three, div_pow, NyushiMath.norm_sq_eq_fin_three,
    PiLp.sub_apply, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (hAB - hBC + hDA - hCD) / 4
  · linear_combination (hDA - hAB + hCD - hBC) / 4
  · linear_combination (hDA - hCD - hAB + hBC) / 2
  · linear_combination (hAB + hBC + hCD + hDA) / 4

/-- (4) 別解（共通垂線と相加・相乗平均）：p = AC/2，q = BD/2，r = EF とおくと，AC ⊥ BD で EF は
共通垂線なので体積は (2/3)pqr。p² + q² + r² = 1 から p²q²r² ≤ (1/3)³。 -/
theorem part4 : IsGreatest volumes (2 * √3 / 27) := by
  refine ⟨max_mem_volumes, ?_⟩
  rintro _ ⟨A, B, C, D, h, rfl⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := midpoints h
  rw [tetraVolume, show ({A, B, C, D} : Set Space) = {A, B, D, C} by ext; simp; tauto,
    NyushiMath.volume_tetrahedron_common_perpendicular (E := midpoint ℝ A C)
      (F := midpoint ℝ B D) (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) h₁ h₂, h₃,
    show ‖C - A‖ ^ 2 * ‖D - B‖ ^ 2 - 0 ^ 2 = (‖C - A‖ * ‖D - B‖) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  have hamgm := NyushiMath.mul_mul_le_add_add_div_three_pow (sq_nonneg (‖C - A‖ / 2))
    (sq_nonneg (‖D - B‖ / 2)) (sq_nonneg ‖midpoint ℝ B D - midpoint ℝ A C‖)
  rw [h₄] at hamgm
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc _ = 4 / 9 * ((‖C - A‖ / 2) ^ 2 * (‖D - B‖ / 2) ^ 2 *
        ‖midpoint ℝ B D - midpoint ℝ A C‖ ^ 2) := by ring
    _ ≤ 4 / 9 * (1 / 3) ^ 3 := by gcongr
    _ = _ := by linear_combination (-4 / 729) * h3

end Alt.CommonPerpendicular

end NyushiMath.Waseda.Y2025.Education.Problem01
