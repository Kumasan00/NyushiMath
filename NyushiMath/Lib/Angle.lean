module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# ベクトルのなす角

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 角 ∠BAC の余弦を成分で表す式：AB · AC cos A = AB→ と AC→ の成分ごとの積の和。
  一般の次元で示し，座標平面（x₁x₂ + y₁y₂）と座標空間（x₁x₂ + y₁y₂ + z₁z₂）の場合も置く。
- 座標平面上の角 ∠BAC の正弦・正接を成分で表す式：AB→ = (x₁, y₁)，AC→ = (x₂, y₂) として
  AB · AC sin A = |x₁y₂ - x₂y₁|，
  x₁x₂ + y₁y₂ ≠ 0（A が直角でない）のとき tan A = |x₁y₂ - x₂y₁|/(x₁x₂ + y₁y₂)。
  Mathlib には内積とノルムで表した `InnerProductGeometry.cos_angle_mul_norm_mul_norm`，
  `InnerProductGeometry.sin_angle_mul_norm_mul_norm` がある。
  2直線の傾きから tan(α - β) で求める式と違い，鈍角もそのまま扱える。
- 2直線のなす角：0 でないベクトル u, v を方向ベクトルとする2直線のなす角 θ（0 ≤ θ ≤ π/2）について
  cos θ = |u · v|/(|u||v|)。θ は方向ベクトルのとり方（0 でない定数倍）によらない。
  なす角は，u, v のなす角（0 以上 π 以下）を π/2 を超えるとき π から引いたもの
  `min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v)` で書く。
- 4つの角が直角の四角形は平行四辺形：四角形 ABCD の4つの角がすべて直角なら BC→ = AD→
  （長方形・正方形の4頂点の関係。内積空間で示すので，複素数平面にもそのまま使える）。
- 余弦定理を3辺の長さから内積・余弦・角の大小を求める向きに使う形：AB→·AC→ = (AB² + AC² - BC²)/2，
  cos∠BAC = (AB² + AC² - BC²)/(2 AB · AC)，∠BAC が鈍角 ⟺ BC² > AB² + AC²。正三角形
  （1辺 a）では AB→·AC→ = a²/2，∠BAC = π/3。Mathlib の `EuclideanGeometry.law_cos` は辺の長さを
  余弦で表す向きで，内積の形は
  `real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two`（ベクトル x, y の形）
  しかない。点は内積空間 `V` 上のアフィン空間 `P` の点とする。
- 内積の定義 AB→·AC→ = AB · AC cos∠BAC（3点の形）。Mathlib にあるのはベクトルとノルムの形
  `InnerProductGeometry.cos_angle_mul_norm_mul_norm`。
- 直角 ⟺ 内積が 0：∠ABC = π/2 ⟺ BA→·BC→ = 0（座標平面・座標空間では成分の式）。
- 角と「一直線上にない」：A ≠ B，C ≠ B のとき，A, B, C が一直線上にある ⟺ ∠ABC = 0 または π。
  0 < ∠ABC < π なら A, B, C は三角形をなす。
- 二等辺三角形の底角：BA = BC なら ∠BAC = (π - ∠ABC)/2。
- 2つのベクトルのなす角は偏角の差：大きさ r, s（> 0），偏角 α, β のベクトルのなす角の余弦は
  cos(α - β)，|α - β| ≤ π ならなす角は |α - β|（中心角 ∠XOY の形も）。傾き m₁, m₂ の向きのベクトル
  (1, m₁), (1, m₂) のなす角は |arctan m₁ - arctan m₂|（傾斜角の差）。Mathlib にあるのは複素数平面の
  `Complex.angle_eq_abs_arg` だけ。
- 2辺がそれぞれ垂直な2角は等しい（平面）：a ⊥ c，b ⊥ d で a, b のなす角と c, d のなす角がともに鋭角
  なら，2つの角は等しい。
-/

@[expose] public section

namespace NyushiMath

open EuclideanGeometry Real

/-- なす角の余弦（成分表示）：座標空間 ℝⁿ の3点 A, B, C について
AB · AC cos∠BAC = Σᵢ (Bᵢ - Aᵢ)(Cᵢ - Aᵢ)。 -/
theorem cos_angle_mul_dist_mul_dist {n : ℕ} (A B C : EuclideanSpace ℝ (Fin n)) :
    cos (∠ B A C) * (dist A B * dist A C) = ∑ i, (B i - A i) * (C i - A i) := by
  rw [EuclideanGeometry.angle, dist_comm A B, dist_comm A C, dist_eq_norm, dist_eq_norm,
    vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, PiLp.sub_apply, star_trivial, WithLp.ofLp_sub, Pi.sub_apply, mul_comm]

/-- なす角の余弦（成分表示）：座標平面上の3点 A, B, C について，AB→ = (x₁, y₁)，AC→ = (x₂, y₂)
とすると AB · AC cos∠BAC = x₁x₂ + y₁y₂。`cos_angle_mul_dist_mul_dist` で座標平面の場合。 -/
theorem cos_angle_mul_dist_mul_dist_fin_two (A B C : EuclideanSpace ℝ (Fin 2)) :
    cos (∠ B A C) * (dist A B * dist A C) =
      (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) := by
  rw [cos_angle_mul_dist_mul_dist, Fin.sum_univ_two]

/-- なす角の余弦（成分表示）：座標空間の3点 A, B, C について，AB→ = (x₁, y₁, z₁)，
AC→ = (x₂, y₂, z₂) とすると AB · AC cos∠BAC = x₁x₂ + y₁y₂ + z₁z₂。
`cos_angle_mul_dist_mul_dist` で座標空間の場合。 -/
theorem cos_angle_mul_dist_mul_dist_fin_three (A B C : EuclideanSpace ℝ (Fin 3)) :
    cos (∠ B A C) * (dist A B * dist A C) =
      (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) + (B 2 - A 2) * (C 2 - A 2) := by
  rw [cos_angle_mul_dist_mul_dist, Fin.sum_univ_three]

/-- なす角の正弦（成分表示）：座標平面上の3点 A, B, C について，AB→ = (x₁, y₁)，AC→ = (x₂, y₂)
とすると AB · AC sin∠BAC = |x₁y₂ - x₂y₁|。 -/
theorem sin_angle_mul_dist_mul_dist_fin_two (A B C : EuclideanSpace ℝ (Fin 2)) :
    sin (∠ B A C) * (dist A B * dist A C) =
      |(B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)| := by
  rw [EuclideanGeometry.angle, dist_comm A B, dist_comm A C, dist_eq_norm, dist_eq_norm,
    vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.sin_angle_mul_norm_mul_norm,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, ← Real.sqrt_sq_eq_abs]
  simp only [dotProduct, Fin.sum_univ_two, PiLp.sub_apply, star_trivial, WithLp.ofLp_sub,
    Pi.sub_apply]
  congr 1
  ring

/-- なす角の正接（成分表示）：座標平面上の3点 A, B, C について，AB→ = (x₁, y₁)，AC→ = (x₂, y₂)
とし，x₁x₂ + y₁y₂ ≠ 0（∠BAC が直角でない）とすると tan∠BAC = |x₁y₂ - x₂y₁|/(x₁x₂ + y₁y₂)。 -/
theorem tan_angle_fin_two (A B C : EuclideanSpace ℝ (Fin 2))
    (h : (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) ≠ 0) :
    tan (∠ B A C) = |(B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)| /
      ((B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1)) := by
  have hd : dist A B * dist A C ≠ 0 := by
    intro h0
    apply h
    rw [← cos_angle_mul_dist_mul_dist_fin_two, h0, mul_zero]
  rw [tan_eq_sin_div_cos, ← sin_angle_mul_dist_mul_dist_fin_two,
    ← cos_angle_mul_dist_mul_dist_fin_two, mul_div_mul_right _ _ hd]

section LineAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 2直線のなす角は方向ベクトルのとり方によらない：方向ベクトル u, v を 0 でない定数倍した
k u, l v を方向ベクトルとしても，2直線のなす角は変わらない。 -/
theorem lineAngle_smul_smul {u v : E} {k l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0) :
    min (InnerProductGeometry.angle (k • u) (l • v))
        (π - InnerProductGeometry.angle (k • u) (l • v)) =
      min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v) := by
  rcases lt_or_gt_of_ne hk with hk | hk <;> rcases lt_or_gt_of_ne hl with hl | hl
  · rw [InnerProductGeometry.angle_smul_left_of_neg _ _ hk,
      InnerProductGeometry.angle_smul_right_of_neg _ _ hl, InnerProductGeometry.angle_neg_neg]
  · rw [InnerProductGeometry.angle_smul_left_of_neg _ _ hk,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hl, InnerProductGeometry.angle_neg_left,
      sub_sub_cancel, min_comm]
  · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hk,
      InnerProductGeometry.angle_smul_right_of_neg _ _ hl, InnerProductGeometry.angle_neg_right,
      sub_sub_cancel, min_comm]
  · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hk,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hl]

/-- 2直線のなす角の余弦：0 でないベクトル u, v を方向ベクトルとする2直線のなす角 θ について
cos θ = |u · v|/(|u||v|)（u, v のなす角の余弦の絶対値）。 -/
theorem cos_lineAngle {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    cos (min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v)) =
      |inner ℝ u v| / (‖u‖ * ‖v‖) := by
  set θ := InnerProductGeometry.angle u v
  have hθ : cos (min θ (π - θ)) = |cos θ| := by
    rcases le_total θ (π / 2) with h | h
    · rw [min_eq_left (by linarith), abs_of_nonneg (cos_nonneg_of_mem_Icc
        ⟨by linarith [pi_pos, InnerProductGeometry.angle_nonneg u v], h⟩)]
    · rw [min_eq_right (by linarith), cos_pi_sub, abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le
        h (by linarith [pi_pos, InnerProductGeometry.angle_le_pi u v]))]
  rw [hθ, InnerProductGeometry.cos_angle, abs_div,
    abs_of_pos (mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv))]

/-- 2直線のなす角が φ（0 ≤ φ ≤ π/2）であるための条件：0 でないベクトル u, v を方向ベクトルとする
2直線のなす角が φ であるのは，(u · v)² = cos²φ |u|²|v|² のとき（`cos_lineAngle` の両辺を2乗）。 -/
theorem lineAngle_eq_iff {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 (π / 2)) :
    min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v) = φ ↔
      inner ℝ u v ^ 2 = cos φ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
  set θ := InnerProductGeometry.angle u v
  have h0 := InnerProductGeometry.angle_nonneg u v
  have hπ := InnerProductGeometry.angle_le_pi u v
  have hm : min θ (π - θ) ∈ Set.Icc 0 π :=
    ⟨le_min h0 (by linarith), (min_le_right _ _).trans (by linarith)⟩
  have hφ' : φ ∈ Set.Icc 0 π := ⟨hφ.1, by linarith [hφ.2, pi_pos]⟩
  have hcφ : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
  have hn : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv)
  rw [← injOn_cos.eq_iff hm hφ', cos_lineAngle hu hv, div_eq_iff hn.ne', ← mul_pow, ← mul_pow,
    ← sq_abs (inner ℝ u v)]
  exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).symm

/-- なす角が 45° の2直線：0 でないベクトル u, v を方向ベクトルとする2直線のなす角が π/4 である
のは，2(u · v)² = |u|²|v|² のとき。`lineAngle_eq_iff` で φ = π/4 の場合。 -/
theorem lineAngle_eq_pi_div_four_iff {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v) = π / 4 ↔
      2 * inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hs : cos (π / 4) ^ 2 = 1 / 2 := by
    rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [lineAngle_eq_iff hu hv ⟨by positivity, by linarith [pi_pos]⟩, hs]
  constructor <;> intro h <;> linarith

end LineAngle

section Rectangle

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 4つの角が直角の四角形は平行四辺形（内積の形）：四角形 ABCD で AD→ · AB→ = BA→ · BC→ =
CB→ · CD→ = DC→ · DA→ = 0 ならば BC→ = AD→（長方形の4頂点の関係）。AB→ = u，AD→ = v，AC→ = w と
おくと，3つの角の条件から u · v = 0，u · w = |u|²，v · w = |v|² で，残りの角の条件から
|w - u - v|² = |w|² - |u|² - |v|² = 0。 -/
theorem sub_eq_sub_of_inner_eq_zero {A B C D : E} (hA : ⟪D - A, B - A⟫ = 0)
    (hB : ⟪A - B, C - B⟫ = 0) (hC : ⟪B - C, D - C⟫ = 0) (hD : ⟪C - D, A - D⟫ = 0) :
    C - B = D - A := by
  set u := B - A
  set v := D - A
  set w := C - A
  have e₁ : A - B = -u := by simp [u]
  have e₂ : C - B = w - u := by simp [u, w]
  have e₃ : B - C = u - w := by simp [u, w]
  have e₄ : D - C = v - w := by simp [v, w]
  have e₅ : C - D = w - v := by simp [v, w]
  have e₆ : A - D = -v := by simp [v]
  rw [e₁, e₂] at hB
  rw [e₃, e₄] at hC
  rw [e₅, e₆] at hD
  simp only [inner_neg_left, inner_neg_right, inner_sub_left, inner_sub_right] at hB hC hD
  have h : ‖w - u - v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm u v, real_inner_comm u w, real_inner_comm v w] at *
    linear_combination hA + hB + hC + hD
  have h0 : w - u - v = 0 := by
    rwa [sq_eq_zero_iff, norm_eq_zero] at h
  rw [e₂, ← sub_eq_zero, ← h0]

/-- 4つの角が直角の四角形は平行四辺形：四角形 ABCD で ∠DAB = ∠ABC = ∠BCD = ∠CDA = π/2 ならば
BC→ = AD→（長方形の4頂点の関係）。`sub_eq_sub_of_inner_eq_zero` を角の形にしたもの
（辺の長さが 0 でも成り立つ）。 -/
theorem sub_eq_sub_of_angle_eq_pi_div_two {A B C D : E} (hA : ∠ D A B = π / 2)
    (hB : ∠ A B C = π / 2) (hC : ∠ B C D = π / 2) (hD : ∠ C D A = π / 2) :
    C - B = D - A :=
  sub_eq_sub_of_inner_eq_zero
    ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hA)
    ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hB)
    ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hC)
    ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hD)

end Rectangle

section LawOfCosines

open RealInnerProductSpace

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- 余弦定理（内積の形）：3点 A, B, C について AB→·AC→ = (AB² + AC² - BC²)/2。 -/
theorem inner_vsub_vsub_eq_dist_sq (A B C : P) :
    ⟪B -ᵥ A, C -ᵥ A⟫ = (dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2) / 2 := by
  rw [dist_comm A B, dist_comm A C, dist_eq_norm_vsub V B A, dist_eq_norm_vsub V C A,
    dist_eq_norm_vsub V B C, ← vsub_sub_vsub_cancel_right B C A, norm_sub_sq_real]
  ring

/-- 余弦定理：B ≠ A，C ≠ A のとき cos∠BAC = (AB² + AC² - BC²)/(2 AB · AC)。
`inner_vsub_vsub_eq_dist_sq` を AB · AC で割ったもの。 -/
theorem cos_angle_eq_dist_sq {A B C : P} (hB : B ≠ A) (hC : C ≠ A) :
    cos (∠ B A C) =
      (dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2) / (2 * dist A B * dist A C) := by
  have hAB : dist A B ≠ 0 := dist_ne_zero.2 hB.symm
  have hAC : dist A C ≠ 0 := dist_ne_zero.2 hC.symm
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, inner_vsub_vsub_eq_dist_sq,
    ← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, dist_comm B A, dist_comm C A]
  field_simp

/-- 鈍角の判定：B ≠ A，C ≠ A のとき ∠BAC が鈍角 ⟺ BC² > AB² + AC²。余弦定理
`cos_angle_eq_dist_sq` で cos∠BAC の符号を分子 AB² + AC² - BC² の符号に直す。 -/
theorem pi_div_two_lt_angle_iff_dist_sq {A B C : P} (hB : B ≠ A) (hC : C ≠ A) :
    π / 2 < ∠ B A C ↔ dist A B ^ 2 + dist A C ^ 2 < dist B C ^ 2 := by
  have hD : 0 < 2 * dist A B * dist A C := by
    have := dist_pos.2 hB.symm
    have := dist_pos.2 hC.symm
    positivity
  -- cos∠BAC · 2AB·AC = AB² + AC² - BC²
  have key : cos (∠ B A C) * (2 * dist A B * dist A C) =
      dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2 := by
    rw [cos_angle_eq_dist_sq hB hC]
    exact div_mul_cancel₀ _ hD.ne'
  constructor
  · intro h
    have hcos := cos_neg_of_pi_div_two_lt_of_lt h
      (by linarith [EuclideanGeometry.angle_le_pi B A C, pi_pos])
    nlinarith
  · intro h
    by_contra hle
    have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [EuclideanGeometry.angle_nonneg B A C, pi_pos]) (not_lt.1 hle)
    nlinarith

/-- 鈍角でない条件：B ≠ A，C ≠ A のとき ∠BAC ≤ π/2 ⟺ BC² ≤ AB² + AC²。
`pi_div_two_lt_angle_iff_dist_sq` の否定。 -/
theorem angle_le_pi_div_two_iff_dist_sq {A B C : P} (hB : B ≠ A) (hC : C ≠ A) :
    ∠ B A C ≤ π / 2 ↔ dist B C ^ 2 ≤ dist A B ^ 2 + dist A C ^ 2 := by
  rw [← not_lt, pi_div_two_lt_angle_iff_dist_sq hB hC, not_lt]

/-- 正三角形の2辺のベクトルの内積：1辺 a の正三角形 ABC で AB→·AC→ = a²/2。
`inner_vsub_vsub_eq_dist_sq` で AB = BC = CA = a の場合。 -/
theorem inner_vsub_vsub_of_equilateral {A B C : P} {a : ℝ} (hAB : dist A B = a)
    (hBC : dist B C = a) (hCA : dist C A = a) : ⟪B -ᵥ A, C -ᵥ A⟫ = a ^ 2 / 2 := by
  rw [inner_vsub_vsub_eq_dist_sq, hAB, hBC, dist_comm, hCA]
  ring

/-- 正三角形の内角は π/3：1辺 a（a ≠ 0）の正三角形 ABC で ∠BAC = π/3。
`cos_angle_eq_dist_sq` で AB = BC = CA = a の場合（cos∠BAC = 1/2）。 -/
theorem angle_eq_pi_div_three_of_equilateral {A B C : P} {a : ℝ} (ha : a ≠ 0)
    (hAB : dist A B = a) (hBC : dist B C = a) (hCA : dist C A = a) : ∠ B A C = π / 3 := by
  have hB : B ≠ A := fun h ↦ ha (by rw [← hAB, h, dist_self])
  have hC : C ≠ A := fun h ↦ ha (by rw [← hCA, h, dist_self])
  have hcos : cos (∠ B A C) = cos (π / 3) := by
    rw [cos_angle_eq_dist_sq hB hC, hAB, hBC, dist_comm, hCA, cos_pi_div_three]
    field_simp
    ring
  exact injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [pi_pos]⟩ hcos

/-- 二等辺三角形の底角：BA = BC，A ≠ B のとき ∠BAC = (π - ∠ABC)/2。Mathlib の
`EuclideanGeometry.angle_eq_angle_of_dist_eq`（底角は等しい）と
`EuclideanGeometry.angle_add_angle_add_angle_eq_pi`（内角の和）から。 -/
theorem angle_eq_pi_sub_div_two_of_dist_eq {A B C : P} (h : dist B A = dist B C) (hAB : A ≠ B) :
    ∠ B A C = (π - ∠ A B C) / 2 := by
  have h₁ := EuclideanGeometry.angle_eq_angle_of_dist_eq h
  have h₂ := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hAB.symm
  rw [EuclideanGeometry.angle_comm C A B] at h₂
  linarith

/-- 内積の定義（3点の形）：AB→·AC→ = AB · AC cos∠BAC。 -/
theorem inner_vsub_vsub_eq_dist_mul_cos (A B C : P) :
    ⟪B -ᵥ A, C -ᵥ A⟫ = dist A B * dist A C * cos (∠ B A C) := by
  rw [EuclideanGeometry.angle, dist_comm A B, dist_comm A C, dist_eq_norm_vsub V,
    dist_eq_norm_vsub V, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, mul_comm]

/-- 角と「一直線上にない」の言い換え：A ≠ B，C ≠ B のとき，3点 A, B, C が一直線上にあるのは
∠ABC = 0 または ∠ABC = π のとき。Mathlib の
`EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi` から，A = B，C = B の場合を
除いたもの。 -/
theorem collinear_iff_angle {A B C : P} (hA : A ≠ B) (hC : C ≠ B) :
    Collinear ℝ {A, B, C} ↔ ∠ A B C = 0 ∨ ∠ A B C = π := by
  rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, or_iff_right hA, or_iff_right hC]

/-- 0 < ∠ABC < π なら A, B, C は三角形をなす（一直線上にない）。`collinear_iff_angle` から。 -/
theorem affineIndependent_of_angle_mem_Ioo {A B C : P} (hA : A ≠ B) (hC : C ≠ B)
    (h : ∠ A B C ∈ Set.Ioo 0 π) : AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_angle hA hC]
  exact not_or.2 ⟨h.1.ne', h.2.ne⟩

end LawOfCosines

section RightAngle

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 内積の定義（3点の形。ベクトルを差 B - A で書いたもの）：AB→·AC→ = AB · AC cos∠BAC。
`inner_vsub_vsub_eq_dist_mul_cos` で点が内積空間の元の場合。 -/
theorem inner_sub_sub_eq_dist_mul_cos (A B C : E) :
    ⟪B - A, C - A⟫ = dist A B * dist A C * cos (∠ B A C) :=
  inner_vsub_vsub_eq_dist_mul_cos A B C

/-- 直角 ⟺ 内積が 0：∠ABC = π/2 ⟺ BA→·BC→ = 0。 -/
theorem angle_eq_pi_div_two_iff_inner_eq_zero {A B C : E} :
    ∠ A B C = π / 2 ↔ ⟪A - B, C - B⟫ = 0 :=
  (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).symm

/-- 直角 ⟺ 内積が 0（座標平面の成分表示）。`angle_eq_pi_div_two_iff_inner_eq_zero` で座標平面の場合。 -/
theorem angle_eq_pi_div_two_iff_fin_two {A B C : EuclideanSpace ℝ (Fin 2)} :
    ∠ A B C = π / 2 ↔ (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) = 0 := by
  rw [angle_eq_pi_div_two_iff_inner_eq_zero, inner_eq_fin_two]
  rfl

/-- 直角 ⟺ 内積が 0（座標空間の成分表示）。`angle_eq_pi_div_two_iff_inner_eq_zero` で座標空間の場合。 -/
theorem angle_eq_pi_div_two_iff_fin_three {A B C : EuclideanSpace ℝ (Fin 3)} :
    ∠ A B C = π / 2 ↔ (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) +
      (A 2 - B 2) * (C 2 - B 2) = 0 := by
  rw [angle_eq_pi_div_two_iff_inner_eq_zero, inner_eq_fin_three]
  rfl

end RightAngle

section Polar

/-- 2つのベクトルのなす角の余弦は偏角の差の余弦：r, s > 0 のとき，大きさ r，偏角 α のベクトルと
大きさ s，偏角 β のベクトルのなす角 θ について cos θ = cos(α - β)。 -/
theorem cos_angle_smul_polar_fin_two {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (α β : ℝ) :
    cos (InnerProductGeometry.angle (r • !₂[cos α, sin α] : EuclideanSpace ℝ (Fin 2))
      (s • !₂[cos β, sin β])) = cos (α - β) := by
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs, InnerProductGeometry.cos_angle]
  simp [EuclideanSpace.norm_eq, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two,
    dotProduct, cos_sub]
  ring

/-- 2つのベクトルのなす角は偏角の差：r, s > 0，|α - β| ≤ π のとき，大きさ r，偏角 α のベクトルと
大きさ s，偏角 β のベクトルのなす角は |α - β|。`cos_angle_smul_polar_fin_two` から。 -/
theorem angle_smul_polar_fin_two {r s α β : ℝ} (hr : 0 < r) (hs : 0 < s) (h : |α - β| ≤ π) :
    InnerProductGeometry.angle (r • !₂[cos α, sin α] : EuclideanSpace ℝ (Fin 2))
      (s • !₂[cos β, sin β]) = |α - β| := by
  rw [← arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _),
    cos_angle_smul_polar_fin_two hr hs, ← cos_abs, arccos_cos (abs_nonneg _) h]

/-- 中心角の余弦は偏角の差の余弦：OX→ = r(cos α, sin α)，OY→ = s(cos β, sin β)（r, s > 0）のとき
cos∠XOY = cos(α - β)。`cos_angle_smul_polar_fin_two` の点の形。 -/
theorem cos_angle_of_sub_eq_polar {O X Y : EuclideanSpace ℝ (Fin 2)} {r s α β : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hX : X - O = r • !₂[cos α, sin α]) (hY : Y - O = s • !₂[cos β, sin β]) :
    cos (∠ X O Y) = cos (α - β) := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hX, hY, cos_angle_smul_polar_fin_two hr hs]

/-- 中心角は偏角の差：OX→ = r(cos α, sin α)，OY→ = s(cos β, sin β)（r, s > 0），|α - β| ≤ π のとき
∠XOY = |α - β|。`angle_smul_polar_fin_two` の点の形。 -/
theorem angle_of_sub_eq_polar {O X Y : EuclideanSpace ℝ (Fin 2)} {r s α β : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hX : X - O = r • !₂[cos α, sin α]) (hY : Y - O = s • !₂[cos β, sin β])
    (h : |α - β| ≤ π) : ∠ X O Y = |α - β| := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hX, hY, angle_smul_polar_fin_two hr hs h]

/-- 2直線のなす角は傾斜角の差：傾き m₁, m₂ の向きのベクトル (1, m₁), (1, m₂) のなす角は
|arctan m₁ - arctan m₂|。`angle_smul_polar_fin_two` で
(1, m) = √(1 + m²)(cos(arctan m), sin(arctan m)) の場合。 -/
theorem angle_slope_fin_two (m₁ m₂ : ℝ) :
    InnerProductGeometry.angle (!₂[1, m₁] : EuclideanSpace ℝ (Fin 2)) !₂[1, m₂] =
      |arctan m₁ - arctan m₂| := by
  have e (m : ℝ) : (!₂[1, m] : EuclideanSpace ℝ (Fin 2)) =
      √(1 + m ^ 2) • !₂[cos (arctan m), sin (arctan m)] := by
    have : √(1 + m ^ 2) ≠ 0 := by positivity
    rw [cos_arctan, sin_arctan]
    ext i
    fin_cases i <;> simp <;> field_simp
  rw [e, e]
  refine angle_smul_polar_fin_two (by positivity) (by positivity) (abs_le.2 ⟨?_, ?_⟩)
  all_goals linarith [neg_pi_div_two_lt_arctan m₁, arctan_lt_pi_div_two m₁,
    neg_pi_div_two_lt_arctan m₂, arctan_lt_pi_div_two m₂]

end Polar

section PerpendicularSides

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 2辺がそれぞれ垂直な2角は等しい（平面）：平面で a ⊥ c，b ⊥ d，a · b > 0，c · d > 0
（なす角はどちらも鋭角）ならば，a，b のなす角と c，d のなす角は等しい。平面で c ≠ 0 に垂直な
ベクトルは c を 90° 回転したベクトルの実数倍
（`Orientation.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two`）で，回転はなす角を
変えないことから。 -/
theorem angle_eq_angle_of_inner_eq_zero (hE : Module.finrank ℝ E = 2) {a b c d : E}
    (hac : ⟪a, c⟫ = 0) (hbd : ⟪b, d⟫ = 0) (hab : 0 < ⟪a, b⟫) (hcd : 0 < ⟪c, d⟫) :
    InnerProductGeometry.angle a b = InnerProductGeometry.angle c d := by
  have : Fact (Module.finrank ℝ E = 2) := ⟨hE⟩
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  let o : Orientation ℝ E (Fin 2) := (Module.finBasisOfFinrankEq ℝ E hE).orientation
  have hc : c ≠ 0 := by rintro rfl; simp at hcd
  have hd : d ≠ 0 := by rintro rfl; simp at hcd
  rw [real_inner_comm] at hac hbd
  obtain ⟨k, rfl⟩ :=
    (o.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two.1 hac).resolve_left hc
  obtain ⟨l, rfl⟩ :=
    (o.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two.1 hbd).resolve_left hd
  rw [o.rotation_pi_div_two] at hab ⊢
  rw [real_inner_smul_left, real_inner_smul_right, o.inner_comp_rightAngleRotation] at hab
  have hJ := o.rightAngleRotation.toLinearIsometry.angle_map c d
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hJ
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hl : l < 0 := by
      by_contra hl
      push Not at hl
      nlinarith [mul_nonneg (neg_nonneg.2 hk.le) (mul_nonneg hl hcd.le)]
    rw [InnerProductGeometry.angle_smul_left_of_neg _ _ hk,
      InnerProductGeometry.angle_smul_right_of_neg _ _ hl, InnerProductGeometry.angle_neg_neg, hJ]
  · simp at hab
  · have hl : 0 < l := by
      by_contra hl
      push Not at hl
      nlinarith [mul_nonneg hk.le (mul_nonneg (neg_nonneg.2 hl) hcd.le)]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hk,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hl, hJ]

end PerpendicularSides

end NyushiMath
