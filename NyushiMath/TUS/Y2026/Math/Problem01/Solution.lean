module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween

/-!
# 東京理科大学 2026年度入試 理学部第一部 数学科・応用数学科指定 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2026/Math/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2026.Math.Problem01

open MeasureTheory Complex
open scoped Affine Real

/-- α = √(3/2)(-1 + i)。 -/
noncomputable def α : ℂ := √(3 / 2) * (-1 + I)

/-- β = √(3/2)(1 - i)。 -/
noncomputable def β : ℂ := √(3 / 2) * (1 - I)

/-- f(z) = |z - α| + |z - β| - 4。 -/
noncomputable def f (z : ℂ) : ℝ := ‖z - α‖ + ‖z - β‖ - 4

/-- g₁(z) = f((1/√2)(1 + i)(z - 2 - 2i))。 -/
noncomputable def g₁ (z : ℂ) : ℝ := f (1 / √2 * (1 + I) * (z - 2 - 2 * I))

/-- g₂(z) = f((1/√2)(1 - i)(z + 2 + 2i))。 -/
noncomputable def g₂ (z : ℂ) : ℝ := f (1 / √2 * (1 - I) * (z + 2 + 2 * I))

/-- f(z) = 0 をみたす点 z が描く曲線 C。 -/
def C : Set ℂ := {z | f z = 0}

/-- g₁(z) = 0 をみたす点 z が描く曲線 C₁。 -/
def C₁ : Set ℂ := {z | g₁ z = 0}

/-- g₂(z) = 0 をみたす点 z が描く曲線 C₂。 -/
def C₂ : Set ℂ := {z | g₂ z = 0}

/-- C で囲まれた部分：C 上にない点のうち，C を横切らずに行ける範囲（C の補集合の連結成分）が
有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
noncomputable def region : Set ℂ :=
  closure {z | z ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ z)}

/-- 直線 ℓ は C₁ と C₂ の両方に接し，C₁ との接点が P，C₂ との接点が Q である：ℓ と C₁ の共有点は
P だけ，ℓ と C₂ の共有点は Q だけ。 -/
def IsCommonTangent (ℓ : AffineSubspace ℝ ℂ) (P Q : ℂ) : Prop :=
  Module.finrank ℝ ℓ.direction = 1 ∧ (ℓ : Set ℂ) ∩ C₁ = {P} ∧ (ℓ : Set ℂ) ∩ C₂ = {Q}

/-- (3) の設定：ℓ₁，ℓ₂ は C₁ と C₂ の両方に接する，互いに平行な（相異なる）2つの直線。ℓ₁ と C₁，C₂ との
接点は P₁(a₁ + b₁i)，P₂(a₂ + b₂i)，ℓ₂ と C₁，C₂ との接点は P₃(a₃ + b₃i)，P₄(a₄ + b₄i)。点 c₁i は ℓ₁ 上，
点 c₂i は ℓ₂ 上にあり，c₁ > c₂。 -/
def Setting (ℓ₁ ℓ₂ : AffineSubspace ℝ ℂ) (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ : ℝ) : Prop :=
  IsCommonTangent ℓ₁ (a₁ + b₁ * I) (a₂ + b₂ * I) ∧
    IsCommonTangent ℓ₂ (a₃ + b₃ * I) (a₄ + b₄ * I) ∧
    ℓ₁ ∥ ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧ (c₁ * I : ℂ) ∈ ℓ₁ ∧ (c₂ * I : ℂ) ∈ ℓ₂ ∧ c₁ > c₂

/-- z₁ が C₁ 上を，z₂ が C₂ 上を動くとき，z₁ と z₂ を結ぶ線分上の点全体がなす領域。 -/
def swept : Set ℂ := {z | ∃ z₁ ∈ C₁, ∃ z₂ ∈ C₂, z ∈ segment ℝ z₁ z₂}

/-- 座標平面の点 (x, y) を複素数 x + yi とみなす対応（面積を変えない）。 -/
theorem volume_preimage_ofReal_add (S : Set ℂ) :
    volume ((fun p : ℝ × ℝ ↦ (p.1 + p.2 * I : ℂ)) ⁻¹' S) = volume S := by
  have h : (fun p : ℝ × ℝ ↦ (p.1 + p.2 * I : ℂ)) = Complex.measurableEquivRealProd.symm :=
    funext fun p ↦ by rw [Complex.measurableEquivRealProd_symm_apply]; apply Complex.ext <;> simp
  rw [h]
  exact (Complex.volume_preserving_equiv_real_prod.symm _).measure_preimage_equiv S

/-- (1/√2)(1 + i) = cos(π/4) + i sin(π/4) の絶対値は 1。 -/
theorem norm_rot : ‖(1 / √2 * (1 + I) : ℂ)‖ = 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : √2 ≠ 0 := by positivity
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  have hc : (1 / √2 * (1 + I) : ℂ) = (1 / √2 : ℝ) + (1 / √2 : ℝ) * I := by push_cast; ring
  rw [hc]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  field_simp
  linarith

/-- α，β は 2点 √3 i，-√3 i を原点を中心として π/4 だけ回転した点。 -/
theorem α_β_eq : α = 1 / √2 * (1 + I) * (√3 * I) ∧ β = 1 / √2 * (1 + I) * (-(√3 * I)) := by
  have h : (√(3 / 2) : ℂ) = 1 / √2 * √3 := by
    rw [Real.sqrt_div zero_le_three]
    push_cast
    ring
  constructor
  · rw [α, h]
    linear_combination (-(1 / √2 * √3) : ℂ) * I_sq
  · rw [β, h]
    linear_combination (1 / √2 * √3 : ℂ) * I_sq

/-- C を原点を中心として -π/4 だけ回転した曲線は，2点 √3 i，-√3 i を焦点とし，焦点からの距離の和が
4 の楕円：f((1/√2)(1 + i)w) = |w - √3 i| + |w + √3 i| - 4。 -/
theorem f_rot (w : ℂ) :
    f (1 / √2 * (1 + I) * w) = ‖w - √3 * I‖ + ‖w + √3 * I‖ - 4 := by
  rw [f, α_β_eq.1, α_β_eq.2, ← mul_sub, ← mul_sub, norm_mul _ (w - _), norm_mul _ (w - _), norm_rot,
    one_mul, one_mul, sub_neg_eq_add]

/-- C を原点を中心として -π/4 だけ回転した楕円の方程式は x² + y²/4 = 1（長軸の長さ 4，焦点間の距離
2√3 なので，短軸の長さは 2√(2² - (√3)²) = 2）。 -/
theorem f_rot_eq_zero_iff (w : ℂ) :
    f (1 / √2 * (1 + I) * w) = 0 ↔ w.re ^ 2 + w.im ^ 2 / 4 = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt zero_le_three
  have hd₁ : ‖w - √3 * I‖ ^ 2 = w.re ^ 2 + (w.im - √3) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hd₂ : ‖w + √3 * I‖ ^ 2 = w.re ^ 2 + (w.im + √3) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hn₁ := norm_nonneg (w - √3 * I)
  have hn₂ := norm_nonneg (w + √3 * I)
  rw [f_rot, sub_eq_zero]
  set d₁ := ‖w - √3 * I‖
  set d₂ := ‖w + √3 * I‖
  constructor
  · intro h
    -- d₂² - d₁² = 4√3 y と d₁ + d₂ = 4 から d₂ - d₁ = √3 y，よって d₂ = 2 + √3 y/2
    have e : d₂ = 2 + √3 * w.im / 2 := by
      linear_combination (hd₂ - hd₁) / 8 + h / 2 - (d₂ - d₁) / 8 * h
    rw [e] at hd₂
    linear_combination -hd₂ + (w.im ^ 2 / 4 - 1) * h3
  · intro h
    have hy : w.im ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg w.re]
    obtain ⟨hy₁, hy₂⟩ := abs_le_of_sq_le_sq' hy zero_le_two
    have hs0 := Real.sqrt_nonneg 3
    have hs2 : √3 ≤ 2 := by nlinarith
    have hp : 0 ≤ 2 + √3 * w.im / 2 := by nlinarith
    have hm : 0 ≤ 2 - √3 * w.im / 2 := by nlinarith
    have e₂ : d₂ = 2 + √3 * w.im / 2 := by
      rw [← sq_eq_sq₀ hn₂ hp]
      linear_combination hd₂ + h - (w.im ^ 2 / 4 - 1) * h3
    have e₁ : d₁ = 2 - √3 * w.im / 2 := by
      rw [← sq_eq_sq₀ hn₁ hm]
      linear_combination hd₁ + h - (w.im ^ 2 / 4 - 1) * h3
    linarith

/-- 楕円で囲まれた部分の面積：a, b > 0 のとき，(x - x₀)²/a² + (y - y₀)²/b² ≤ 1 の表す図形の面積は
πab（円を軸の方向に拡大したもの）。 -/
theorem volume_ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ : ℝ) :
    volume {p : ℝ × ℝ | (p.1 - x₀) ^ 2 / a ^ 2 + (p.2 - y₀) ^ 2 / b ^ 2 ≤ 1} =
      ENNReal.ofReal (π * a * b) := by
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prodMap (a⁻¹ • LinearMap.id) (b⁻¹ • LinearMap.id) with hL
  have hdet : LinearMap.det L = (a * b)⁻¹ := by
    simp [hL, LinearMap.det_prodMap, mul_inv_rev, mul_comm]
  have hset : {p : ℝ × ℝ | (p.1 - x₀) ^ 2 / a ^ 2 + (p.2 - y₀) ^ 2 / b ^ 2 ≤ 1} =
      L ⁻¹' {p | (p.1 - x₀ / a) ^ 2 + (p.2 - y₀ / b) ^ 2 ≤ 1 ^ 2} := by
    ext p
    simp only [hL, Set.mem_ofPred_eq, Set.mem_preimage, LinearMap.prodMap_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [show (a⁻¹ * p.1 - x₀ / a) ^ 2 + (b⁻¹ * p.2 - y₀ / b) ^ 2 =
      (p.1 - x₀) ^ 2 / a ^ 2 + (p.2 - y₀) ^ 2 / b ^ 2 by ring, one_pow]
  rw [hset, Measure.addHaar_preimage_linearMap _ (by rw [hdet]; positivity), hdet, inv_inv,
    abs_of_pos (by positivity), NyushiMath.volume_closedDisk _ _ zero_le_one,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- (1) (ア) C で囲まれた部分の面積は 2π。 -/
theorem part1 : (volume region).toReal = 2 * π := by
  -- 座標平面の点 (x, y) に，x + yi を原点を中心として π/4 だけ回転した点を対応させる
  let c : Circle := ⟨1 / √2 * (1 + I), mem_sphere_zero_iff_norm.2 norm_rot⟩
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.trans (rotation c).toContinuousLinearEquiv
  have he (p : ℝ × ℝ) : e p = 1 / √2 * (1 + I) * (p.1 + p.2 * I) := by
    simp only [e, ContinuousLinearEquiv.trans_apply, Complex.equivRealProdCLM_symm_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    exact rotation_apply c _
  have hvol : volume (e ⁻¹' region) = volume region := by
    have : e ⁻¹' region =
        (fun p : ℝ × ℝ ↦ (p.1 + p.2 * I : ℂ)) ⁻¹' (rotation c ⁻¹' region) := by
      ext p
      simp [e, Complex.equivRealProdCLM_symm_apply]
    rw [this, volume_preimage_ofReal_add]
    exact (rotation c).measurePreserving.measure_preimage_equiv
      (f := (rotation c).toMeasurableEquiv) _
  -- C は楕円 x² + y²/4 = 1 に対応する
  have hC : e ⁻¹' C = {p : ℝ × ℝ | (p.1 - 0) ^ 2 / 1 ^ 2 + (p.2 - 0) ^ 2 / 2 ^ 2 = 1} := by
    ext p
    rw [Set.mem_preimage, C, Set.mem_ofPred_eq, he, f_rot_eq_zero_iff]
    norm_num
  rw [← hvol, region, NyushiMath.preimage_closure_enclosed, hC,
    NyushiMath.closure_enclosed_ellipse one_pos two_pos, volume_ellipse one_pos two_pos,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- ((1/√2)(1 + i))((1/√2)(1 - i)) = 1。 -/
theorem rot_mul_rot : (1 / √2 * (1 + I) * (1 / √2 * (1 - I)) : ℂ) = 1 := by
  have h2 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have h0 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √2 ≠ 0)
  field_simp
  linear_combination -I_sq - h2

/-- (2) (イ)〜(カ) w₁ = (1/√2)(1 + i)(z - 2 - 2i)，w₂ = (1/√2)(1 - i)(z + 2 + 2i) のとき，
z = (1/√2)(1 - i)w₁ + (2 + 2i)，z = (1/√2)(1 + i)w₂ - (2 + 2i)。 -/
theorem part2 {z w₁ w₂ : ℂ} (hw₁ : w₁ = 1 / √2 * (1 + I) * (z - 2 - 2 * I))
    (hw₂ : w₂ = 1 / √2 * (1 - I) * (z + 2 + 2 * I)) :
    z = 1 / √2 * (1 - I) * w₁ + (2 + 2 * I) ∧ z = 1 / √2 * (1 + I) * w₂ - (2 + 2 * I) := by
  subst hw₁ hw₂
  constructor
  · linear_combination (-(z - 2 - 2 * I)) * rot_mul_rot
  · linear_combination (-(z + 2 + 2 * I)) * rot_mul_rot

/-- C₁ は，C を原点を中心として -π/4 だけ回転し，実軸方向に 2，虚軸方向に 2 だけ平行移動した曲線で，
楕円 (x - 2)² + (y - 2)²/4 = 1。 -/
theorem mem_C₁_iff (z : ℂ) : z ∈ C₁ ↔ (z.re - 2) ^ 2 + (z.im - 2) ^ 2 / 4 = 1 := by
  rw [C₁, Set.mem_ofPred_eq, g₁, f_rot_eq_zero_iff]
  simp

/-- C₂ は，C を原点を中心として π/4 だけ回転し，実軸方向に -2，虚軸方向に -2 だけ平行移動した曲線で，
楕円 (x + 2)²/4 + (y + 2)² = 1（直線 y = -x に関して C₁ と対称）。 -/
theorem mem_C₂_iff (z : ℂ) : z ∈ C₂ ↔ (z.re + 2) ^ 2 / 4 + (z.im + 2) ^ 2 = 1 := by
  have h : (1 / √2 * (1 - I) * (z + 2 + 2 * I) : ℂ) =
      1 / √2 * (1 + I) * (-I * (z + 2 + 2 * I)) := by
    linear_combination (1 / √2 * (z + 2 + 2 * I)) * I_sq
  have e : (-z.re + -2) ^ 2 = (z.re + 2) ^ 2 := by ring
  rw [C₂, Set.mem_ofPred_eq, g₂, h, f_rot_eq_zero_iff]
  simp [e, add_comm]

/-- 点 P を通り方向ベクトルが v の直線 ℓ 上の点は，P + tv（t は実数）と表せる（逆も成り立つ）。 -/
theorem mem_iff_of_direction {ℓ : AffineSubspace ℝ ℂ} {P v : ℂ} (hP : P ∈ ℓ)
    (hd : ℓ.direction = Submodule.span ℝ {v}) (z : ℂ) : z ∈ ℓ ↔ ∃ t : ℝ, z = P + t * v := by
  rw [← AffineSubspace.mk'_eq hP, AffineSubspace.mem_mk', hd, Submodule.mem_span_singleton,
    vsub_eq_sub]
  refine exists_congr fun t ↦ ?_
  rw [real_smul, eq_sub_iff_add_eq', eq_comm]

/-- 点 ci を通る傾き 1 の直線は y = x + c。 -/
theorem mem_line_slope_one_iff (c : ℝ) (z : ℂ) :
    z ∈ AffineSubspace.mk' (c * I : ℂ) (Submodule.span ℝ {1 + I}) ↔ z.im = z.re + c := by
  rw [mem_iff_of_direction (AffineSubspace.self_mem_mk' _ _) (AffineSubspace.direction_mk' _ _)]
  constructor
  · rintro ⟨t, rfl⟩
    simp [add_comm]
  · intro h
    exact ⟨z.re, by apply Complex.ext <;> simp [h, add_comm]⟩

/-- 傾き 1 の直線 y = x + 5s（s² = 1/5）は C₁，C₂ とそれぞれ1点 (2 - s, 2 + 4s)，(-2 - 4s, -2 + s) だけを
共有する。 -/
theorem isCommonTangent_slope_one {s : ℝ} (hs : 5 * s ^ 2 = 1) :
    IsCommonTangent (AffineSubspace.mk' ((5 * s : ℝ) * I : ℂ) (Submodule.span ℝ {1 + I}))
      ((2 - s : ℝ) + (2 + 4 * s : ℝ) * I) ((-2 - 4 * s : ℝ) + (-2 + s : ℝ) * I) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton fun h ↦ by simpa using congrArg Complex.re h
  · ext z
    rw [Set.mem_inter_iff, SetLike.mem_coe, mem_line_slope_one_iff, mem_C₁_iff,
      Set.mem_singleton_iff, Complex.ext_iff]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
      im_ofReal_mul, I_im, mul_one, zero_add]
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [h₁] at h₂
      have : (z.re - (2 - s)) ^ 2 = 0 := by linear_combination 4 / 5 * h₂ - 4 / 5 * hs
      have := pow_eq_zero_iff two_ne_zero |>.1 this
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]
      exact ⟨by ring, by linear_combination hs⟩
  · ext z
    rw [Set.mem_inter_iff, SetLike.mem_coe, mem_line_slope_one_iff, mem_C₂_iff,
      Set.mem_singleton_iff, Complex.ext_iff]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
      im_ofReal_mul, I_im, mul_one, zero_add]
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [h₁] at h₂
      have : (z.re - (-2 - 4 * s)) ^ 2 = 0 := by linear_combination 4 / 5 * h₂ - 4 / 5 * hs
      have := pow_eq_zero_iff two_ne_zero |>.1 this
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]
      exact ⟨by ring, by linear_combination hs⟩

/-- (3) の設定をみたす直線 ℓ₁，ℓ₂ と実数 a₁，…，a₄，b₁，…，b₄，c₁，c₂ が存在する。 -/
theorem exists_setting :
    ∃ ℓ₁ ℓ₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂, Setting ℓ₁ ℓ₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < √5 := by positivity
  have hs : 5 * (√5 / 5) ^ 2 = 1 := by linear_combination h5 / 5
  have hs' : 5 * (-(√5 / 5)) ^ 2 = 1 := by linear_combination h5 / 5
  -- ℓ₁：y = x + √5，ℓ₂：y = x - √5
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, isCommonTangent_slope_one hs,
    isCommonTangent_slope_one hs', ?_, ?_, AffineSubspace.self_mem_mk' _ _,
    AffineSubspace.self_mem_mk' _ _, by linarith⟩
  · rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
      AffineSubspace.direction_mk', AffineSubspace.direction_mk']
    have hne (c : ℝ) : AffineSubspace.mk' (c * I : ℂ) (Submodule.span ℝ {1 + I}) ≠ ⊥ :=
      (AffineSubspace.nonempty_iff_ne_bot _).1 (AffineSubspace.mk'_nonempty _ _)
    exact ⟨rfl, iff_of_false (hne _) (hne _)⟩
  · intro h
    have := (mem_line_slope_one_iff _ _).1
      (h ▸ AffineSubspace.self_mem_mk' ((5 * (√5 / 5) : ℝ) * I : ℂ) (Submodule.span ℝ {1 + I}))
    simp at this
    linarith

/-- 楕円 A(x - x₀)² + B(y - y₀)² = 1 の，点 (a, b) における接線の方向ベクトル v は
A(a - x₀)(v の実部) + B(b - y₀)(v の虚部) = 0 を満たす（接線の方程式
A(a - x₀)(x - x₀) + B(b - y₀)(y - y₀) = 1 の方向）。 -/
theorem tangent_direction {S : Set ℂ} {A B x₀ y₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hS : ∀ z : ℂ, z ∈ S ↔ A * (z.re - x₀) ^ 2 + B * (z.im - y₀) ^ 2 = 1)
    {ℓ : AffineSubspace ℝ ℂ} {v : ℂ} (hv : v ≠ 0) (hd : ℓ.direction = Submodule.span ℝ {v})
    {a b : ℝ} (h : (ℓ : Set ℂ) ∩ S = {(a + b * I : ℂ)}) :
    A * (a - x₀) ^ 2 + B * (b - y₀) ^ 2 = 1 ∧
      A * (a - x₀) * v.re + B * (b - y₀) * v.im = 0 := by
  obtain ⟨hPℓ, hPS⟩ : (a + b * I : ℂ) ∈ (ℓ : Set ℂ) ∩ S := h ▸ rfl
  have hP := (hS _).1 hPS
  simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
    im_ofReal_mul, I_im, mul_one, zero_add] at hP
  refine ⟨hP, ?_⟩
  have hD : 0 < A * v.re ^ 2 + B * v.im ^ 2 := by
    rcases (sq_nonneg v.re).eq_or_lt' with h₁ | h₁
    · rcases (sq_nonneg v.im).eq_or_lt' with h₂ | h₂
      · exact absurd (Complex.ext (pow_eq_zero_iff two_ne_zero |>.1 h₁)
          (pow_eq_zero_iff two_ne_zero |>.1 h₂)) hv
      · positivity
    · positivity
  -- 直線上の点 P + tv が楕円上にある条件は t(Dt + 2K) = 0 なので，t = -2K/D でも共有点になる
  set K := A * (a - x₀) * v.re + B * (b - y₀) * v.im with hK
  set t : ℝ := -(2 * K) / (A * v.re ^ 2 + B * v.im ^ 2) with ht
  have htD : t * (A * v.re ^ 2 + B * v.im ^ 2) = -(2 * K) := div_mul_cancel₀ _ hD.ne'
  have hQ : (a + b * I + t * v : ℂ) ∈ (ℓ : Set ℂ) ∩ S := by
    refine ⟨(mem_iff_of_direction hPℓ hd _).2 ⟨t, rfl⟩, (hS _).2 ?_⟩
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
      im_ofReal_mul, I_im, mul_one, zero_add]
    linear_combination hP + t * htD + 2 * t * hK
  rw [h, Set.mem_singleton_iff, add_eq_left, mul_eq_zero, or_iff_left hv, ofReal_eq_zero] at hQ
  rw [hQ, zero_mul] at htD
  linarith

/-- 楕円 A(x - x₀)² + B(y - y₀)² = 1 に接する，平行な相異なる2直線の接点は，中心 (x₀, y₀) に関して
対称（同じ方向の接線の接点は，中心に関して対称な2点しかない）。 -/
theorem contact_symm {S : Set ℂ} {A B x₀ y₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hS : ∀ z : ℂ, z ∈ S ↔ A * (z.re - x₀) ^ 2 + B * (z.im - y₀) ^ 2 = 1)
    {ℓ ℓ' : AffineSubspace ℝ ℂ} (hne : ℓ ≠ ℓ') {v : ℂ} (hv : v ≠ 0)
    (hd : ℓ.direction = Submodule.span ℝ {v}) (hd' : ℓ'.direction = Submodule.span ℝ {v})
    {a b a' b' : ℝ} (h : (ℓ : Set ℂ) ∩ S = {(a + b * I : ℂ)})
    (h' : (ℓ' : Set ℂ) ∩ S = {(a' + b' * I : ℂ)}) : a + a' = 2 * x₀ ∧ b + b' = 2 * y₀ := by
  obtain ⟨hP, hv₁⟩ := tangent_direction hA hB hS hv hd h
  obtain ⟨hP', hv₂⟩ := tangent_direction hA hB hS hv hd' h'
  -- 2つの接点の，中心からの位置ベクトルは平行
  have hpar : (a - x₀) * (b' - y₀) - (a' - x₀) * (b - y₀) = 0 := by
    by_contra hne'
    have h₁ : A * B * ((a - x₀) * (b' - y₀) - (a' - x₀) * (b - y₀)) * v.re = 0 := by
      linear_combination B * (b' - y₀) * hv₁ - B * (b - y₀) * hv₂
    have h₂ : A * B * ((a - x₀) * (b' - y₀) - (a' - x₀) * (b - y₀)) * v.im = 0 := by
      linear_combination A * (a - x₀) * hv₂ - A * (a' - x₀) * hv₁
    have hc : A * B * ((a - x₀) * (b' - y₀) - (a' - x₀) * (b - y₀)) ≠ 0 := by positivity
    exact hv (Complex.ext ((mul_eq_zero.1 h₁).resolve_left hc)
      ((mul_eq_zero.1 h₂).resolve_left hc))
  have hsq : (A * (a - x₀) * (a' - x₀) + B * (b - y₀) * (b' - y₀)) ^ 2 = 1 ^ 2 := by
    linear_combination hP * (A * (a' - x₀) ^ 2 + B * (b' - y₀) ^ 2) + hP' -
      A * B * ((a - x₀) * (b' - y₀) - (a' - x₀) * (b - y₀)) * hpar
  have key {s t : ℝ} (h : A * s ^ 2 + B * t ^ 2 = 0) : s = 0 ∧ t = 0 := by
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h₁).resolve_left hA.ne'),
      pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h₂).resolve_left hB.ne')⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hm | hm
  · -- 接点が一致すると，ℓ と ℓ' は同じ点を通る平行な直線なので一致する
    have h₀ : A * (a - a') ^ 2 + B * (b - b') ^ 2 = 0 := by linear_combination hP + hP' - 2 * hm
    obtain ⟨ha, hb⟩ := key h₀
    obtain ⟨hPℓ, -⟩ : (a + b * I : ℂ) ∈ (ℓ : Set ℂ) ∩ S := h ▸ rfl
    obtain ⟨hPℓ', -⟩ : (a' + b' * I : ℂ) ∈ (ℓ' : Set ℂ) ∩ S := h' ▸ rfl
    rw [← sub_eq_zero.1 ha, ← sub_eq_zero.1 hb] at hPℓ'
    exact absurd (AffineSubspace.ext_of_direction_eq (hd.trans hd'.symm) ⟨_, hPℓ, hPℓ'⟩) hne
  · have h₀ : A * (a + a' - 2 * x₀) ^ 2 + B * (b + b' - 2 * y₀) ^ 2 = 0 := by
      linear_combination hP + hP' + 2 * hm
    obtain ⟨ha, hb⟩ := key h₀
    exact ⟨by linarith, by linarith⟩

/-- `mem_C₁_iff` を A(x - x₀)² + B(y - y₀)² = 1 の形に書いたもの。 -/
theorem mem_C₁_iff' (z : ℂ) : z ∈ C₁ ↔ 1 * (z.re - 2) ^ 2 + 1 / 4 * (z.im - 2) ^ 2 = 1 := by
  rw [mem_C₁_iff, one_mul, one_div_mul_eq_div]

/-- `mem_C₂_iff` を A(x - x₀)² + B(y - y₀)² = 1 の形に書いたもの。 -/
theorem mem_C₂_iff' (z : ℂ) : z ∈ C₂ ↔ 1 / 4 * (z.re - -2) ^ 2 + 1 * (z.im - -2) ^ 2 = 1 := by
  rw [mem_C₂_iff, one_mul, one_div_mul_eq_div, sub_neg_eq_add, sub_neg_eq_add]

/-- C₁ と C₂ の両方に接する，平行な相異なる2直線 ℓ₁，ℓ₂ の傾きは 1：P₁P₃ の中点は C₁ の中心 (2, 2)，
P₂P₄ の中点は C₂ の中心 (-2, -2) なので，P₁P₂→ + P₃P₄→ = (-8, -8) が ℓ₁，ℓ₂ に平行になる。 -/
theorem direction_eq {ℓ₁ ℓ₂ : AffineSubspace ℝ ℂ} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (h₁ : IsCommonTangent ℓ₁ (a₁ + b₁ * I) (a₂ + b₂ * I))
    (h₂ : IsCommonTangent ℓ₂ (a₃ + b₃ * I) (a₄ + b₄ * I)) (hpar : ℓ₁ ∥ ℓ₂) (hne : ℓ₁ ≠ ℓ₂) :
    ℓ₁.direction = Submodule.span ℝ {1 + I} ∧ ℓ₂.direction = Submodule.span ℝ {1 + I} := by
  obtain ⟨hf, hP₁, hP₂⟩ := h₁
  obtain ⟨hf', hP₃, hP₄⟩ := h₂
  obtain ⟨⟨v, hvℓ⟩, hv0, -⟩ := finrank_eq_one_iff'.1 hf
  have hv : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hspan {w : ℂ} (hw : w ≠ 0) (hwℓ : w ∈ ℓ₁.direction) :
      ℓ₁.direction = Submodule.span ℝ {w} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.2 hwℓ)
      ((finrank_span_singleton hw).trans hf.symm)).symm
  have hd := hspan hv hvℓ
  have hd' := hpar.direction_eq ▸ hd
  obtain ⟨ha, hb⟩ := contact_symm one_pos (by norm_num) mem_C₁_iff' hne hv hd hd' hP₁ hP₃
  obtain ⟨ha', hb'⟩ := contact_symm (by norm_num) one_pos mem_C₂_iff' hne hv hd hd' hP₂ hP₄
  have mem {ℓ : AffineSubspace ℝ ℂ} {S : Set ℂ} {P : ℂ} (h : (ℓ : Set ℂ) ∩ S = {P}) : P ∈ ℓ :=
    (h ▸ Set.mem_singleton P : P ∈ (ℓ : Set ℂ) ∩ S).1
  have h12 := AffineSubspace.vsub_mem_direction (mem hP₁) (mem hP₂)
  have h34 := AffineSubspace.vsub_mem_direction (mem hP₃) (mem hP₄)
  rw [← hpar.direction_eq] at h34
  have h8 : (1 + I : ℂ) ∈ ℓ₁.direction := by
    have := ℓ₁.direction.smul_mem (1 / 8 : ℝ) (add_mem h12 h34)
    convert this using 1
    rw [vsub_eq_sub, vsub_eq_sub]
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith
  have h1I : (1 + I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  exact ⟨hspan h1I h8, hpar.direction_eq ▸ hspan h1I h8⟩

/-- 点 ci を通る傾き 1 の直線 ℓ が C₁ と (a, b) で，C₂ と (a', b') で接するとき，接点における接線の傾きが
1 であることから，a = 2 - c/5，b = 2 + 4c/5，a' = -2 - 4c/5，b' = -2 + c/5，c² = 5。 -/
theorem contact_of_slope_one {ℓ : AffineSubspace ℝ ℂ} {a b a' b' c : ℝ}
    (h : IsCommonTangent ℓ (a + b * I) (a' + b' * I))
    (hd : ℓ.direction = Submodule.span ℝ {1 + I}) (hc : (c * I : ℂ) ∈ ℓ) :
    a = 2 - c / 5 ∧ b = 2 + 4 * (c / 5) ∧ a' = -2 - 4 * (c / 5) ∧ b' = -2 + c / 5 ∧
      c ^ 2 = 5 := by
  obtain ⟨-, hP, hQ⟩ := h
  have h1I : (1 + I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  obtain ⟨hP₁, hP₂⟩ := tangent_direction one_pos (by norm_num) mem_C₁_iff' h1I hd hP
  obtain ⟨-, hQ₂⟩ := tangent_direction (by norm_num) one_pos mem_C₂_iff' h1I hd hQ
  obtain ⟨hPℓ, -⟩ : (a + b * I : ℂ) ∈ (ℓ : Set ℂ) ∩ C₁ := hP ▸ rfl
  obtain ⟨hQℓ, -⟩ : (a' + b' * I : ℂ) ∈ (ℓ : Set ℂ) ∩ C₂ := hQ ▸ rfl
  rw [← AffineSubspace.mk'_eq hc, hd, SetLike.mem_coe, mem_line_slope_one_iff] at hPℓ hQℓ
  simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
    im_ofReal_mul, I_im, mul_one, zero_add, one_re, one_im] at hPℓ hQℓ hP₂ hQ₂
  have ha : a = 2 - c / 5 := by linarith
  refine ⟨ha, by linarith, by linarith, by linarith, ?_⟩
  rw [hPℓ, ha] at hP₁
  linear_combination 5 * hP₁

/-- c₁² = c₂² = 5 と c₁ > c₂ から c₁ = √5，c₂ = -√5 となり，接点の座標が定まる。 -/
theorem contact_points {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ : ℝ}
    (h₁ : a₁ = 2 - c₁ / 5 ∧ b₁ = 2 + 4 * (c₁ / 5) ∧ a₂ = -2 - 4 * (c₁ / 5) ∧ b₂ = -2 + c₁ / 5 ∧
      c₁ ^ 2 = 5)
    (h₂ : a₃ = 2 - c₂ / 5 ∧ b₃ = 2 + 4 * (c₂ / 5) ∧ a₄ = -2 - 4 * (c₂ / 5) ∧ b₄ = -2 + c₂ / 5 ∧
      c₂ ^ 2 = 5) (hc : c₁ > c₂) :
    (a₁, b₁) = (2 - 1 / √5, 2 + 4 / √5) ∧ (a₂, b₂) = (-2 - 4 / √5, -2 + 1 / √5) ∧
      (a₃, b₃) = (2 + 1 / √5, 2 - 4 / √5) ∧ (a₄, b₄) = (-2 + 4 / √5, -2 - 1 / √5) := by
  obtain ⟨ha₁, hb₁, ha₂, hb₂, hc₁⟩ := h₁
  obtain ⟨ha₃, hb₃, ha₄, hb₄, hc₂⟩ := h₂
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < √5 := by positivity
  have hcc : c₁ = √5 ∧ c₂ = -√5 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc₁.trans h5.symm) with e₁ | e₁ <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc₂.trans h5.symm) with e₂ | e₂ <;>
      first | exact ⟨e₁, e₂⟩ | (exfalso; linarith)
  have hs : √5 / 5 = 1 / √5 := by
    rw [div_eq_div_iff (by norm_num) h5p.ne']
    linear_combination h5
  have hs4 : 4 / √5 = 4 * (√5 / 5) := by rw [hs, mul_one_div]
  rw [hs4, ← hs]
  rw [hcc.1] at ha₁ hb₁ ha₂ hb₂
  rw [hcc.2] at ha₃ hb₃ ha₄ hb₄
  refine ⟨Prod.ext ha₁ hb₁, Prod.ext ha₂ hb₂, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> linarith

/-- (3) (キ)〜(ツ) (a₁, b₁) = (2 - 1/√5, 2 + 4/√5)，(a₂, b₂) = (-2 - 4/√5, -2 + 1/√5)，
(a₃, b₃) = (2 + 1/√5, 2 - 4/√5)，(a₄, b₄) = (-2 + 4/√5, -2 - 1/√5)。 -/
theorem part3 {ℓ₁ ℓ₂ : AffineSubspace ℝ ℂ} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ : ℝ}
    (h : Setting ℓ₁ ℓ₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂) :
    (a₁, b₁) = (2 - 1 / √5, 2 + 4 / √5) ∧ (a₂, b₂) = (-2 - 4 / √5, -2 + 1 / √5) ∧
      (a₃, b₃) = (2 + 1 / √5, 2 - 4 / √5) ∧ (a₄, b₄) = (-2 + 4 / √5, -2 - 1 / √5) := by
  obtain ⟨h₁, h₂, hpar, hne, hc₁, hc₂, hc⟩ := h
  obtain ⟨hd₁, hd₂⟩ := direction_eq h₁ h₂ hpar hne
  exact contact_points (contact_of_slope_one h₁ hd₁ hc₁) (contact_of_slope_one h₂ hd₂ hc₂) hc

/-- 台形 P₁P₂P₄P₃（座標平面で考える）：ℓ₁：y = x + √5 と ℓ₂：y = x - √5 の間で，直線 P₁P₃：
4(x - 2) + (y - 2) = 0 と直線 P₂P₄：(x + 2) + 4(y + 2) = 0 にはさまれた部分。 -/
def trapezoid : Set (ℝ × ℝ) :=
  {p | p.1 - p.2 ∈ Set.Icc (-√5) √5 ∧ 4 * (p.1 - 2) + (p.2 - 2) ≤ 0 ∧
    0 ≤ (p.1 + 2) + 4 * (p.2 + 2)}

/-- C₁ で囲まれた部分を直線 P₁P₃ で切った，台形の外側の半分。 -/
def half₁ : Set (ℝ × ℝ) :=
  {p | (p.1 - 2) ^ 2 + (p.2 - 2) ^ 2 / 4 ≤ 1 ∧ 0 ≤ 4 * (p.1 - 2) + (p.2 - 2)}

/-- C₂ で囲まれた部分を直線 P₂P₄ で切った，台形の外側の半分。 -/
def half₂ : Set (ℝ × ℝ) :=
  {p | (p.1 + 2) ^ 2 / 4 + (p.2 + 2) ^ 2 ≤ 1 ∧ (p.1 + 2) + 4 * (p.2 + 2) ≤ 0}

/-- C₁ で囲まれた部分を，ℓ₁，ℓ₂ に沿って左下にどこまでも動かしたときに通過する部分。 -/
def strip : Set (ℝ × ℝ) :=
  {p | ∃ t, 0 ≤ t ∧ (p.1 + t - 2) ^ 2 + (p.2 + t - 2) ^ 2 / 4 ≤ 1}

/-- C₁ で囲まれた部分を左下に動かした部分は凸（z₁ と z₂ を結ぶ線分がこの部分に含まれることに使う）。 -/
theorem convex_strip : Convex ℝ strip := by
  rintro p ⟨t, ht, hp⟩ q ⟨s, hs, hq⟩ a b ha hb hab
  refine ⟨a * t + b * s, by positivity, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  have h₁ : 0 ≤ a * (1 - a) * ((p.1 + t - 2) - (q.1 + s - 2)) ^ 2 := by positivity
  have h₂ : 0 ≤ a * (1 - a) * ((p.2 + t - 2) - (q.2 + s - 2)) ^ 2 := by positivity
  linear_combination a * hp + (1 - a) * hq + h₁ + h₂ / 4

/-- C₁ で囲まれた部分を左下に動かした部分は，ℓ₁ と ℓ₂ の間のうち，直線 P₁P₃ より左下の部分と，C₁ で
囲まれた部分を合わせたもの。 -/
theorem mem_strip_iff (p : ℝ × ℝ) : p ∈ strip ↔ (p.1 - p.2) ^ 2 ≤ 5 ∧
    (4 * (p.1 - 2) + (p.2 - 2) ≤ 0 ∨ (p.1 - 2) ^ 2 + (p.2 - 2) ^ 2 / 4 ≤ 1) := by
  constructor
  · rintro ⟨t, ht, h⟩
    -- u = x + t - 2，v = y + t - 2 とおくと (4u + v)² + 4(u - v)² = 20(u² + v²/4)
    have hd : (4 * (p.1 + t - 2) + (p.2 + t - 2)) ^ 2 + 4 * (p.1 - p.2) ^ 2 ≤ 20 := by
      linear_combination 20 * h
    refine ⟨by linarith [sq_nonneg (4 * (p.1 + t - 2) + (p.2 + t - 2))], ?_⟩
    refine (le_total (4 * (p.1 - 2) + (p.2 - 2)) 0).imp_right fun h₀ ↦ ?_
    have : (4 * (p.1 - 2) + (p.2 - 2)) ^ 2 ≤ (4 * (p.1 + t - 2) + (p.2 + t - 2)) ^ 2 :=
      pow_le_pow_left₀ h₀ (by linarith) 2
    linear_combination (this + hd) / 20
  · rintro ⟨hd, h | h⟩
    · -- 直線 P₁P₃ 上まで動かす
      exact ⟨-(4 * (p.1 - 2) + (p.2 - 2)) / 5, by linarith, by linear_combination hd / 5⟩
    · exact ⟨0, le_rfl, by simpa using h⟩

/-- C₁ で囲まれた部分を左下に動かした部分の点から，ℓ₁，ℓ₂ に平行に右上へ進むと C₁ 上の点に着く。 -/
theorem exists_C₁_of_mem_strip {p : ℝ × ℝ} (h : p ∈ strip) :
    ∃ t, 0 ≤ t ∧ (p.1 + t - 2) ^ 2 + (p.2 + t - 2) ^ 2 / 4 = 1 := by
  obtain ⟨t, ht, h⟩ := h
  have hd : (4 * (p.1 + t - 2) + (p.2 + t - 2)) ^ 2 ≤ 20 - 4 * (p.1 - p.2) ^ 2 := by
    linear_combination 20 * h
  have h₀ : 0 ≤ 20 - 4 * (p.1 - p.2) ^ 2 := (sq_nonneg _).trans hd
  have hs := Real.sq_sqrt h₀
  refine ⟨(√(20 - 4 * (p.1 - p.2) ^ 2) - (4 * (p.1 - 2) + (p.2 - 2))) / 5, ?_, ?_⟩
  · linarith [Real.le_sqrt_of_sq_le hd]
  · linear_combination hs / 20

/-- C₁，C₂ の点はどちらも，C₁ で囲まれた部分を左下に動かした部分にある。 -/
theorem mem_strip_of_mem {p : ℝ × ℝ} (h : (p.1 - 2) ^ 2 + (p.2 - 2) ^ 2 / 4 = 1 ∨
    (p.1 + 2) ^ 2 / 4 + (p.2 + 2) ^ 2 = 1) : p ∈ strip := by
  rcases h with h | h
  · exact ⟨0, le_rfl, by simpa using h.le⟩
  · refine (mem_strip_iff p).2 ⟨?_, Or.inl ?_⟩
    · linear_combination 5 * h + sq_nonneg ((p.1 + 2) / 2 + 2 * (p.2 + 2))
    · nlinarith [sq_nonneg (p.1 + 2 - 2), sq_nonneg (p.2 + 2 - 1)]

/-- z₁ と z₂ を結ぶ線分上の点全体は，C₁ で囲まれた部分を左下に動かした部分と，それを直線 y = -x に
関して対称移動したもの（C₂ で囲まれた部分を右上に動かした部分）の共通部分。 -/
theorem mem_swept_iff (p : ℝ × ℝ) :
    (p.1 + p.2 * I : ℂ) ∈ swept ↔ p ∈ strip ∧ (-p.2, -p.1) ∈ strip := by
  constructor
  · rintro ⟨z₁, hz₁, z₂, hz₂, a, b, ha, hb, hab, h⟩
    rw [mem_C₁_iff] at hz₁
    rw [mem_C₂_iff] at hz₂
    have h₁ : a * z₁.re + b * z₂.re = p.1 := by simpa using congrArg Complex.re h
    have h₂ : a * z₁.im + b * z₂.im = p.2 := by simpa using congrArg Complex.im h
    constructor
    · convert convex_strip (mem_strip_of_mem (p := (z₁.re, z₁.im)) (Or.inl hz₁))
        (mem_strip_of_mem (p := (z₂.re, z₂.im)) (Or.inr hz₂)) ha hb hab using 1
      exact Prod.ext h₁.symm h₂.symm
    · convert convex_strip
        (mem_strip_of_mem (p := (-z₁.im, -z₁.re)) (Or.inr (by linear_combination hz₁)))
        (mem_strip_of_mem (p := (-z₂.im, -z₂.re)) (Or.inl (by linear_combination hz₂)))
        ha hb hab using 1
      refine Prod.ext ?_ ?_ <;> simp <;> linarith
  · rintro ⟨h₁, h₂⟩
    obtain ⟨t, ht, h₁⟩ := exists_C₁_of_mem_strip h₁
    obtain ⟨s, hs, h₂⟩ := exists_C₁_of_mem_strip h₂
    refine ⟨p.1 + p.2 * I + t • (1 + I), ?_, p.1 + p.2 * I - s • (1 + I), ?_, ?_⟩
    · rw [mem_C₁_iff]
      simpa using h₁
    · rw [mem_C₂_iff]
      simp
      linear_combination h₂
    · have e₁ : (p.1 + p.2 * I - (p.1 + p.2 * I + t • (1 + I)) : ℂ) = t • -(1 + I) := by
        rw [smul_neg]; ring
      have e₂ : (p.1 + p.2 * I - s • (1 + I) - (p.1 + p.2 * I) : ℂ) = s • -(1 + I) := by
        rw [smul_neg]; ring
      rw [mem_segment_iff_sameRay, e₁, e₂]
      exact (SameRay.sameRay_nonneg_smul_left _ ht).nonneg_smul_right hs

/-- z₁ と z₂ を結ぶ線分上の点全体がなす領域は，台形 P₁P₂P₄P₃ と，C₁，C₂ で囲まれた部分の半分ずつを
合わせたもの。 -/
theorem preimage_swept :
    (fun p : ℝ × ℝ ↦ (p.1 + p.2 * I : ℂ)) ⁻¹' swept = trapezoid ∪ half₁ ∪ half₂ := by
  ext p
  have hT : p ∈ trapezoid ↔ (p.1 - p.2) ^ 2 ≤ 5 ∧ 4 * (p.1 - 2) + (p.2 - 2) ≤ 0 ∧
      0 ≤ (p.1 + 2) + 4 * (p.2 + 2) :=
    and_congr_left' (Real.sq_le (by norm_num)).symm
  rw [Set.mem_preimage, mem_swept_iff, mem_strip_iff, mem_strip_iff, Set.mem_union, Set.mem_union,
    hT, half₁, half₂, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  dsimp only
  constructor
  · rintro ⟨⟨hd, h₁⟩, -, h₂⟩
    rcases le_total (4 * (p.1 - 2) + (p.2 - 2)) 0 with h | h
    · rcases le_total 0 ((p.1 + 2) + 4 * (p.2 + 2)) with h' | h'
      · exact Or.inl (Or.inl ⟨hd, h, h'⟩)
      · refine Or.inr ⟨?_, h'⟩
        rcases h₂ with h₂ | h₂
        · -- 直線 P₂P₄ 上の，ℓ₁ と ℓ₂ の間の点は C₂ で囲まれた部分にある
          have h₀ : (p.1 + 2) + 4 * (p.2 + 2) = 0 := by linarith
          linear_combination hd / 5 + ((p.1 + 2) + 4 * (p.2 + 2)) / 20 * h₀
        · linear_combination h₂
    · refine Or.inl (Or.inr ⟨?_, h⟩)
      rcases h₁ with h₁ | h₁
      · have h₀ : 4 * (p.1 - 2) + (p.2 - 2) = 0 := by linarith
        linear_combination hd / 5 + (4 * (p.1 - 2) + (p.2 - 2)) / 20 * h₀
      · exact h₁
  · rintro ((⟨hd, h₁, h₂⟩ | ⟨h, h'⟩) | ⟨h, h'⟩)
    · exact ⟨⟨hd, Or.inl h₁⟩, by linear_combination hd, Or.inl (by linarith)⟩
    · have hd : (p.1 - p.2) ^ 2 ≤ 5 := by
        linear_combination 5 * h + sq_nonneg (4 * (p.1 - 2) + (p.2 - 2)) / 4
      refine ⟨⟨hd, Or.inr h⟩, by linear_combination hd, Or.inl ?_⟩
      nlinarith [sq_nonneg (p.1 - 2 + 1), sq_nonneg (p.2 - 2 + 2)]
    · have hd : (p.1 - p.2) ^ 2 ≤ 5 := by
        linear_combination 5 * h + sq_nonneg ((p.1 + 2) + 4 * (p.2 + 2)) / 4
      refine ⟨⟨hd, Or.inl ?_⟩, by linear_combination hd, Or.inr (by linear_combination h)⟩
      nlinarith [sq_nonneg (p.1 + 2 - 2), sq_nonneg (p.2 + 2 - 1)]

/-- 傾き 1 の直線に沿った座標での面積：d = x - y，s = x + y とおくと，α ≤ d ≤ β，u(d) ≤ s ≤ v(d) の
表す図形の面積は (1/2)∫_α^β (v(d) - u(d)) dd（座標 (d, s) では面積が 2 倍になる）。 -/
theorem volume_diagonal {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {α β : ℝ}
    (hαβ : α ≤ β) (huv : ∀ d ∈ Set.Icc α β, u d ≤ v d) :
    (volume {p : ℝ × ℝ | p.1 - p.2 ∈ Set.Icc α β ∧
      p.1 + p.2 ∈ Set.Icc (u (p.1 - p.2)) (v (p.1 - p.2))}).toReal =
      1 / 2 * ∫ d in α..β, (v d - u d) := by
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).prod
      (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) with hL
  have hdet : LinearMap.det L = 2 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL]
    norm_num
  have hset : {p : ℝ × ℝ | p.1 - p.2 ∈ Set.Icc α β ∧
      p.1 + p.2 ∈ Set.Icc (u (p.1 - p.2)) (v (p.1 - p.2))} =
      L ⁻¹' {q | q.1 ∈ Set.Icc α β ∧ q.2 ∈ Set.Icc (u q.1) (v q.1)} := rfl
  rw [hset, Measure.addHaar_preimage_linearMap _ (by rw [hdet]; norm_num), hdet,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    NyushiMath.area_between hαβ hu.integrableOn_Icc hv.integrableOn_Icc huv,
    abs_of_pos (by norm_num), one_div]

/-- 台形 P₁P₂P₄P₃ の面積は 8√5：2直線 ℓ₁，ℓ₂ の距離は √10，(P₁P₂ + P₃P₄)/2 は P₁P₃ の中点 (2, 2) と
P₂P₄ の中点 (-2, -2) の距離 4√2（ここでは d = x - y，s = x + y とおき，-√5 ≤ d ≤ √5，
-4 + 3d/5 ≤ s ≤ 4 - 3d/5 の表す図形として計算する）。 -/
theorem volume_trapezoid : (volume trapezoid).toReal = 8 * √5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hset : trapezoid = {p | p.1 - p.2 ∈ Set.Icc (-√5) √5 ∧
      p.1 + p.2 ∈ Set.Icc (-4 + 3 / 5 * (p.1 - p.2)) (4 - 3 / 5 * (p.1 - p.2))} := by
    ext p
    refine and_congr_right fun _ ↦ ?_
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hint : ∫ d in -√5..√5, (4 - 3 / 5 * d - (-4 + 3 / 5 * d)) = 16 * √5 := by
    have : (fun d : ℝ ↦ 4 - 3 / 5 * d - (-4 + 3 / 5 * d)) = fun d ↦ 8 - 6 / 5 * d := by
      funext d; ring
    rw [this, intervalIntegral.integral_sub (by simp)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    ring
  rw [hset, volume_diagonal (u := fun d ↦ -4 + 3 / 5 * d) (v := fun d ↦ 4 - 3 / 5 * d) (by fun_prop)
    (by fun_prop) (neg_le_self h0) fun d hd ↦ by nlinarith [hd.2], hint]
  ring

/-- 台形と2つの半楕円は有界な閉集合。 -/
theorem isCompact_parts : IsCompact trapezoid ∧ IsCompact half₁ ∧ IsCompact half₂ := by
  have h5 : √5 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hbox : IsCompact (Set.Icc ((-10, -10) : ℝ × ℝ) (10, 10)) := isCompact_Icc
  refine ⟨hbox.of_isClosed_subset ?_ ?_, hbox.of_isClosed_subset ?_ ?_,
    hbox.of_isClosed_subset ?_ ?_⟩
  · refine (isClosed_Icc.preimage (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 - p.2)).and
      ((isClosed_le ?_ ?_).and (isClosed_le ?_ ?_)) <;> fun_prop
  · rintro p ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith
  · refine (isClosed_le ?_ ?_).and (isClosed_le ?_ ?_) <;> fun_prop
  · rintro p ⟨h, -⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;>
      nlinarith [sq_nonneg (p.1 - 2), sq_nonneg (p.2 - 2)]
  · refine (isClosed_le ?_ ?_).and (isClosed_le ?_ ?_) <;> fun_prop
  · rintro p ⟨h, -⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;>
      nlinarith [sq_nonneg (p.1 + 2), sq_nonneg (p.2 + 2)]

/-- 点対称な図形を，対称の中心を通る直線で切った半分の面積は，もとの図形の面積の半分：図形 S（null 可測）
が点 c に関する対称移動 p ↦ 2c - p で S に移るとき，S の面積は S のうち f(p) ≥ f(c) の部分の面積の
2倍（f は 0 でない1次式）。 -/
theorem volume_eq_two_mul_of_symm_point {S : Set (ℝ × ℝ)} {c : ℝ × ℝ}
    (hS : ∀ p ∈ S, c + c - p ∈ S) (hm : NullMeasurableSet S) {f : ℝ × ℝ →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    volume S = 2 * volume (S ∩ {p | f c ≤ f p}) := by
  set σ : ℝ × ℝ → ℝ × ℝ := fun p ↦ c + c - p
  have hσ : MeasurePreserving σ := Measure.measurePreserving_sub_left volume (c + c)
  have hfc : Continuous f := f.continuous_of_finiteDimensional
  have hH : NullMeasurableSet (S ∩ {p | f c ≤ f p}) :=
    hm.inter (measurableSet_le measurable_const hfc.measurable).nullMeasurableSet
  have hfσ (p : ℝ × ℝ) : f (σ p) = 2 * f c - f p := by simp only [σ, map_sub, map_add]; ring
  have hunion : S = (S ∩ {p | f c ≤ f p}) ∪ σ ⁻¹' (S ∩ {p | f c ≤ f p}) := by
    ext p
    constructor
    · intro hp
      rcases le_total (f c) (f p) with h | h
      · exact Or.inl ⟨hp, h⟩
      · refine Or.inr ⟨hS p hp, ?_⟩
        rw [Set.mem_ofPred_eq, hfσ]
        linarith
    · rintro (h | h)
      · exact h.1
      · simpa [σ] using hS _ h.1
  have hdisj : AEDisjoint volume (S ∩ {p | f c ≤ f p}) (σ ⁻¹' (S ∩ {p | f c ≤ f p})) := by
    refine measure_mono_null (fun p hp ↦ ?_)
      (NyushiMath.addHaar_setOf_linear_eq volume hf (f c))
    have h₁ : f c ≤ f p := hp.1.2
    have h₂ : f c ≤ f (σ p) := hp.2.2
    rw [hfσ] at h₂
    exact le_antisymm (by linarith) h₁
  calc volume S = volume ((S ∩ {p | f c ≤ f p}) ∪ σ ⁻¹' (S ∩ {p | f c ≤ f p})) :=
        congrArg volume hunion
    _ = _ := by
      rw [measure_union₀ (hH.preimage hσ.quasiMeasurePreserving) hdisj, hσ.measure_preimage hH,
        two_mul]

/-- C₁ で囲まれた部分の，直線 P₁P₃（中心 (2, 2) を通る）で切った半分の面積は π。 -/
theorem volume_half₁ : (volume half₁).toReal = π := by
  set S : Set (ℝ × ℝ) := {p | (p.1 - 2) ^ 2 / 1 ^ 2 + (p.2 - 2) ^ 2 / 2 ^ 2 ≤ 1} with hS
  set f : ℝ × ℝ →ₗ[ℝ] ℝ := 4 • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ with hf
  have hfp (p : ℝ × ℝ) : f p = 4 * p.1 + p.2 := by simp [hf]
  have hf0 : f ≠ 0 := fun h ↦ by simpa [hfp] using LinearMap.congr_fun h (0, 1)
  have hSm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  have hhalf : half₁ = S ∩ {p | f (2, 2) ≤ f p} := by
    ext p
    simp only [half₁, hS, hfp, Set.mem_ofPred_eq, Set.mem_inter_iff]
    norm_num
    intro _
    constructor <;> intro h <;> linarith
  have h := volume_eq_two_mul_of_symm_point (S := S) (c := (2, 2)) (fun p hp ↦ by
    simp only [hS, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add] at hp ⊢
    linear_combination hp) hSm.nullMeasurableSet hf0
  rw [volume_ellipse one_pos two_pos, ← hhalf] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h'
  linarith

/-- C₂ で囲まれた部分の，直線 P₂P₄ で切った半分の面積は π（直線 y = -x に関して C₁ の側と対称）。 -/
theorem volume_half₂ : (volume half₂).toReal = π := by
  have hσ : MeasurePreserving (fun p : ℝ × ℝ ↦ (-p.2, -p.1)) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    exact h.comp (Measure.measurePreserving_swap (μ := volume) (ν := volume))
  have hhalf : half₂ = (fun p : ℝ × ℝ ↦ (-p.2, -p.1)) ⁻¹' half₁ := by
    ext p
    simp only [half₁, half₂, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor <;> rintro ⟨h₁, h₂⟩ <;>
      exact ⟨by linear_combination h₁, by linear_combination h₂⟩
  rw [hhalf, hσ.measure_preimage isCompact_parts.2.1.measurableSet.nullMeasurableSet, volume_half₁]

/-- (4) (テ)(ト)(ナ) z₁ と z₂ を結ぶ線分上の点全体がなす領域の面積は 2π + 8√5。 -/
theorem part4 : (volume swept).toReal = 2 * π + 8 * √5 := by
  obtain ⟨hT, h₁, h₂⟩ := isCompact_parts
  rw [← volume_preimage_ofReal_add, preimage_swept,
    NyushiMath.volume_union_of_inter_subset_line (hT.union h₁) h₂ (Or.inl one_ne_zero)
      (a := 1) (b := 4) (-10) ?_,
    NyushiMath.volume_union_of_inter_subset_line hT h₁ (Or.inr one_ne_zero)
      (a := 4) (b := 1) 10 ?_, volume_trapezoid, volume_half₁, volume_half₂]
  · ring
  -- 台形と C₁ の側の半楕円は直線 P₁P₃ 上でだけ重なる
  · rintro p ⟨⟨-, h, -⟩, -, h'⟩
    rw [Set.mem_ofPred_eq]
    linarith
  -- C₂ の側の半楕円と，台形・C₁ の側の半楕円は直線 P₂P₄ 上でだけ重なる
  · rintro p ⟨⟨-, -, h⟩ | ⟨h, -⟩, h', h''⟩
    · rw [Set.mem_ofPred_eq]
      linarith
    · nlinarith [sq_nonneg (p.1 - 2 + 1), sq_nonneg (p.2 - 2 + 2)]

/-! ### (1) 別解：定積分

C の方程式を y について解き，C で囲まれた部分を2曲線の間の部分とみて定積分で面積を求める。 -/

namespace Alt.Integral

/-- C の方程式は，z = x + yi とおくと 5x² + 6xy + 5y² = 8，すなわち (5y + 3x)² = 40 - 16x²。 -/
theorem mem_C_iff (x y : ℝ) : (x + y * I : ℂ) ∈ C ↔ (5 * y + 3 * x) ^ 2 = 40 - 16 * x ^ 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : √2 ≠ 0 := by positivity
  have h : (x + y * I : ℂ) =
      1 / √2 * (1 + I) * (((x + y) / √2 : ℝ) + ((y - x) / √2 : ℝ) * I) := by
    have h2' : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast h2
    have h0' : (√2 : ℂ) ≠ 0 := by exact_mod_cast h0
    push_cast
    field_simp
    linear_combination (x + y * I : ℂ) * h2' - (y - x : ℂ) * I_sq
  rw [C, Set.mem_ofPred_eq, h, f_rot_eq_zero_iff]
  simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
    im_ofReal_mul, I_im, mul_one, zero_add, div_pow, h2]
  constructor <;> intro h
  · linear_combination 40 * h
  · linear_combination h / 40

/-- (1) 別解（定積分）：(ア) C で囲まれた部分の面積は 2π。 -/
theorem part1 : (volume region).toReal = 2 * π := by
  -- C は2曲線 y = (-3x ± 4√(5/2 - x²))/5（-√(5/2) ≤ x ≤ √(5/2)）を合わせたもの
  set r : ℝ := √(5 / 2) with hr
  have hr2 : r ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := by positivity
  have hx {x : ℝ} : x ∈ Set.Icc (-r) r ↔ 0 ≤ r ^ 2 - x ^ 2 := by
    rw [sub_nonneg, Set.mem_Icc, ← abs_le, sq_le_sq, abs_of_pos hr0]
  set w : ℝ → ℝ := fun x ↦ √(r ^ 2 - x ^ 2) with hw
  have hw0 (x : ℝ) : 0 ≤ w x := Real.sqrt_nonneg _
  have hw2 {x : ℝ} (h : x ∈ Set.Icc (-r) r) : w x ^ 2 = 5 / 2 - x ^ 2 := by
    rw [hw, Real.sq_sqrt (hx.1 h), hr2]
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm with he
  have hep : (e : ℝ × ℝ → ℂ) = fun p ↦ (p.1 + p.2 * I : ℂ) :=
    funext fun p ↦ Complex.equivRealProdCLM_symm_apply p
  have hC (q : ℝ × ℝ) : q ∈ e ⁻¹' C ↔ q.1 ∈ Set.Icc (-r) r ∧
      (q.2 = (-3 * q.1 - 4 * w q.1) / 5 ∨ q.2 = (-3 * q.1 + 4 * w q.1) / 5) := by
    rw [Set.mem_preimage, hep, mem_C_iff]
    constructor
    · intro h
      have h' : q.1 ∈ Set.Icc (-r) r :=
        hx.2 (by linarith [sq_nonneg (5 * q.2 + 3 * q.1)])
      have : (5 * q.2 + 3 * q.1) ^ 2 = (4 * w q.1) ^ 2 := by
        linear_combination h - 16 * hw2 h'
      refine ⟨h', (sq_eq_sq_iff_eq_or_eq_neg.1 this).symm.imp ?_ ?_⟩ <;> intro h <;> linarith
    · rintro ⟨h', h | h⟩ <;> rw [h] <;> linear_combination 16 * hw2 h'
  have hwc : Continuous w := by fun_prop
  have hwr : w r = 0 := by rw [hw]; simp
  have hwr' : w (-r) = 0 := by rw [hw]; simp
  have henc := NyushiMath.closure_enclosed_arcs (S := e ⁻¹' C)
    (u := fun x ↦ (-3 * x - 4 * w x) / 5) (v := fun x ↦ (-3 * x + 4 * w x) / 5)
    (a := -r) (b := r) (by fun_prop) (by fun_prop) hC (by linarith)
    (fun x h ↦ by
      have : 0 < w x := Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' h.1 h.2))
      linarith) (by simp only [hwr']; ring) (by simp only [hwr]; ring)
  rw [← volume_preimage_ofReal_add, ← hep, region, NyushiMath.preimage_closure_enclosed, henc,
    NyushiMath.area_between (f := fun x ↦ (-3 * x - 4 * w x) / 5)
      (g := fun x ↦ (-3 * x + 4 * w x) / 5) (by linarith)
      (by fun_prop : Continuous _).integrableOn_Icc (by fun_prop : Continuous _).integrableOn_Icc
      fun x _ ↦ by linarith [hw0 x]]
  -- 上下の曲線の差は (8/5)√(5/2 - x²) で，半円の面積の 8/5 倍になる
  have : (fun x ↦ (-3 * x + 4 * w x) / 5 - (-3 * x - 4 * w x) / 5) = fun x ↦ 8 / 5 * w x := by
    funext x; ring
  rw [this, intervalIntegral.integral_const_mul,
    NyushiMath.integral_sqrt_sq_sub_sq_neg_self hr0.le, hr2]
  ring

end Alt.Integral

/-! ### (3) 別解：判別式

両方に接する直線を y = mx + n とおき，C₁，C₂ の方程式と連立した2次方程式が重解をもつ条件から
(m, n) を求める。 -/

namespace Alt.Discriminant

/-- 2次方程式 px² + 2qx + r = 0（p ≠ 0）の実数解が x = a だけならば，a は重解：判別式について
q² - pr = 0 で，pa = -q。 -/
theorem double_root {p q r a : ℝ} (hp : p ≠ 0)
    (h : ∀ x : ℝ, p * x ^ 2 + 2 * q * x + r = 0 ↔ x = a) : q ^ 2 - p * r = 0 ∧ p * a = -q := by
  have ha := (h a).2 rfl
  -- もう1つの解 -2q/p - a も a に等しい
  have hq : p * (q / p) = q := mul_div_cancel₀ q hp
  have h' := (h (-(2 * (q / p)) - a)).1 (by linear_combination ha + 4 * (q / p + a) * hq)
  have hpa : p * a = -q := by linear_combination -p / 2 * h' - hq
  exact ⟨by linear_combination (q + p * a) * hpa - p * ha, hpa⟩

/-- y 軸に平行な直線は C₁ と C₂ の両方に接することはないので，両方に接する直線は傾きをもつ。 -/
theorem exists_slope {ℓ : AffineSubspace ℝ ℂ} {P Q : ℂ} (h : IsCommonTangent ℓ P Q) :
    ∃ m : ℝ, ℓ.direction = Submodule.span ℝ {(1 + m * I : ℂ)} := by
  obtain ⟨hf, hP, hQ⟩ := h
  obtain ⟨hPℓ, hP₁⟩ : P ∈ (ℓ : Set ℂ) ∩ C₁ := hP ▸ rfl
  obtain ⟨hQℓ, hQ₂⟩ : Q ∈ (ℓ : Set ℂ) ∩ C₂ := hQ ▸ rfl
  rw [mem_C₁_iff] at hP₁
  rw [mem_C₂_iff] at hQ₂
  -- C₁ 上では x ≥ 1，C₂ 上では x ≤ 0
  have hre : 0 < P.re - Q.re := by
    nlinarith [sq_nonneg (P.im - 2), sq_nonneg (Q.im + 2), sq_nonneg (P.re - 1),
      sq_nonneg Q.re]
  have hPQ := ℓ.direction.smul_mem (P.re - Q.re)⁻¹ (AffineSubspace.vsub_mem_direction hPℓ hQℓ)
  obtain ⟨m, hm⟩ : ∃ m, m = (P.re - Q.re)⁻¹ * (P.im - Q.im) := ⟨_, rfl⟩
  have he : (P.re - Q.re)⁻¹ • (P -ᵥ Q) = (1 + m * I : ℂ) := by
    apply Complex.ext
    · rw [smul_re, vsub_eq_sub, sub_re, smul_eq_mul, inv_mul_cancel₀ hre.ne']
      simp
    · rw [smul_im, vsub_eq_sub, sub_im, smul_eq_mul, ← hm]
      simp
  rw [he] at hPQ
  have hne : (1 + m * I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  exact ⟨m, (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_singleton_le_iff_mem _ _ |>.2 hPQ)
    ((finrank_span_singleton hne).trans hf.symm)).symm⟩

/-- 点 ni を通る傾き m の直線は y = mx + n。 -/
theorem mem_iff {ℓ : AffineSubspace ℝ ℂ} {m n : ℝ} (hn : (n * I : ℂ) ∈ ℓ)
    (hd : ℓ.direction = Submodule.span ℝ {(1 + m * I : ℂ)}) (x y : ℝ) :
    (x + y * I : ℂ) ∈ ℓ ↔ y = m * x + n := by
  rw [mem_iff_of_direction hn hd]
  constructor
  · rintro ⟨t, h⟩
    have h₁ : x = t := by simpa using congrArg Complex.re h
    have h₂ : y = n + t * m := by simpa using congrArg Complex.im h
    rw [h₂, h₁]
    ring
  · rintro rfl
    exact ⟨x, by push_cast; ring⟩

/-- 直線 y = mx + n が C₁ と (a, b) だけを，C₂ と (a', b') だけを共有するとき，y を消去した2次方程式
(m² + 4)x² + 2(mn - 2m - 8)x + (n² - 4n + 16) = 0，
(4m² + 1)x² + 2(4mn + 8m + 2)x + (4n² + 16n + 16) = 0 は重解 a，a' をもち，
n² + 4(m - 1)n + 3m² - 8m = 0，n² - 4(m - 1)n - 8m + 3 = 0。 -/
theorem discriminant_eq_zero {ℓ : AffineSubspace ℝ ℂ} {m n a b a' b' : ℝ}
    (h : IsCommonTangent ℓ (a + b * I) (a' + b' * I)) (hn : (n * I : ℂ) ∈ ℓ)
    (hd : ℓ.direction = Submodule.span ℝ {(1 + m * I : ℂ)}) :
    n ^ 2 + 4 * (m - 1) * n + 3 * m ^ 2 - 8 * m = 0 ∧
      n ^ 2 - 4 * (m - 1) * n - 8 * m + 3 = 0 ∧
      (m ^ 2 + 4) * a = -(m * n - 2 * m - 8) ∧
      (4 * m ^ 2 + 1) * a' = -(4 * m * n + 8 * m + 2) ∧ b = m * a + n ∧ b' = m * a' + n := by
  obtain ⟨-, hP, hQ⟩ := h
  have hb : b = m * a + n := (mem_iff hn hd a b).1 (hP ▸ rfl : _ ∈ (ℓ : Set ℂ) ∩ C₁).1
  have hb' : b' = m * a' + n := (mem_iff hn hd a' b').1 (hQ ▸ rfl : _ ∈ (ℓ : Set ℂ) ∩ C₂).1
  have h₁ (x : ℝ) : (m ^ 2 + 4) * x ^ 2 + 2 * (m * n - 2 * m - 8) * x + (n ^ 2 - 4 * n + 16) = 0 ↔
      x = a := by
    have := Set.ext_iff.1 hP (x + (m * x + n : ℝ) * I)
    rw [Set.mem_inter_iff, SetLike.mem_coe, mem_iff hn hd, eq_self, true_and, mem_C₁_iff,
      Set.mem_singleton_iff, Complex.ext_iff, hb] at this
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
      im_ofReal_mul, I_im, mul_one, zero_add] at this
    refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (this.trans ⟨And.left, fun h ↦ ⟨h, by rw [h]⟩⟩)
    · linear_combination h / 4
    · linear_combination 4 * h
  have h₂ (x : ℝ) : (4 * m ^ 2 + 1) * x ^ 2 + 2 * (4 * m * n + 8 * m + 2) * x +
      (4 * n ^ 2 + 16 * n + 16) = 0 ↔ x = a' := by
    have := Set.ext_iff.1 hQ (x + (m * x + n : ℝ) * I)
    rw [Set.mem_inter_iff, SetLike.mem_coe, mem_iff hn hd, eq_self, true_and, mem_C₂_iff,
      Set.mem_singleton_iff, Complex.ext_iff, hb'] at this
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
      im_ofReal_mul, I_im, mul_one, zero_add] at this
    refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (this.trans ⟨And.left, fun h ↦ ⟨h, by rw [h]⟩⟩)
    · linear_combination h / 4
    · linear_combination 4 * h
  obtain ⟨hD₁, ha⟩ := double_root (by positivity) h₁
  obtain ⟨hD₂, ha'⟩ := double_root (by positivity) h₂
  exact ⟨by linear_combination -hD₁ / 4, by linear_combination -hD₂ / 4, ha, ha', hb, hb'⟩

/-- (3) 別解（判別式）：(キ)〜(ツ) (a₁, b₁) = (2 - 1/√5, 2 + 4/√5)，(a₂, b₂) = (-2 - 4/√5, -2 + 1/√5)，
(a₃, b₃) = (2 + 1/√5, 2 - 4/√5)，(a₄, b₄) = (-2 + 4/√5, -2 - 1/√5)。 -/
theorem part3 {ℓ₁ ℓ₂ : AffineSubspace ℝ ℂ} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ : ℝ}
    (h : Setting ℓ₁ ℓ₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂) :
    (a₁, b₁) = (2 - 1 / √5, 2 + 4 / √5) ∧ (a₂, b₂) = (-2 - 4 / √5, -2 + 1 / √5) ∧
      (a₃, b₃) = (2 + 1 / √5, 2 - 4 / √5) ∧ (a₄, b₄) = (-2 + 4 / √5, -2 - 1 / √5) := by
  obtain ⟨h₁, h₂, hpar, -, hc₁, hc₂, hc⟩ := h
  obtain ⟨m, hd⟩ := exists_slope h₁
  obtain ⟨e₁, e₁', ha₁, ha₂, hb₁, hb₂⟩ := discriminant_eq_zero h₁ hc₁ hd
  obtain ⟨e₂, e₂', ha₃, ha₄, hb₃, hb₄⟩ := discriminant_eq_zero h₂ hc₂ (hpar.direction_eq ▸ hd)
  -- 2式の差から (m - 1)(8n + 3m + 3) = 0
  have f₁ : (m - 1) * (8 * c₁ + 3 * m + 3) = 0 := by linear_combination e₁ - e₁'
  have f₂ : (m - 1) * (8 * c₂ + 3 * m + 3) = 0 := by linear_combination e₂ - e₂'
  -- m ≠ 1 ならば傾き m に対して切片 n が1つに定まり，平行な2直線はない
  have hm : m = 1 := by
    by_contra hm
    have g₁ := (mul_eq_zero.1 f₁).resolve_left (sub_ne_zero.2 hm)
    have g₂ := (mul_eq_zero.1 f₂).resolve_left (sub_ne_zero.2 hm)
    linarith
  subst hm
  refine contact_points ⟨?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_⟩ hc <;> linarith

end Alt.Discriminant

/-! ### (4) 別解：斜めの断面

領域を傾き 1 の直線 x - y = d で切った切り口の長さを d で積分する。 -/

namespace Alt.Slice

/-- z₁ と z₂ を結ぶ線分上の点全体を直線 x - y = d（-√5 ≤ d ≤ √5）で切った切り口は，C₂ との交点の左下の
ほうから C₁ との交点の右上のほうまでの線分：
-4 + 3d/5 - (4/5)√(5 - d²) ≤ x + y ≤ 4 - 3d/5 + (4/5)√(5 - d²)。 -/
theorem preimage_swept_eq :
    (fun p : ℝ × ℝ ↦ (p.1 + p.2 * I : ℂ)) ⁻¹' swept =
      {p | p.1 - p.2 ∈ Set.Icc (-√5) √5 ∧
        p.1 + p.2 ∈ Set.Icc (-4 + 3 / 5 * (p.1 - p.2) - 4 / 5 * √(√5 ^ 2 - (p.1 - p.2) ^ 2))
          (4 - 3 / 5 * (p.1 - p.2) + 4 / 5 * √(√5 ^ 2 - (p.1 - p.2) ^ 2))} := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  -- 直線上で C₁ との交点の右上のほうより左下にある条件
  have key (p : ℝ × ℝ) : p ∈ strip ↔ (p.1 - p.2) ^ 2 ≤ 5 ∧
      p.1 + p.2 ≤ 4 - 3 / 5 * (p.1 - p.2) + 4 / 5 * √(√5 ^ 2 - (p.1 - p.2) ^ 2) := by
    rw [h5]
    constructor
    · rintro ⟨t, ht, h⟩
      have hd : ((4 * (p.1 + t - 2) + (p.2 + t - 2)) / 2) ^ 2 ≤ 5 - (p.1 - p.2) ^ 2 := by
        linear_combination 5 * h
      have := Real.le_sqrt_of_sq_le hd
      exact ⟨by linarith [sq_nonneg ((4 * (p.1 + t - 2) + (p.2 + t - 2)) / 2)], by linarith⟩
    · rintro ⟨hd, h⟩
      have hs := Real.sq_sqrt (sub_nonneg.2 hd)
      refine ⟨(2 * √(5 - (p.1 - p.2) ^ 2) - (4 * (p.1 - 2) + (p.2 - 2))) / 5, by linarith, ?_⟩
      linear_combination hs / 5
  ext p
  have hIcc : p.1 - p.2 ∈ Set.Icc (-√5) √5 ↔ (p.1 - p.2) ^ 2 ≤ 5 :=
    (Real.sq_le (by norm_num)).symm
  have hneg : -p.2 - -p.1 = p.1 - p.2 := by ring
  rw [Set.mem_preimage, mem_swept_iff, key, key]
  change _ ↔ p.1 - p.2 ∈ Set.Icc (-√5) √5 ∧ _ ≤ _ ∧ _ ≤ _
  rw [hIcc]
  dsimp only
  rw [hneg]
  constructor
  · rintro ⟨⟨hd, h₁⟩, -, h₂⟩
    exact ⟨hd, by linarith, h₁⟩
  · rintro ⟨hd, h₂, h₁⟩
    exact ⟨⟨hd, h₁⟩, hd, by linarith⟩

/-- (4) 別解（斜めの断面）：(テ)(ト)(ナ) z₁ と z₂ を結ぶ線分上の点全体がなす領域の面積は 2π + 8√5。 -/
theorem part4 : (volume swept).toReal = 2 * π + 8 * √5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  rw [← volume_preimage_ofReal_add, preimage_swept_eq,
    volume_diagonal (u := fun d ↦ -4 + 3 / 5 * d - 4 / 5 * √(√5 ^ 2 - d ^ 2))
      (v := fun d ↦ 4 - 3 / 5 * d + 4 / 5 * √(√5 ^ 2 - d ^ 2)) (by fun_prop) (by fun_prop)
      (neg_le_self h0)
      fun d hd ↦ by nlinarith [hd.2, Real.sqrt_nonneg (√5 ^ 2 - d ^ 2)]]
  have : (fun d : ℝ ↦ 4 - 3 / 5 * d + 4 / 5 * √(√5 ^ 2 - d ^ 2) -
      (-4 + 3 / 5 * d - 4 / 5 * √(√5 ^ 2 - d ^ 2))) =
      fun d ↦ 8 - 6 / 5 * d + 8 / 5 * √(√5 ^ 2 - d ^ 2) := by
    funext d; ring
  -- 1次式の部分は 16√5，根号の部分は半円の面積の 8/5 倍
  rw [this, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_sub (by simp) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id,
    NyushiMath.integral_sqrt_sq_sub_sq_neg_self h0, smul_eq_mul]
  linear_combination 2 * π / 5 * h5

end Alt.Slice

end NyushiMath.TUS.Y2026.Math.Problem01
