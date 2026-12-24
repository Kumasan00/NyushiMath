module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween

/-!
# 早稲田大学 2025年度入試 基幹・創造・先進理工学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SciEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SciEng.Problem01

open Complex MeasureTheory

/-- 軌跡 C：複素数 z が円 |z| = 1 の上を動くとき，w = ((1 + √2)/2)z + ((1 - √2)/2)(1/z) を満たす
点 w 全体。 -/
noncomputable def C : Set ℂ :=
  {w | ∃ z : ℂ, ‖z‖ = 1 ∧ w = ((1 + √2) / 2) * z + ((1 - √2) / 2) * (1 / z)}

/-- (2) の円 |z - (2 + √2)/2| = √2。 -/
noncomputable def circle : Set ℂ := {z | ‖z - (2 + √2) / 2‖ = √2}

/-- (3) の C で囲まれる領域：C 上にない点のうち，C を横切らずに行ける範囲（C の補集合の連結成分）が
有界であるもの全体の閉包（囲まれる領域は境界を含む）。 -/
noncomputable def region : Set ℂ :=
  closure {p | p ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ p)}

/-- (3) の |z - (2 + √2)/2| ≦ √2 の表す領域。 -/
noncomputable def disk : Set ℂ := {z | ‖z - (2 + √2) / 2‖ ≤ √2}

/-- |z| = 1 を満たす z = cos θ + i sin θ について，1/z = cos θ - i sin θ だから，
w = cos θ + √2 i sin θ。 -/
theorem w_eq (θ : ℝ) :
    ((1 + √2) / 2 : ℂ) * (Real.cos θ + Real.sin θ * I) +
      ((1 - √2) / 2) * (1 / (Real.cos θ + Real.sin θ * I)) =
      Real.cos θ + √2 * Real.sin θ * I := by
  have h : ((Real.cos θ + Real.sin θ * I) * (Real.cos θ - Real.sin θ * I) : ℂ) = 1 := by
    have h₁ : ((Real.sin θ : ℂ)) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    linear_combination h₁ - (Real.sin θ : ℂ) ^ 2 * I_sq
  rw [one_div, inv_eq_of_mul_eq_one_right h]
  ring

/-- |z| = 1 を満たす z は z = cos θ + i sin θ と表せる。 -/
theorem norm_eq_one_iff_exists {z : ℂ} :
    ‖z‖ = 1 ↔ ∃ θ : ℝ, z = Real.cos θ + Real.sin θ * I := by
  rw [Complex.norm_eq_one_iff]
  simp only [exp_mul_I, ofReal_cos, ofReal_sin, eq_comm]

/-- C は点 cos θ + √2 i sin θ 全体。 -/
theorem mem_C_iff_exists {w : ℂ} :
    w ∈ C ↔ ∃ θ : ℝ, w = Real.cos θ + √2 * Real.sin θ * I := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨θ, rfl⟩ := norm_eq_one_iff_exists.1 hz
    exact ⟨θ, w_eq θ⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨_, norm_eq_one_iff_exists.2 ⟨θ, rfl⟩, (w_eq θ).symm⟩

/-- (1) C は，w = x + yi とおくと方程式 x² + y²/2 = 1 で表される楕円（原点を中心とし，実軸と ±1 で，
虚軸と ±√2 i で交わる）。 -/
theorem part1 : C = {w | w.re ^ 2 + w.im ^ 2 / 2 = 1} := by
  ext w
  rw [mem_C_iff_exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, rfl⟩
    have hre : ((Real.cos θ : ℂ) + √2 * Real.sin θ * I).re = Real.cos θ := by
      simp [-ofReal_cos, -ofReal_sin]
    have him : ((Real.cos θ : ℂ) + √2 * Real.sin θ * I).im = √2 * Real.sin θ := by
      simp [-ofReal_cos, -ofReal_sin]
    rw [hre, him, mul_pow, Real.sq_sqrt zero_le_two]
    linarith [Real.sin_sq_add_cos_sq θ]
  · intro h
    -- x² + (y/√2)² = 1 だから，x = cos θ，y/√2 = sin θ となる θ がある
    have hn : ‖(⟨w.re, w.im / √2⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply]
      have : w.im / √2 * (w.im / √2) = w.im ^ 2 / 2 := by
        rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two, sq]
      rw [this]
      linarith
    obtain ⟨θ, hθ⟩ := norm_eq_one_iff_exists.1 hn
    have h₁ : w.re = Real.cos θ := by
      simpa [-ofReal_cos, -ofReal_sin] using congrArg re hθ
    have h₂ : w.im / √2 = Real.sin θ := by
      simpa [-ofReal_cos, -ofReal_sin] using congrArg im hθ
    have h₃ : w.im = √2 * Real.sin θ := by
      rw [← h₂, mul_div_cancel₀ _ (by positivity)]
    refine ⟨θ, ?_⟩
    apply Complex.ext
    · simpa [-ofReal_cos, -ofReal_sin] using h₁
    · simpa [-ofReal_cos, -ofReal_sin] using h₃

/-- z = x + yi とおくと |z - (2 + √2)/2|² = (x - (2 + √2)/2)² + y²。 -/
theorem norm_sub_sq (z : ℂ) :
    ‖z - (2 + √2) / 2‖ ^ 2 = (z.re - (2 + √2) / 2) ^ 2 + z.im ^ 2 := by
  have h : ((2 + √2) / 2 : ℂ) = (((2 + √2) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
  ring

/-- 円 |z - (2 + √2)/2| = √2 の方程式は (x - (2 + √2)/2)² + y² = 2。 -/
theorem mem_circle_iff {z : ℂ} :
    z ∈ circle ↔ (z.re - (2 + √2) / 2) ^ 2 + z.im ^ 2 = 2 := by
  rw [circle, Set.mem_ofPred_eq, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), norm_sub_sq,
    Real.sq_sqrt zero_le_two]

/-- y を消去した式の因数分解：
(x - (2 + √2)/2)² - 2x² = -(x - √2/2)(x + (4 + 3√2)/2)。 -/
theorem factor (x : ℝ) :
    (x - (2 + √2) / 2) ^ 2 - 2 * x ^ 2 = -((x - √2 / 2) * (x + (4 + 3 * √2) / 2)) := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  linear_combination (-1 / 2) * h

/-- (2) C と円 |z - (2 + √2)/2| = √2 の共有点は √2/2 ± i。 -/
theorem part2 : C ∩ circle = {√2 / 2 + I, √2 / 2 - I} := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  ext z
  rw [Set.mem_inter_iff, part1, Set.mem_ofPred_eq, mem_circle_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have e (y : ℝ) : (z = √2 / 2 + y * I) ↔ z.re = √2 / 2 ∧ z.im = y := by
    rw [Complex.ext_iff]
    simp
  have e₁ := e 1
  have e₂ := e (-1)
  rw [ofReal_one, one_mul] at e₁
  rw [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg] at e₂
  rw [e₁, e₂]
  constructor
  · rintro ⟨hC, hc⟩
    have hf := factor z.re
    have hx : (z.re - √2 / 2) * (z.re + (4 + 3 * √2) / 2) = 0 := by linarith
    -- C 上の点は x ≥ -1 を満たすので，x + (4 + 3√2)/2 ≠ 0
    have hx₁ : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
    have hx₂ : z.re = √2 / 2 := by
      rcases mul_eq_zero.1 hx with h | h <;> linarith
    have hy : z.im ^ 2 = 1 := by
      rw [hx₂] at hC
      linarith [show (√2 / 2) ^ 2 = 1 / 2 by rw [div_pow, h2]; norm_num]
    exact (mul_self_eq_one_iff.1 (by rw [← sq]; exact hy)).imp (⟨hx₂, ·⟩) (⟨hx₂, ·⟩)
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy] <;> constructor <;> nlinarith

/-- 楕円の内部 x² + y²/2 < 1 は凸。 -/
theorem convex_inside : Convex ℝ {w : ℂ | w.re ^ 2 + w.im ^ 2 / 2 < 1} := by
  have h₁ : ConvexOn ℝ Set.univ fun w : ℂ ↦ w.re ^ 2 :=
    (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap reLm
  have h₂ : ConvexOn ℝ Set.univ fun w : ℂ ↦ (1 / 2 : ℝ) • w.im ^ 2 :=
    ((even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap imLm).smul (by norm_num)
  convert (h₁.add h₂).convex_lt 1 using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Pi.add_apply, smul_eq_mul]
  rw [show w.im ^ 2 / 2 = 1 / 2 * w.im ^ 2 by ring]

/-- 楕円の内部に境界を加えると，x² + y²/2 ≤ 1 の表す部分になる。 -/
theorem closure_inside : closure {w : ℂ | w.re ^ 2 + w.im ^ 2 / 2 < 1} =
    {w | w.re ^ 2 + w.im ^ 2 / 2 ≤ 1} := by
  refine Set.Subset.antisymm (closure_lt_subset_le (by fun_prop) (by fun_prop)) fun w hw ↦ ?_
  -- w は内部の点 tw（0 ≤ t < 1）を t → 1 としたときの極限
  have hc : ContinuousWithinAt (fun t : ℝ ↦ (t : ℂ) * w) (Set.Ico 0 1) 1 := by fun_prop
  have h := hc.mem_closure (t := {w : ℂ | w.re ^ 2 + w.im ^ 2 / 2 < 1})
    (by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩) fun t ht ↦ by
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      simp only [Set.mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul] at hw ⊢
      nlinarith [sq_nonneg t]
  simpa using h

/-- C で囲まれる領域は x² + y²/2 ≤ 1 の表す部分。 -/
theorem region_eq : region = {w | w.re ^ 2 + w.im ^ 2 / 2 ≤ 1} := by
  rw [← closure_inside, region]
  congr 1
  have hopen : IsOpen {w : ℂ | w.re ^ 2 + w.im ^ 2 / 2 < 1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hclosed : IsClosed {w : ℂ | w.re ^ 2 + w.im ^ 2 / 2 ≤ 1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hb⟩
    by_contra! hlt
    have hpC : p.re ^ 2 + p.im ^ 2 / 2 ≠ 1 := by
      rw [part1] at hp
      exact hp
    have hgt : 1 < p.re ^ 2 + p.im ^ 2 / 2 := lt_of_le_of_ne hlt hpC.symm
    have hp0 : p ≠ 0 := by
      rintro rfl
      norm_num at hgt
    -- 楕円の外の点からは，原点と反対の向きに C と交わらずにいくらでも遠くへ行ける
    refine NyushiMath.not_isBounded_connectedComponentIn_of_add_smul hp0 (fun t ht ↦ ?_) hb
    rw [part1, Set.mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_nonneg ht (zero_le_one.trans hgt.le),
      mul_nonneg (mul_nonneg ht ht) (zero_le_one.trans hgt.le)]
  · intro hp
    refine ⟨by rw [part1]; exact hp.ne, ?_⟩
    have hsub : connectedComponentIn Cᶜ p ⊆ {w : ℂ | w.re ^ 2 + w.im ^ 2 / 2 < 1} :=
      NyushiMath.connectedComponentIn_subset_of_isOpen hopen hclosed
        (fun w hw ↦ le_of_lt (Set.mem_ofPred_eq ▸ hw))
        (fun w hw ↦ lt_of_le_of_ne hw.2 (by have := hw.1; rw [part1] at this; exact this)) hp
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
      (hsub.trans fun w hw ↦ ?_)
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm,
      normSq_apply]
    have : w.re ^ 2 + w.im ^ 2 / 2 < 1 := hw
    nlinarith [sq_nonneg w.re]

/-- |z - (2 + √2)/2| ≤ √2 は (x - (2 + √2)/2)² + y² ≤ 2 と同値。 -/
theorem mem_disk_iff {z : ℂ} :
    z ∈ disk ↔ (z.re - (2 + √2) / 2) ^ 2 + z.im ^ 2 ≤ 2 := by
  rw [disk, Set.mem_ofPred_eq, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), norm_sub_sq,
    Real.sq_sqrt zero_le_two]

/-- 共通部分のうち x ≤ √2/2 の部分 S₁：円の弓形で，√2/2 + 1 - √2 ≤ x ≤ √2/2，
|y| ≤ √(2 - (x - (2 + √2)/2)²)。 -/
noncomputable def S₁ : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (√2 / 2 + 1 - √2) (√2 / 2) ∧
    p.2 ∈ Set.Icc (-√(2 - (p.1 - (2 + √2) / 2) ^ 2)) (√(2 - (p.1 - (2 + √2) / 2) ^ 2))}

/-- 共通部分のうち x ≥ √2/2 の部分 S₂：楕円の弓形で，√2/2 ≤ x ≤ 1，|y| ≤ √(2 - 2x²)。 -/
noncomputable def S₂ : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (√2 / 2) 1 ∧ p.2 ∈ Set.Icc (-√(2 - 2 * p.1 ^ 2)) (√(2 - 2 * p.1 ^ 2))}

/-- √2/2 < 1。 -/
theorem sqrt_two_div_two_lt_one : √2 / 2 < 1 := by
  linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by norm_num : (2 : ℝ) < 2 ^ 2)]

/-- 共通部分は直線 x = √2/2 で S₁ と S₂ に分かれる。 -/
theorem inter_eq : region ∩ disk = Complex.measurableEquivRealProd ⁻¹' (S₁ ∪ S₂) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : 0 < √2 := by positivity
  have h1 := sqrt_two_div_two_lt_one
  ext z
  have hf := factor z.re
  simp only [region_eq, Set.mem_inter_iff, mem_disk_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Complex.measurableEquivRealProd_apply, Set.mem_union, S₁, S₂, Set.mem_Icc, ← abs_le]
  constructor
  · rintro ⟨hC, hD⟩
    rcases le_total z.re (√2 / 2) with hx | hx
    · refine Or.inl ⟨⟨?_, hx⟩, Real.abs_le_sqrt (by linarith)⟩
      have := abs_le_of_sq_le_sq' (a := z.re - (2 + √2) / 2) (b := √2)
        (by linarith [sq_nonneg z.im]) h0.le
      linarith [this.1]
    · exact Or.inr ⟨⟨hx, by nlinarith [sq_nonneg z.im]⟩, Real.abs_le_sqrt (by linarith)⟩
  · rintro (⟨⟨hx₁, hx₂⟩, hy⟩ | ⟨⟨hx₁, hx₂⟩, hy⟩)
    · -- x ≤ √2/2 では円のほうが内側にある
      have hnn : 0 ≤ 2 - (z.re - (2 + √2) / 2) ^ 2 := by nlinarith
      have hy2 := (Real.le_sqrt (abs_nonneg _) hnn).1 hy
      rw [sq_abs] at hy2
      have := mul_nonneg (sub_nonneg.2 hx₂)
        (show 0 ≤ z.re + (4 + 3 * √2) / 2 by linarith)
      exact ⟨by linarith, by linarith⟩
    · -- x ≥ √2/2 では楕円のほうが内側にある
      have hnn : 0 ≤ 2 - 2 * z.re ^ 2 := by nlinarith
      have hy2 := (Real.le_sqrt (abs_nonneg _) hnn).1 hy
      rw [sq_abs] at hy2
      have := mul_nonneg (sub_nonneg.2 hx₁)
        (show 0 ≤ z.re + (4 + 3 * √2) / 2 by linarith)
      exact ⟨by linarith, by linarith⟩

/-- S₁ の面積は π/2 - 1（半径 √2，中心角 π/2 の扇形から三角形を除いたもの）。 -/
theorem area_S₁ : (volume S₁).toReal = Real.pi / 2 - 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h := NyushiMath.integral_sqrt_sq_sub_sq_cos (r := √2) (φ := Real.pi / 4)
    (Real.sqrt_nonneg 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, show √2 * (√2 / 2) = 1 by linarith, h2] at h
  rw [S₁, NyushiMath.area_between (f := fun x ↦ -√(2 - (x - (2 + √2) / 2) ^ 2))
    (g := fun x ↦ √(2 - (x - (2 + √2) / 2) ^ 2)) (by linarith)
    (Continuous.integrableOn_Icc (by fun_prop)) (Continuous.integrableOn_Icc (by fun_prop))
    fun x _ ↦ by linarith [Real.sqrt_nonneg (2 - (x - (2 + √2) / 2) ^ 2)]]
  -- 円の中心からの距離 u = (2 + √2)/2 - x で置き換える
  have hsub := intervalIntegral.integral_comp_sub_left (a := √2 / 2 + 1 - √2) (b := √2 / 2)
    (fun u ↦ 2 * √(2 - u ^ 2)) ((2 + √2) / 2)
  rw [show (2 + √2) / 2 - √2 / 2 = 1 by ring,
    show (2 + √2) / 2 - (√2 / 2 + 1 - √2) = √2 by ring, h] at hsub
  calc _ = ∫ x in (√2 / 2 + 1 - √2)..(√2 / 2), 2 * √(2 - ((2 + √2) / 2 - x) ^ 2) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [show ((2 + √2) / 2 - x) ^ 2 = (x - (2 + √2) / 2) ^ 2 by ring]
        ring
    _ = _ := by
        rw [hsub]
        linear_combination (-1 / 2) * h2

/-- S₂ の面積は √2(π/4 - 1/2)（単位円の，中心角 π/2 の扇形から三角形を除いたものを，虚軸方向に
√2 倍に拡大したもの）。 -/
theorem area_S₂ : (volume S₂).toReal = √2 * (Real.pi / 4 - 1 / 2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h := NyushiMath.integral_sqrt_one_sub_sq_cos (φ := Real.pi / 4)
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  rw [S₂, NyushiMath.area_between (f := fun x ↦ -√(2 - 2 * x ^ 2)) (g := fun x ↦ √(2 - 2 * x ^ 2))
    sqrt_two_div_two_lt_one.le
    (Continuous.integrableOn_Icc (by fun_prop)) (Continuous.integrableOn_Icc (by fun_prop))
    fun x _ ↦ by linarith [Real.sqrt_nonneg (2 - 2 * x ^ 2)]]
  calc _ = ∫ x in (√2 / 2)..1, √2 * (2 * √(1 - x ^ 2)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [show 2 - 2 * x ^ 2 = 2 * (1 - x ^ 2) by ring, Real.sqrt_mul zero_le_two]
        ring
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, h]
        linear_combination (-√2 / 4) * h2

/-- (3) C で囲まれる領域と |z - (2 + √2)/2| ≦ √2 の表す領域の共通部分の面積は
((2 + √2)/4)π - (2 + √2)/2。 -/
theorem part3 :
    (volume (region ∩ disk)).toReal = (2 + √2) / 4 * Real.pi - (2 + √2) / 2 := by
  have hc₁ : IsCompact S₁ := NyushiMath.isCompact_between
    (u := fun x ↦ -√(2 - (x - (2 + √2) / 2) ^ 2)) (v := fun x ↦ √(2 - (x - (2 + √2) / 2) ^ 2))
    (by fun_prop) (by fun_prop)
  have hc₂ : IsCompact S₂ := NyushiMath.isCompact_between
    (u := fun x ↦ -√(2 - 2 * x ^ 2)) (v := fun x ↦ √(2 - 2 * x ^ 2)) (by fun_prop) (by fun_prop)
  -- S₁ と S₂ の重なりは直線 x = √2/2 上にある
  have hinter : S₁ ∩ S₂ ⊆ {p | 1 * p.1 + 0 * p.2 = √2 / 2} := fun p hp ↦ by
    have := le_antisymm hp.1.1.2 hp.2.1.1
    simpa using this
  rw [inter_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    NyushiMath.volume_union_of_inter_subset_line hc₁ hc₂ (Or.inl one_ne_zero) _ hinter,
    area_S₁, area_S₂]
  ring

/-! ### (1) 別解：共役複素数

|z| = 1 のとき 1/z = z̄ だから，w の実部は z の実部，w の虚部は z の虚部の √2 倍になる。 -/

namespace Alt.Conj

/-- |z| = 1 のとき，1/z = z̄ から w = (z の実部) + √2 (z の虚部) i。 -/
theorem w_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ((1 + √2) / 2 : ℂ) * z + ((1 - √2) / 2) * (1 / z) = z.re + √2 * z.im * I := by
  have h : z * (starRingEnd ℂ) z = 1 := by rw [mul_conj', hz]; norm_num
  rw [one_div, inv_eq_of_mul_eq_one_right h]
  have h₁ := re_add_im z
  have h₂ : (starRingEnd ℂ) z = z.re - z.im * I := by apply Complex.ext <;> simp
  linear_combination (-(1 + √2) / 2 : ℂ) * h₁ + ((1 - √2) / 2 : ℂ) * h₂

/-- (1) 別解（共役複素数）：C は，w = x + yi とおくと方程式 x² + y²/2 = 1 で表される楕円（原点を
中心とし，実軸と ±1 で，虚軸と ±√2 i で交わる）。 -/
theorem part1 : C = {w | w.re ^ 2 + w.im ^ 2 / 2 = 1} := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hn (z : ℂ) : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply, one_pow, sq, sq]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [w_eq hz, Set.mem_ofPred_eq]
    have hz' := (hn z).1 hz
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination hz' + z.im ^ 2 / 2 * h2
  · intro h
    -- 点 w を虚軸方向に 1/√2 倍した点を z とする
    have hz : ‖(⟨w.re, w.im / √2⟩ : ℂ)‖ = 1 := by
      rw [hn, div_pow, h2]
      exact h
    refine ⟨_, hz, ?_⟩
    rw [w_eq hz]
    have h₃ : √2 * (w.im / √2) = w.im := mul_div_cancel₀ _ (by positivity)
    apply Complex.ext
    · simp
    · simpa using h₃.symm

end Alt.Conj

/-! ### (3) 別解：y についての積分

共通部分は -1 ≤ y ≤ 1 で，左側の境界が円 x = (2 + √2)/2 - √(2 - y²)，右側の境界が楕円
x = (√2/2)√(2 - y²) だから，直線 x = √2/2 で分けずに y で積分する。 -/

namespace Alt.IntegralY

/-- 共通部分は -1 ≤ y ≤ 1，(2 + √2)/2 - √(2 - y²) ≤ x ≤ (√2/2)√(2 - y²)。 -/
theorem inter_eq : region ∩ disk = Complex.measurableEquivRealProd ⁻¹'
    {p | p.2 ∈ Set.Icc (-1) 1 ∧
      p.1 ∈ Set.Icc ((2 + √2) / 2 - √(2 - p.2 ^ 2)) (√2 / 2 * √(2 - p.2 ^ 2))} := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : 0 < √2 := by positivity
  have h1 := sqrt_two_div_two_lt_one
  ext z
  simp only [region_eq, Set.mem_inter_iff, mem_disk_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Complex.measurableEquivRealProd_apply, Set.mem_Icc, ← abs_le]
  constructor
  · rintro ⟨hC, hD⟩
    have hnn : 0 ≤ 2 - z.im ^ 2 := by nlinarith [sq_nonneg z.re]
    have hs := Real.sq_sqrt hnn
    have hs0 := Real.sqrt_nonneg (2 - z.im ^ 2)
    set s := √(2 - z.im ^ 2)
    have hl : (2 + √2) / 2 - s ≤ z.re := by
      have := abs_le_of_sq_le_sq' (a := z.re - (2 + √2) / 2) (b := s) (by linarith) hs0
      linarith [this.1]
    have hr : z.re ≤ √2 / 2 * s := by
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, div_pow, h2, hs]
      linarith
    -- 左端 ≤ 右端 から √(2 - y²) ≥ 1
    have hs1 : 1 ≤ s := by nlinarith
    exact ⟨(sq_le_one_iff_abs_le_one _).1 (by nlinarith), hl, hr⟩
  · rintro ⟨hy, hl, hr⟩
    have hy2 := (sq_le_one_iff_abs_le_one _).2 hy
    have hnn : 0 ≤ 2 - z.im ^ 2 := by linarith
    have hs := Real.sq_sqrt hnn
    have hs1 : 1 ≤ √(2 - z.im ^ 2) := Real.one_le_sqrt.2 (by linarith)
    have hs2 : √(2 - z.im ^ 2) ≤ √2 := Real.sqrt_le_sqrt (by linarith [sq_nonneg z.im])
    set s := √(2 - z.im ^ 2)
    have hx0 : 0 ≤ z.re := by linarith
    have hx2 : z.re ^ 2 ≤ (√2 / 2 * s) ^ 2 := pow_le_pow_left₀ hx0 hr 2
    rw [mul_pow, div_pow, h2, hs] at hx2
    have hxs : √2 / 2 * s ≤ s := by nlinarith
    have := sq_le_sq' (a := z.re - (2 + √2) / 2) (b := s) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- ∫_{-1}^1 √(2 - y²) dy = π/2 + 1（中心角 π/2 の扇形と2つの直角三角形の面積の和）。 -/
theorem integral_sqrt_two_sub_sq : ∫ y in (-1 : ℝ)..1, √(2 - y ^ 2) = Real.pi / 2 + 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h := NyushiMath.integral_sqrt_sq_sub_sq (r := √2) (θ := Real.pi / 4)
    (Real.sqrt_nonneg 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, show √2 * (√2 / 2) = 1 by linarith, h2] at h
  rw [h]
  linear_combination (1 / 2) * h2

/-- (3) 別解（y についての積分）：C で囲まれる領域と |z - (2 + √2)/2| ≦ √2 の表す領域の共通部分の
面積は ((2 + √2)/4)π - (2 + √2)/2。 -/
theorem part3 :
    (volume (region ∩ disk)).toReal = (2 + √2) / 4 * Real.pi - (2 + √2) / 2 := by
  have h1 := sqrt_two_div_two_lt_one
  rw [inter_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    NyushiMath.area_between_y (f := fun y ↦ (2 + √2) / 2 - √(2 - y ^ 2))
      (g := fun y ↦ √2 / 2 * √(2 - y ^ 2)) (by norm_num)
      (Continuous.integrableOn_Icc (by fun_prop)) (Continuous.integrableOn_Icc (by fun_prop))
      fun y hy ↦ ?_]
  · calc _ = ∫ y in (-1 : ℝ)..1, ((2 + √2) / 2 * √(2 - y ^ 2) - (2 + √2) / 2) := by
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          ring
      _ = _ := by
          rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_const_mul, integral_sqrt_two_sub_sq,
            intervalIntegral.integral_const, smul_eq_mul]
          ring
  · -- -1 ≤ y ≤ 1 では √(2 - y²) ≥ 1 だから，左端 ≤ 右端
    have hs1 : 1 ≤ √(2 - y ^ 2) := Real.one_le_sqrt.2 (by nlinarith [hy.1, hy.2])
    nlinarith [Real.sqrt_nonneg 2]

end Alt.IntegralY

end NyushiMath.Waseda.Y2025.SciEng.Problem01
