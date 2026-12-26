module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Trigonometric

/-!
# 東京大学 2025年度入試 理科 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Science/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2025.Science.Problem06

open Complex

/-- 点 1/2 を中心とする半径 1/2 の円周から原点を除いた曲線 C。 -/
def C : Set ℂ := {z | ‖z - 1 / 2‖ = 1 / 2 ∧ z ≠ 0}

/-- C 上の相異なる α, β に対する 1/α² + 1/β² のとりうる範囲。 -/
def region : Set ℂ := {w | ∃ α ∈ C, ∃ β ∈ C, α ≠ β ∧ 1 / α ^ 2 + 1 / β ^ 2 = w}

/-- 円周 |z - 1/2| = 1/2 は x² + y² = x と同値。 -/
theorem norm_sub_half_eq_iff (z : ℂ) : ‖z - 1 / 2‖ = 1 / 2 ↔ z.re ^ 2 + z.im ^ 2 = z.re := by
  rw [NyushiMath.norm_sub_eq_iff_complex (by norm_num)]
  simp only [div_ofNat_re, div_ofNat_im, one_re, one_im]
  constructor <;> intro h <;> nlinarith

/-- (1) C 上の z に対し 1/z の実部は 1。 -/
theorem part1 (z : ℂ) (hz : z ∈ C) : (1 / z).re = 1 := by
  obtain ⟨h, hz0⟩ := hz
  rw [norm_sub_half_eq_iff] at h
  have hn : normSq z ≠ 0 := normSq_eq_zero.not.2 hz0
  have hn' : normSq z = z.re := by rw [normSq_apply]; linear_combination h
  rw [one_div, inv_re, hn', div_self]
  rwa [hn'] at hn

/-- 実数 a に対し 1/(1 + a i) は C 上にある。 -/
theorem inv_mem_C (a : ℝ) : (1 + a * I)⁻¹ ∈ C := by
  have hn : normSq (1 + a * I) = 1 + a ^ 2 := by simp [normSq_apply]; ring
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  refine ⟨(norm_sub_half_eq_iff _).2 ?_, inv_ne_zero fun h ↦ ?_⟩
  swap
  · rw [h, map_zero] at hn
    linarith
  simp only [inv_re, inv_im, hn, add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im]
  field_simp
  ring

/-- C 上の z は 1/z = 1 + a i（a = (1/z) の虚部）と書ける。 -/
theorem one_div_eq (z : ℂ) (hz : z ∈ C) : 1 / z = 1 + ((1 / z).im : ℂ) * I := by
  have h : z.re / normSq z = 1 := by simpa using part1 z hz
  apply Complex.ext <;> simp [h]

/-- 1/α = 1 + a i, 1/β = 1 + b i のとき 1/α² + 1/β² = (2 - a² - b²) + 2(a + b) i。 -/
theorem sum_eq (a b : ℝ) :
    (1 + a * I) ^ 2 + (1 + b * I) ^ 2 =
      ((2 - a ^ 2 - b ^ 2 : ℝ) : ℂ) + ((2 * (a + b) : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [sq] <;> ring

/-- (2) 範囲は放物線 x = 2 - y²/8 の左側（境界を含まない）。 -/
theorem part2 : region = {w | w.re < 2 - w.im ^ 2 / 8} := by
  ext w
  constructor
  · rintro ⟨α, hα, β, hβ, hne, rfl⟩
    set a := (1 / α).im
    set b := (1 / β).im
    have hab : a ≠ b := by
      intro h
      apply hne
      have h' : (1 / α).im = (1 / β).im := h
      have : 1 / α = 1 / β := by rw [one_div_eq α hα, one_div_eq β hβ, h']
      simpa using this
    have hsq : (a - b) ^ 2 > 0 := by positivity [sub_ne_zero.2 hab]
    rw [← one_div_pow, ← one_div_pow, one_div_eq α hα, one_div_eq β hβ, sum_eq]
    simp only [Set.mem_ofPred_eq, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re,
      I_im]
    nlinarith
  · intro hw
    simp only [Set.mem_ofPred_eq] at hw
    -- a + b = Y/2, a² + b² = 2 - X となる相異なる a, b をとる。
    set s := w.im / 2
    set d := Real.sqrt ((2 - w.re - s ^ 2 / 2) / 2)
    have hd : 0 < d := Real.sqrt_pos.2 (by dsimp [s]; linarith)
    have hd2 : d ^ 2 = (2 - w.re - s ^ 2 / 2) / 2 := Real.sq_sqrt (by dsimp [s]; linarith)
    refine ⟨(1 + (s / 2 + d : ℝ) * I)⁻¹, inv_mem_C _, (1 + (s / 2 - d : ℝ) * I)⁻¹, inv_mem_C _,
      ?_, ?_⟩
    · intro h
      have := congrArg (fun z ↦ (z⁻¹).im) h
      simp at this
      linarith
    · rw [one_div, one_div, inv_pow, inv_pow, inv_inv, inv_inv, sum_eq]
      apply Complex.ext <;>
        simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im] <;>
        dsimp [s] at hd2 ⊢ <;> nlinarith

/-- 範囲 (2) に属さない γ は x ≥ 2 - y²/8 を満たす。 -/
theorem not_mem_region (γ : ℂ) : γ ∉ region ↔ 2 - γ.im ^ 2 / 8 ≤ γ.re := by
  rw [part2]
  simp

/-- 1/γ の実部は x / (x² + y²)。 -/
theorem one_div_re (γ : ℂ) : (1 / γ).re = γ.re / (γ.re ^ 2 + γ.im ^ 2) := by
  simp [normSq_apply, sq]

/-- (3) γ が (2) の範囲に属さないとき，1/γ の実部の最大値は 1/2，最小値は -1/16。 -/
theorem part3 :
    IsGreatest {x | ∃ γ ∉ region, (1 / γ).re = x} (1 / 2) ∧
      IsLeast {x | ∃ γ ∉ region, (1 / γ).re = x} (-1 / 16) := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hre : (-4 + ((4 * Real.sqrt 3 : ℝ) : ℂ) * I).re = -4 := by simp
  have him : (-4 + ((4 * Real.sqrt 3 : ℝ) : ℂ) * I).im = 4 * Real.sqrt 3 := by simp
  refine ⟨⟨⟨2, by rw [not_mem_region]; simp, by rw [one_div_re]; norm_num⟩, ?_⟩,
    ⟨⟨-4 + (4 * Real.sqrt 3 : ℝ) * I, ?_, ?_⟩, ?_⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [not_mem_region] at hγ
    rw [one_div_re]
    have hpos : 0 < γ.re ^ 2 + γ.im ^ 2 := by nlinarith [sq_nonneg γ.im, sq_nonneg (γ.re - 1)]
    rw [div_le_iff₀ hpos]
    rcases le_total γ.re 2 with h | h <;> nlinarith [sq_nonneg γ.im]
  · rw [not_mem_region, hre, him, mul_pow, h3]
    norm_num
  · rw [one_div_re, hre, him, mul_pow, h3]
    norm_num
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [not_mem_region] at hγ
    rw [one_div_re]
    have hpos : 0 < γ.re ^ 2 + γ.im ^ 2 := by nlinarith [sq_nonneg γ.im, sq_nonneg (γ.re - 1)]
    rw [le_div_iff₀ hpos]
    rcases le_total γ.re 0 with h | h <;> nlinarith [sq_nonneg γ.im, sq_nonneg (γ.re + 4)]

namespace Alt

/-- (2) の言い換え：w = x + yi が範囲に属することは，2 - (s² + t²) = x，2(s + t) = y を満たす
相異なる実数 s, t が存在することと同値（1/α = 1 + si，1/β = 1 + ti とおく）。 -/
theorem mem_region_iff (w : ℂ) :
    w ∈ region ↔ ∃ s t : ℝ, s ≠ t ∧ 2 - (s ^ 2 + t ^ 2) = w.re ∧ 2 * (s + t) = w.im := by
  constructor
  · rintro ⟨α, hα, β, hβ, hne, rfl⟩
    set a := (1 / α).im
    set b := (1 / β).im
    refine ⟨a, b, ?_, ?_⟩
    · intro h
      apply hne
      have h' : (1 / α).im = (1 / β).im := h
      have : 1 / α = 1 / β := by rw [one_div_eq α hα, one_div_eq β hβ, h']
      simpa using this
    · rw [← one_div_pow, ← one_div_pow, one_div_eq α hα, one_div_eq β hβ, sum_eq]
      simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
      constructor <;> ring
  · rintro ⟨s, t, hst, hre, him⟩
    refine ⟨(1 + s * I)⁻¹, inv_mem_C s, (1 + t * I)⁻¹, inv_mem_C t, ?_, ?_⟩
    · intro h
      have := congrArg (fun z ↦ (z⁻¹).im) h
      simp only [inv_inv, add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero, zero_add] at this
      exact hst this
    · rw [one_div, one_div, inv_pow, inv_pow, inv_inv, inv_inv, sum_eq]
      apply Complex.ext <;>
        simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im] <;>
        linarith

end Alt

namespace Alt.PolarForm

/-- C 上の z は，-π/2 < θ < π/2 を満たす θ（z の偏角）を用いて z = cos θ (cos θ + i sin θ) と
表せる（|z| = cos θ）。 -/
theorem exists_polar (z : ℂ) (hz : z ∈ C) :
    ∃ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      z = Real.cos θ * (Real.cos θ + Real.sin θ * I) := by
  obtain ⟨h, hz0⟩ := hz
  rw [norm_sub_half_eq_iff] at h
  have hn : ‖z‖ ^ 2 = z.re := by rw [← normSq_eq_norm_sq, normSq_apply]; linear_combination h
  have hnpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hre : 0 < z.re := by rw [← hn]; positivity
  have harg : |arg z| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hcos : Real.cos (arg z) = ‖z‖ := by
    rw [cos_arg hz0, ← hn]
    field_simp
  refine ⟨arg z, ⟨by linarith [neg_abs_le (arg z)], by linarith [le_abs_self (arg z)]⟩, ?_⟩
  have := norm_mul_cos_add_sin_mul_I z
  rw [← ofReal_cos, ← ofReal_sin, ← hcos] at this
  exact this.symm

/-- cos θ ≠ 0 のとき 1/(cos θ (cos θ + i sin θ)) = 1 - i tan θ。 -/
theorem one_div_polar (θ : ℝ) (hθ : Real.cos θ ≠ 0) :
    1 / ((Real.cos θ : ℂ) * (Real.cos θ + Real.sin θ * I)) = 1 - Real.tan θ * I := by
  have hc : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hθ
  have hs : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  -- cos θ (1 - i tan θ) = cos θ - i sin θ。
  have h1 : (Real.cos θ : ℂ) * (1 - (Real.tan θ : ℂ) * I) = Real.cos θ - Real.sin θ * I := by
    rw [Real.tan_eq_sin_div_cos, ofReal_div]
    field_simp
  calc (Real.cos θ : ℂ) * (Real.cos θ + Real.sin θ * I) * (1 - (Real.tan θ : ℂ) * I)
      = (Real.cos θ + Real.sin θ * I) * ((Real.cos θ : ℂ) * (1 - (Real.tan θ : ℂ) * I)) := by
        ring
    _ = 1 := by
      rw [h1]
      linear_combination hs - (Real.sin θ : ℂ) ^ 2 * I_sq

/-- (1) 別解（極形式）：C 上の z に対し 1/z の実部は 1。 -/
theorem part1 (z : ℂ) (hz : z ∈ C) : (1 / z).re = 1 := by
  obtain ⟨θ, hθ, rfl⟩ := exists_polar z hz
  rw [one_div_polar θ (Real.cos_pos_of_mem_Ioo hθ).ne']
  simp

end Alt.PolarForm

namespace Alt.PerpendicularBisector

/-- w ≠ 0 のとき，1/w が円 |z - 1/2| = 1/2 上にあることは |w - 2| = |w| と同値。 -/
theorem norm_one_div_sub_half_iff (w : ℂ) (hw : w ≠ 0) :
    ‖1 / w - 1 / 2‖ = 1 / 2 ↔ ‖w - 2‖ = ‖w‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have : 1 / w - 1 / 2 = -(w - 2) / (2 * w) := by field_simp; ring
  rw [this, norm_div, norm_neg, norm_mul, Complex.norm_two, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- |w - 2| = |w| を満たす w（2点 0, 2 を結ぶ線分の垂直二等分線上の点）の実部は 1。 -/
theorem re_eq_one_of_norm_sub_two_eq (w : ℂ) (h : ‖w - 2‖ = ‖w‖) : w.re = 1 := by
  have h2 := congrArg (· ^ 2) h
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im] at h2
  norm_num at h2
  nlinarith

/-- (1) 別解（垂直二等分線）：C 上の z に対し 1/z の実部は 1。 -/
theorem part1 (z : ℂ) (hz : z ∈ C) : (1 / z).re = 1 := by
  obtain ⟨h, hz0⟩ := hz
  have hw0 : 1 / z ≠ 0 := one_div_ne_zero hz0
  rw [← one_div_one_div z, norm_one_div_sub_half_iff (1 / z) hw0] at h
  exact re_eq_one_of_norm_sub_two_eq (1 / z) h

end Alt.PerpendicularBisector

namespace Alt.CenterAngle

/-- C 上の z は，実数 θ を用いて z = 1/2 + (cos θ + i sin θ)/2 と表せる
（θ は中心 1/2 から見た z の偏角）。 -/
theorem exists_center_angle (z : ℂ) (hz : z ∈ C) :
    ∃ θ : ℝ, z = 1 / 2 + (Real.cos θ + Real.sin θ * I) / 2 := by
  have h1 : ‖2 * z - 1‖ = 1 := by
    rw [show 2 * z - 1 = 2 * (z - 1 / 2) by ring, norm_mul, Complex.norm_two, hz.1]
    norm_num
  refine ⟨arg (2 * z - 1), ?_⟩
  have := norm_mul_cos_add_sin_mul_I (2 * z - 1)
  rw [h1, ← ofReal_cos, ← ofReal_sin, ofReal_one, one_mul] at this
  linear_combination -this / 2

/-- 1 + cos θ ≠ 0 のとき 1/(1/2 + (cos θ + i sin θ)/2) = 1 - (sin θ/(1 + cos θ)) i。 -/
theorem one_div_center_angle (θ : ℝ) (hθ : 1 + Real.cos θ ≠ 0) :
    1 / (1 / 2 + (Real.cos θ + Real.sin θ * I) / 2 : ℂ) =
      1 - (Real.sin θ / (1 + Real.cos θ) : ℝ) * I := by
  have hc : (1 + Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  have hs : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [ofReal_div, ofReal_add, ofReal_one]
  field_simp
  linear_combination hs - (Real.sin θ : ℂ) ^ 2 * I_sq

/-- (1) 別解（中心から見た偏角）：C 上の z に対し 1/z の実部は 1。 -/
theorem part1 (z : ℂ) (hz : z ∈ C) : (1 / z).re = 1 := by
  obtain ⟨θ, rfl⟩ := exists_center_angle z hz
  -- 1 + cos θ = 0 なら sin θ = 0 で z = 0 となり，C 上にない。
  have hθ : 1 + Real.cos θ ≠ 0 := by
    intro h
    have hs : Real.sin θ = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    apply hz.2
    rw [show Real.cos θ = -1 by linarith, hs]
    push_cast
    ring
  rw [one_div_center_angle θ hθ]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

end Alt.CenterAngle

namespace Alt.Conj

open ComplexConjugate

/-- |z - 1/2| = 1/2 から z z̄ - (z + z̄)/2 = 0。 -/
theorem mul_conj_sub (z : ℂ) (h : ‖z - 1 / 2‖ = 1 / 2) :
    z * conj z - (z + conj z) / 2 = 0 := by
  have h2 : (z - 1 / 2) * conj (z - 1 / 2) = 1 / 4 := by
    rw [mul_conj, normSq_eq_norm_sq, h]
    norm_num
  simp only [map_sub, map_div₀, map_one, map_ofNat] at h2
  linear_combination h2

/-- z ≠ 0 のとき，z z̄ - (z + z̄)/2 = 0 を z z̄ で割って (1/z + 1/z̄)/2 = 1。 -/
theorem one_div_add_conj (z : ℂ) (hz : z ≠ 0) (h : z * conj z - (z + conj z) / 2 = 0) :
    (1 / z + conj (1 / z)) / 2 = 1 := by
  have hc : conj z ≠ 0 := (map_ne_zero _).2 hz
  rw [map_div₀, map_one]
  field_simp
  linear_combination -2 * h

/-- (1) 別解（共役複素数）：C 上の z に対し 1/z の実部は 1。 -/
theorem part1 (z : ℂ) (hz : z ∈ C) : (1 / z).re = 1 := by
  have h := one_div_add_conj z hz.2 (mul_conj_sub z hz.1)
  exact_mod_cast (re_eq_add_conj (1 / z)).trans h

end Alt.Conj

namespace Alt.Discriminant

/-- 2 - (s² + t²) = x かつ 2(s + t) = y ⇔ s + t = y/2 かつ st = x/2 + y²/8 - 1。 -/
theorem sum_prod_iff (s t x y : ℝ) :
    (2 - (s ^ 2 + t ^ 2) = x ∧ 2 * (s + t) = y) ↔
      (s + t = y / 2 ∧ s * t = x / 2 + y ^ 2 / 8 - 1) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring
  · rintro ⟨h1, h2⟩
    constructor
    · rw [show s ^ 2 + t ^ 2 = (s + t) ^ 2 - 2 * (s * t) by ring, h1, h2]
      ring
    · linarith

/-- (2) 別解（判別式）：範囲は放物線 x = 2 - y²/8 の左側（境界を含まない）。 -/
theorem part2 : region = {w | w.re < 2 - w.im ^ 2 / 8} := by
  ext w
  rw [mem_region_iff, Set.mem_ofPred_eq]
  simp_rw [sum_prod_iff]
  -- s, t は u² - (y/2)u + (x/2 + y²/8 - 1) = 0 の相異なる2解で，その条件は判別式が正。
  rw [NyushiMath.exists_ne_add_eq_mul_eq_iff]
  constructor <;> intro h <;> linarith

end Alt.Discriminant

namespace Alt.CircleLineDistance

/-- 2 - (s² + t²) = x，2(s + t) = y を満たす相異なる実数 s, t が存在する
⇔ st 平面の円 s² + t² = 2 - x と直線 2s + 2t - y = 0 が相異なる2点を共有する。 -/
theorem exists_ne_iff_one_lt_encard (x y : ℝ) :
    (∃ s t : ℝ, s ≠ t ∧ 2 - (s ^ 2 + t ^ 2) = x ∧ 2 * (s + t) = y) ↔
      1 < ({P : EuclideanSpace ℝ (Fin 2) | P 0 ^ 2 + P 1 ^ 2 = 2 - x} ∩
        {P | 2 * P 0 + 2 * P 1 + -y = 0}).encard := by
  rw [Set.one_lt_encard_iff]
  constructor
  · -- (s, t) と (t, s) はともに共有点で，s ≠ t より相異なる。
    rintro ⟨s, t, hst, hx, hy⟩
    refine ⟨!₂[s, t], !₂[t, s], ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    · simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    · simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    · simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    · intro h
      have := congrArg (· 0) h
      simp only [Matrix.cons_val_zero] at this
      exact hst this
  · -- 直線上で s = t となる点は (y/4, y/4) だけなので，相異なる2点のどちらかは s ≠ t。
    rintro ⟨P, Q, ⟨hP1, hP2⟩, ⟨hQ1, hQ2⟩, hPQ⟩
    simp only [Set.mem_ofPred_eq] at hP1 hP2 hQ1 hQ2
    by_cases hP : P 0 = P 1
    · by_cases hQ : Q 0 = Q 1
      · exfalso
        apply hPQ
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue]
          linarith
        · simp only [Fin.mk_one, Fin.isValue]
          linarith
      · exact ⟨Q 0, Q 1, hQ, by linarith, by linarith⟩
    · exact ⟨P 0, P 1, hP, by linarith, by linarith⟩

/-- x ≤ 2 のとき，st 平面の s² + t² = 2 - x は原点を中心とする半径 √(2 - x) の円。 -/
theorem circle_eq_sphere (x : ℝ) (hx : x ≤ 2) :
    {P : EuclideanSpace ℝ (Fin 2) | P 0 ^ 2 + P 1 ^ 2 = 2 - x} =
      Metric.sphere 0 (Real.sqrt (2 - x)) := by
  ext P
  rw [Set.mem_ofPred_eq, NyushiMath.mem_sphere_zero_iff_fin_two (Real.sqrt_nonneg _),
    Real.sq_sqrt (by linarith)]

/-- 円と直線が相異なる2点を共有する ⇔ 中心（原点）と直線 2s + 2t - y = 0 の距離が半径より小さい。 -/
theorem one_lt_encard_iff_dist_lt (x y : ℝ) :
    1 < (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 - x)) ∩
        {P | 2 * P 0 + 2 * P 1 + -y = 0}).encard ↔
      |y| / Real.sqrt (2 ^ 2 + 2 ^ 2) < Real.sqrt (2 - x) := by
  have h0 : |2 * (0 : EuclideanSpace ℝ (Fin 2)) 0 + 2 * (0 : EuclideanSpace ℝ (Fin 2)) 1 + -y| =
      |y| := by simp
  rw [NyushiMath.encard_sphere_inter_line 0 (Or.inl two_ne_zero), h0]
  split_ifs with h1 h2
  · simp [h1]
  · simp only [h2, lt_self_iff_false]
  · simp only [h1, iff_false]
    norm_num

/-- x ≤ 2 のとき，原点と直線 2s + 2t - y = 0 の距離 |y|/√(2² + 2²) が √(2 - x) より小さい
⇔ y² < 8(2 - x)。 -/
theorem dist_lt_iff (x y : ℝ) (hx : x ≤ 2) :
    |y| / Real.sqrt (2 ^ 2 + 2 ^ 2) < Real.sqrt (2 - x) ↔ y ^ 2 < 8 * (2 - x) := by
  -- 両辺とも 0 以上なので，2乗して比べる。
  rw [← pow_lt_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) two_ne_zero, div_pow, sq_abs,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (sub_nonneg.2 hx)]
  constructor <;> intro h <;> linarith

/-- (2) 別解（円と直線の距離）：範囲は放物線 x = 2 - y²/8 の左側（境界を含まない）。 -/
theorem part2 : region = {w | w.re < 2 - w.im ^ 2 / 8} := by
  ext w
  rw [mem_region_iff, Set.mem_ofPred_eq]
  rcases le_or_gt w.re 2 with hx | hx
  · rw [exists_ne_iff_one_lt_encard, circle_eq_sphere w.re hx, one_lt_encard_iff_dist_lt,
      dist_lt_iff w.re w.im hx]
    constructor <;> intro h <;> linarith
  · -- x > 2 のときは，円 s² + t² = 2 - x が点をもたず，放物線の左側にもない。
    constructor
    · rintro ⟨s, t, -, h1, -⟩
      nlinarith [sq_nonneg s, sq_nonneg t]
    · intro h
      nlinarith [sq_nonneg w.im]

end Alt.CircleLineDistance

namespace Alt.FixX

/-- g(x) = x/(x - 4)² の導関数は g'(x) = -(x + 4)/(x - 4)³（x ≠ 4）。 -/
theorem hasDerivAt_g (x : ℝ) (hx : x ≠ 4) :
    HasDerivAt (fun x : ℝ ↦ x / (x - 4) ^ 2) (-(x + 4) / (x - 4) ^ 3) x := by
  have hx' : x - 4 ≠ 0 := sub_ne_zero.2 hx
  have := (hasDerivAt_id' x).div (((hasDerivAt_id' x).sub_const 4).pow 2) (pow_ne_zero 2 hx')
  convert this using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- -4 ≤ x ≤ 2 で g(x) = x/(x - 4)² は増加（g'(x) ≥ 0）。 -/
theorem g_monotoneOn : MonotoneOn (fun x : ℝ ↦ x / (x - 4) ^ 2) (Set.Icc (-4) 2) := by
  have hne : ∀ x ∈ Set.Icc (-4 : ℝ) 2, x ≠ 4 := fun x hx h ↦ by linarith [hx.2]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ -(x + 4) / (x - 4) ^ 3)
    (convex_Icc _ _)
    (fun x hx ↦ (hasDerivAt_g x (hne x hx)).continuousAt.continuousWithinAt) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · rw [interior_Icc] at hx
    exact (hasDerivAt_g x (hne x (Set.Ioo_subset_Icc_self hx))).hasDerivWithinAt
  · rw [interior_Icc] at hx
    have h3 : (x - 4) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith [hx.2])
    exact div_nonneg_of_nonpos (by linarith [hx.1]) h3.le

/-- x ≤ -4 で g(x) = x/(x - 4)² は減少（g'(x) ≤ 0）。 -/
theorem g_antitoneOn : AntitoneOn (fun x : ℝ ↦ x / (x - 4) ^ 2) (Set.Iic (-4)) := by
  have hne : ∀ x ∈ Set.Iic (-4 : ℝ), x ≠ 4 := fun x hx h ↦ by
    rw [Set.mem_Iic] at hx
    linarith
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ -(x + 4) / (x - 4) ^ 3)
    (convex_Iic _)
    (fun x hx ↦ (hasDerivAt_g x (hne x hx)).continuousAt.continuousWithinAt) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · rw [interior_Iic] at hx
    exact (hasDerivAt_g x (hne x (Set.Iio_subset_Iic_self hx))).hasDerivWithinAt
  · rw [interior_Iic, Set.mem_Iio] at hx
    have h3 : (x - 4) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith)
    exact div_nonpos_of_nonneg_of_nonpos (by linarith) h3.le

/-- 0 < x ≤ 2 で x を固定すると，y² ≥ 16 - 8x のもとで x/(x² + y²) は y² = 16 - 8x のとき最大で，
x/(x² + y²) ≤ x/(x - 4)²。 -/
theorem le_g (x y : ℝ) (hx0 : 0 < x) (hx2 : x ≤ 2) (hy : 16 - 8 * x ≤ y ^ 2) :
    x / (x ^ 2 + y ^ 2) ≤ x / (x - 4) ^ 2 :=
  div_le_div_of_nonneg_left hx0.le (by nlinarith) (by nlinarith)

/-- x ≥ 2 で x を固定すると，x/(x² + y²) は y = 0 のとき最大で，x/(x² + y²) ≤ 1/x。 -/
theorem le_inv (x y : ℝ) (hx : 2 ≤ x) : x / (x ^ 2 + y ^ 2) ≤ 1 / x := by
  rw [div_le_div_iff₀ (by nlinarith [sq_nonneg y]) (by linarith)]
  nlinarith [sq_nonneg y]

/-- x < 0 で x を固定すると，y² ≥ 16 - 8x のもとで x/(x² + y²) は y² = 16 - 8x のとき最小で，
x/(x - 4)² ≤ x/(x² + y²)。 -/
theorem g_le (x y : ℝ) (hx : x < 0) (hy : 16 - 8 * x ≤ y ^ 2) :
    x / (x - 4) ^ 2 ≤ x / (x ^ 2 + y ^ 2) := by
  have h1 : 0 < (x - 4) ^ 2 := by nlinarith
  have h2 : (x - 4) ^ 2 ≤ x ^ 2 + y ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h1 (by linarith)]
  nlinarith

/-- (3) 別解（x を固定して微分）：γ が (2) の範囲に属さないとき，1/γ の実部の最大値は 1/2，
最小値は -1/16。 -/
theorem part3 :
    IsGreatest {x | ∃ γ ∉ region, (1 / γ).re = x} (1 / 2) ∧
      IsLeast {x | ∃ γ ∉ region, (1 / γ).re = x} (-1 / 16) := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hre : (-4 + ((4 * Real.sqrt 3 : ℝ) : ℂ) * I).re = -4 := by simp
  have him : (-4 + ((4 * Real.sqrt 3 : ℝ) : ℂ) * I).im = 4 * Real.sqrt 3 := by simp
  refine ⟨⟨⟨2, by rw [not_mem_region]; simp, by rw [one_div_re]; norm_num⟩, ?_⟩,
    ⟨⟨-4 + (4 * Real.sqrt 3 : ℝ) * I, ?_, ?_⟩, ?_⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [not_mem_region] at hγ
    rw [one_div_re]
    have hy : 16 - 8 * γ.re ≤ γ.im ^ 2 := by linarith
    have hpos : 0 < γ.re ^ 2 + γ.im ^ 2 := by nlinarith [sq_nonneg γ.im, sq_nonneg (γ.re - 1)]
    rcases le_or_gt γ.re 0 with h0 | h0
    · -- x ≤ 0 では実部 ≤ 0。
      exact (div_nonpos_of_nonpos_of_nonneg h0 hpos.le).trans (by norm_num)
    rcases le_or_gt γ.re 2 with h2 | h2
    · calc γ.re / (γ.re ^ 2 + γ.im ^ 2) ≤ γ.re / (γ.re - 4) ^ 2 := le_g _ _ h0 h2 hy
        _ ≤ 2 / (2 - 4) ^ 2 :=
          g_monotoneOn ⟨by linarith, h2⟩ ⟨by norm_num, le_rfl⟩ h2
        _ = 1 / 2 := by norm_num
    · calc γ.re / (γ.re ^ 2 + γ.im ^ 2) ≤ 1 / γ.re := le_inv _ _ h2.le
        _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2.le
  · rw [not_mem_region, hre, him, mul_pow, h3]
    norm_num
  · rw [one_div_re, hre, him, mul_pow, h3]
    norm_num
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [not_mem_region] at hγ
    rw [one_div_re]
    have hy : 16 - 8 * γ.re ≤ γ.im ^ 2 := by linarith
    have hpos : 0 < γ.re ^ 2 + γ.im ^ 2 := by nlinarith [sq_nonneg γ.im, sq_nonneg (γ.re - 1)]
    rcases le_or_gt 0 γ.re with h0 | h0
    · -- x ≥ 0 では実部 ≥ 0。
      exact (show (-1 / 16 : ℝ) ≤ 0 by norm_num).trans (div_nonneg h0 hpos.le)
    calc (-1 / 16 : ℝ) = -4 / (-4 - 4) ^ 2 := by norm_num
      _ ≤ γ.re / (γ.re - 4) ^ 2 := by
        rcases le_total γ.re (-4) with h4 | h4
        · exact g_antitoneOn h4 le_rfl h4
        · exact g_monotoneOn ⟨le_rfl, by norm_num⟩ ⟨h4, by linarith⟩ h4
      _ ≤ γ.re / (γ.re ^ 2 + γ.im ^ 2) := g_le _ _ h0 hy

end Alt.FixX

namespace Alt.LevelCircles

/-- x ≠ 0 のとき，x/(x² + y²) = c とおくと c ≠ 0 で，k = 1/c として (x, y) は円 x² + y² = kx 上に
ある。 -/
theorem sq_add_sq_eq (x y c : ℝ) (hx : x ≠ 0) (hpos : 0 < x ^ 2 + y ^ 2)
    (h : x / (x ^ 2 + y ^ 2) = c) : c ≠ 0 ∧ x ^ 2 + y ^ 2 = 1 / c * x := by
  have hc : c ≠ 0 := by
    rw [← h]
    exact div_ne_zero hx hpos.ne'
  refine ⟨hc, ?_⟩
  rw [← h]
  field_simp

/-- 円 x² + y² = kx と y² + 8x ≥ 16 から，y² = kx - x² を消去して
x² - (k + 8)x + 16 ≤ 0 かつ kx - x² ≥ 0。 -/
theorem quadratic_le_zero (k x y : ℝ) (h1 : x ^ 2 + y ^ 2 = k * x) (h2 : 16 ≤ y ^ 2 + 8 * x) :
    x ^ 2 - (k + 8) * x + 16 ≤ 0 ∧ 0 ≤ k * x - x ^ 2 := by
  constructor <;> nlinarith [sq_nonneg y]

/-- x ≠ 0，x² - (k + 8)x + 16 ≤ 0，kx - x² ≥ 0 を満たす x があれば k ≤ -16 または k ≥ 2。 -/
theorem le_or_le (k x : ℝ) (hx : x ≠ 0) (hg : x ^ 2 - (k + 8) * x + 16 ≤ 0)
    (hy : 0 ≤ k * x - x ^ 2) : k ≤ -16 ∨ 2 ≤ k := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · -- k < 0 のとき，k ≤ x < 0 で，頂点の値 -k(k + 16)/4 ≤ 0。
    left
    have hv : -k * (k + 16) / 4 ≤ 0 := by nlinarith [sq_nonneg (x - (k + 8) / 2)]
    nlinarith
  · -- k = 0 なら x² ≤ 0 で x = 0 となり矛盾。
    subst hk
    exact absurd (by nlinarith [sq_nonneg x] : x = 0) hx
  · right
    rcases le_or_gt 8 k with h8 | h8
    · -- k ≥ 8 のとき。
      linarith
    · -- 0 < k < 8 のとき，0 < x ≤ k で，x² - (k + 8)x + 16 は減少するから g(k) = 16 - 8k ≤ 0。
      have hx0 : 0 < x := by
        rcases lt_or_gt_of_ne hx with h | h
        · nlinarith
        · exact h
      have hxk : x ≤ k := by nlinarith
      have hgk : 16 - 8 * k ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hxk) (by linarith : (0 : ℝ) ≤ 8 - x)]
      linarith

/-- (3) 別解（円 x² + y² = kx の族）：γ が (2) の範囲に属さないとき，1/γ の実部の最大値は 1/2，
最小値は -1/16。 -/
theorem part3 :
    IsGreatest {x | ∃ γ ∉ region, (1 / γ).re = x} (1 / 2) ∧
      IsLeast {x | ∃ γ ∉ region, (1 / γ).re = x} (-1 / 16) := by
  -- 1/γ の実部 c は 0 か，k = 1/c が k ≤ -16 または k ≥ 2 を満たす。
  have key : ∀ γ ∉ region, (1 / γ).re = 0 ∨
      ((1 / γ).re ≠ 0 ∧ (1 / (1 / γ).re ≤ -16 ∨ 2 ≤ 1 / (1 / γ).re)) := by
    intro γ hγ
    rw [not_mem_region] at hγ
    rw [one_div_re]
    have hpos : 0 < γ.re ^ 2 + γ.im ^ 2 := by nlinarith [sq_nonneg γ.im, sq_nonneg (γ.re - 1)]
    rcases eq_or_ne γ.re 0 with hx | hx
    · left
      rw [hx, zero_div]
    · right
      obtain ⟨hc, hk⟩ := sq_add_sq_eq γ.re γ.im _ hx hpos rfl
      obtain ⟨hg, hy⟩ := quadratic_le_zero _ _ _ hk (by linarith)
      exact ⟨hc, le_or_le _ _ hx hg hy⟩
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hre : (-4 + ((4 * Real.sqrt 3 : ℝ) : ℂ) * I).re = -4 := by simp
  have him : (-4 + ((4 * Real.sqrt 3 : ℝ) : ℂ) * I).im = 4 * Real.sqrt 3 := by simp
  refine ⟨⟨⟨2, by rw [not_mem_region]; simp, by rw [one_div_re]; norm_num⟩, ?_⟩,
    ⟨⟨-4 + (4 * Real.sqrt 3 : ℝ) * I, ?_, ?_⟩, ?_⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    rcases key γ hγ with h | ⟨hc, h | h⟩
    · rw [h]
      norm_num
    · -- k ≤ -16 なら c = 1/k < 0。
      have : 1 / (1 / γ).re < 0 := by linarith
      have := one_div_neg.1 this
      linarith
    · -- k ≥ 2 なら c = 1/k ≤ 1/2。
      have := one_div_le_one_div_of_le two_pos h
      rwa [one_div_one_div] at this
  · rw [not_mem_region, hre, him, mul_pow, h3]
    norm_num
  · rw [one_div_re, hre, him, mul_pow, h3]
    norm_num
  · rintro _ ⟨γ, hγ, rfl⟩
    rcases key γ hγ with h | ⟨hc, h | h⟩
    · rw [h]
      norm_num
    · -- k ≤ -16 なら c = 1/k ≥ -1/16。
      have hneg : (1 / γ).re < 0 := one_div_neg.1 (by linarith)
      have h1 : (1 / γ).re * (1 / (1 / γ).re) = 1 := mul_one_div_cancel hc
      nlinarith
    · -- k ≥ 2 なら c = 1/k > 0。
      have := one_div_pos.1 (by linarith : (0 : ℝ) < 1 / (1 / γ).re)
      linarith

end Alt.LevelCircles

namespace Alt.PolarCoordinates

/-- γ = r(cos θ + i sin θ)（r > 0）が領域外にあることは r(1 + cos θ) ≥ 4 と同値
（y² ≥ 16 - 8x は r² ≥ (4 - r cos θ)² と書け，r(1 - cos θ) ≥ -4 は常に成り立つ）。 -/
theorem not_mem_region_iff {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * I) ∉ region ↔ 4 ≤ r * (1 + Real.cos θ) := by
  rw [not_mem_region]
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
    sub_zero, zero_mul, add_zero, zero_add]
  have hcs := Real.sin_sq_add_cos_sq θ
  have h1 : 0 < r * (1 - Real.cos θ) + 4 := by
    nlinarith [mul_nonneg hr.le (sub_nonneg.2 (Real.cos_le_one θ))]
  -- r² - (4 - r cos θ)² = (r(1 + cos θ) - 4)(r(1 - cos θ) + 4)。
  have h2 : (r * Real.sin θ) ^ 2 + 8 * (r * Real.cos θ) - 16 =
      (r * (1 + Real.cos θ) - 4) * (r * (1 - Real.cos θ) + 4) := by
    linear_combination r ^ 2 * hcs
  rw [← sub_nonneg (b := (4 : ℝ)), ← mul_nonneg_iff_of_pos_right h1, ← h2]
  constructor <;> intro h <;> linarith

/-- γ = r(cos θ + i sin θ)（r > 0）のとき，1/γ の実部は cos θ/r。 -/
theorem one_div_re_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (1 / ((r : ℂ) * (Real.cos θ + Real.sin θ * I))).re = Real.cos θ / r := by
  rw [one_div_re]
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
    sub_zero, zero_mul, add_zero, zero_add]
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ]
  field_simp

/-- r > 0，r(1 + c) ≥ 4 のとき 1/r ≤ (1 + c)/4。 -/
theorem one_div_le {r c : ℝ} (hr : 0 < r) (h : 4 ≤ r * (1 + c)) : 1 / r ≤ (1 + c) / 4 := by
  rw [div_le_div_iff₀ hr four_pos]
  linarith

/-- r > 0，c ≤ 1，r(1 + c) ≥ 4 のとき，c/r ≤ 1/2（c ≥ 0 なら c/r ≤ c(1 + c)/4 ≤ 1/2）。 -/
theorem div_le_half {r c : ℝ} (hr : 0 < r) (hc : c ≤ 1) (h : 4 ≤ r * (1 + c)) :
    c / r ≤ 1 / 2 := by
  rcases le_total c 0 with h0 | h0
  · exact (div_nonpos_of_nonpos_of_nonneg h0 hr.le).trans (by norm_num)
  calc c / r = c * (1 / r) := by ring
    _ ≤ c * ((1 + c) / 4) := mul_le_mul_of_nonneg_left (one_div_le hr h) h0
    _ ≤ 1 / 2 := by nlinarith

/-- r > 0，r(1 + c) ≥ 4 のとき，c/r ≥ -1/16
（c < 0 なら c/r ≥ c(1 + c)/4 = ((c + 1/2)² - 1/4)/4 ≥ -1/16）。 -/
theorem neg_le_div {r c : ℝ} (hr : 0 < r) (h : 4 ≤ r * (1 + c)) : -1 / 16 ≤ c / r := by
  rcases le_total 0 c with h0 | h0
  · exact (show (-1 / 16 : ℝ) ≤ 0 by norm_num).trans (div_nonneg h0 hr.le)
  calc -1 / 16 ≤ ((c + 1 / 2) ^ 2 - 1 / 4) / 4 := by linarith [sq_nonneg (c + 1 / 2)]
    _ = c * ((1 + c) / 4) := by ring
    _ ≤ c * (1 / r) := mul_le_mul_of_nonpos_left (one_div_le hr h) h0
    _ = c / r := by ring

/-- 領域外の γ は，r > 0，r(1 + cos θ) ≥ 4 を満たす r, θ で γ = r(cos θ + i sin θ) と書ける。 -/
theorem exists_polar {γ : ℂ} (hγ : γ ∉ region) :
    ∃ r θ : ℝ, 0 < r ∧ 4 ≤ r * (1 + Real.cos θ) ∧
      γ = (r : ℂ) * (Real.cos θ + Real.sin θ * I) := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    rw [not_mem_region] at hγ
    norm_num at hγ
  obtain ⟨θ, -, -, h⟩ := NyushiMath.exists_eq_polar_zero γ
  have hr : 0 < ‖γ‖ := norm_pos_iff.2 h0
  exact ⟨‖γ‖, θ, hr, (not_mem_region_iff hr θ).1 (h ▸ hγ), h⟩

/-- (3) 別解（極座標）：γ が (2) の範囲に属さないとき，1/γ の実部の最大値は 1/2，最小値は -1/16
（最大は r = 2，θ = 0，最小は r = 8，θ = ±2π/3 のとき）。 -/
theorem part3 :
    IsGreatest {x | ∃ γ ∉ region, (1 / γ).re = x} (1 / 2) ∧
      IsLeast {x | ∃ γ ∉ region, (1 / γ).re = x} (-1 / 16) := by
  refine ⟨⟨⟨_, (not_mem_region_iff two_pos 0).2 ?_, ?_⟩, ?_⟩,
    ⟨⟨_, (not_mem_region_iff (by norm_num : (0 : ℝ) < 8) (2 * Real.pi / 3)).2 ?_, ?_⟩, ?_⟩⟩
  · rw [Real.cos_zero]
    norm_num
  · rw [one_div_re_polar two_pos, Real.cos_zero]
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨r, θ, hr, h, rfl⟩ := exists_polar hγ
    rw [one_div_re_polar hr]
    exact div_le_half hr (Real.cos_le_one θ) h
  · rw [NyushiMath.cos_two_pi_div_three]
    norm_num
  · rw [one_div_re_polar (by norm_num), NyushiMath.cos_two_pi_div_three]
    norm_num
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨r, θ, hr, h, rfl⟩ := exists_polar hγ
    rw [one_div_re_polar hr]
    exact neg_le_div hr h

end Alt.PolarCoordinates

end NyushiMath.Tokyo.Y2025.Science.Problem06
