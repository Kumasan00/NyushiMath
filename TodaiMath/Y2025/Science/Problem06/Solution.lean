module

public import Mathlib

/-!
# 2025年度入試 理科 第6問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Science/Problem06/README.md)

方針：C 上の z に対し 1/z = 1 + a i（a は実数）と書け，逆に任意の実数 a について
1/(1 + a i) は C 上にある。よって 1/α² + 1/β² = (2 - a² - b²) + 2(a + b) i であり，
a ≠ b のもとでとりうる範囲は (a - b)² > 0 の条件から放物線の左側になる。
-/

@[expose] public section

namespace TodaiMath.Y2025.Science.Problem06

open Complex

/-- 点 1/2 を中心とする半径 1/2 の円周から原点を除いた曲線 C。 -/
def C : Set ℂ := {z | ‖z - 1 / 2‖ = 1 / 2 ∧ z ≠ 0}

/-- C 上の相異なる α, β に対する 1/α² + 1/β² のとりうる範囲。 -/
def region : Set ℂ := {w | ∃ α ∈ C, ∃ β ∈ C, α ≠ β ∧ 1 / α ^ 2 + 1 / β ^ 2 = w}

/-- 円周 |z - 1/2| = 1/2 は x² + y² = x と同値。 -/
theorem norm_sub_half_eq_iff (z : ℂ) : ‖z - 1 / 2‖ = 1 / 2 ↔ z.re ^ 2 + z.im ^ 2 = z.re := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, div_ofNat_re, div_ofNat_im, one_re, one_im]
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

end TodaiMath.Y2025.Science.Problem06
