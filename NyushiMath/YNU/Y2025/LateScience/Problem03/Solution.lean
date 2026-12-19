module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateScience.Problem03

open Complex Real

/-- 図形 C：√2|z| = |z + √2 i| をみたす複素数 z 全体。 -/
noncomputable def C : Set ℂ := {z | √2 * ‖z‖ = ‖z + √2 * I‖}

/-- C 上にある複素数 z に対して w = z + 2/z。 -/
noncomputable def w (z : ℂ) : ℂ := z + 2 / z

/-- (1) √2|z| = |z + √2 i| は，両辺を2乗して整理すると |z - √2 i| = 2 と同値。 -/
theorem mem_C_iff (z : ℂ) : z ∈ C ↔ ‖z - √2 * I‖ = 2 := by
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have h2 : ‖z + √2 * I‖ ^ 2 = z.re ^ 2 + (z.im + √2) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; ring
  have h3 : ‖z - √2 * I‖ ^ 2 = z.re ^ 2 + (z.im - √2) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; ring
  constructor
  · intro h
    have h4 : (√2 * ‖z‖) ^ 2 = ‖z + √2 * I‖ ^ 2 := by
      rw [show √2 * ‖z‖ = ‖z + √2 * I‖ from h]
    rw [mul_pow, hs, h1, h2] at h4
    have h5 : ‖z - √2 * I‖ ^ 2 = 2 ^ 2 := by rw [h3]; nlinarith
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h5
  · intro h
    change √2 * ‖z‖ = ‖z + √2 * I‖
    apply (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1
    rw [h] at h3
    rw [mul_pow, hs, h1, h2]
    nlinarith

/-- (1) C は中心 √2 i，半径 2 の円である。 -/
theorem part1 : C = Metric.sphere (√2 * I) 2 := by
  ext z
  rw [mem_C_iff, Metric.mem_sphere, Complex.dist_eq]

/-- (2) z = x + yi（x, y は実数）とおくと，(1) より C 上で x² + y² = 2√2 y + 2。 -/
theorem re_sq_add_im_sq {z : ℂ} (hz : z ∈ C) : z.re ^ 2 + z.im ^ 2 = 2 * √2 * z.im + 2 := by
  have h := (mem_C_iff z).1 hz
  have h3 : ‖z - √2 * I‖ ^ 2 = z.re ^ 2 + (z.im - √2) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; ring
  rw [h] at h3
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- C 上の z は 0 でない（z = 0 は √2|z| = |z + √2 i| をみたさない）。 -/
theorem ne_zero_of_mem_C {z : ℂ} (hz : z ∈ C) : z ≠ 0 := by
  rintro rfl
  have h : √2 * ‖(0 : ℂ)‖ = ‖0 + √2 * I‖ := hz
  simp only [norm_zero, mul_zero, zero_add, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_eq_abs] at h
  exact absurd h (by positivity)

/-- C 上で √2 y + 1 > 0（z ≠ 0 なので 2(√2 y + 1) = x² + y² > 0）。 -/
theorem sqrt_two_mul_im_add_one_pos {z : ℂ} (hz : z ∈ C) : 0 < √2 * z.im + 1 := by
  have hpos := normSq_pos.2 (ne_zero_of_mem_C hz)
  rw [normSq_apply] at hpos
  linarith [re_sq_add_im_sq hz]

/-- (2) C 上で 2/z = x/(√2 y + 1) - y/(√2 y + 1) i なので，
w = (x + x/(√2 y + 1)) + (y - y/(√2 y + 1)) i。 -/
theorem w_eq {z : ℂ} (hz : z ∈ C) :
    w z = ((z.re + z.re / (√2 * z.im + 1) : ℝ) : ℂ) +
      ((z.im - z.im / (√2 * z.im + 1) : ℝ) : ℂ) * I := by
  have ha := sqrt_two_mul_im_add_one_pos hz
  have hn : normSq z = 2 * (√2 * z.im + 1) := by
    rw [normSq_apply]; linear_combination re_sq_add_im_sq hz
  apply Complex.ext
  · simp only [w, add_re, div_re, hn, ofReal_re, mul_re, I_re, I_im, ofReal_im, re_ofNat,
      im_ofNat]
    field_simp
    ring
  · simp only [w, add_im, div_im, hn, ofReal_re, mul_im, I_re, I_im, ofReal_im, re_ofNat,
      im_ofNat]
    field_simp
    ring

/-- (2) |w|² = (x + x/(√2 y + 1))² + (y - y/(√2 y + 1))² = 8。 -/
theorem norm_w_sq {z : ℂ} (hz : z ∈ C) : ‖w z‖ ^ 2 = 8 := by
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have ha := sqrt_two_mul_im_add_one_pos hz
  have hx := re_sq_add_im_sq hz
  rw [Complex.sq_norm, normSq_apply, w_eq hz]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  field_simp
  linear_combination (√2 * z.im + 2) ^ 2 * hx + (2 * √2 * z.im ^ 3 + 2 * z.im ^ 2) * hs

/-- (2) C 上の z について |w| = 2√2。 -/
theorem part2 : ∀ z ∈ C, ‖w z‖ = 2 * √2 := by
  intro z hz
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1
  rw [norm_w_sq hz, mul_pow, hs]
  norm_num

/-- (3) w の虚部は v = f(y) = y - y/(√2 y + 1)。 -/
theorem im_w {z : ℂ} (hz : z ∈ C) : (w z).im = z.im - z.im / (√2 * z.im + 1) := by
  rw [w_eq hz]
  simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
  ring

/-- (3) C 上で y は √2 - 2 ≦ y ≦ √2 + 2 の範囲にある（(y - √2)² = 4 - x² ≦ 4）。 -/
theorem im_mem_Icc {z : ℂ} (hz : z ∈ C) : z.im ∈ Set.Icc (√2 - 2) (√2 + 2) := by
  have hx := re_sq_add_im_sq hz
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h4 : (z.im - √2) ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg z.re]
  have := abs_le_of_sq_le_sq' h4 (by norm_num)
  constructor <;> linarith [this.1, this.2]

/-- (3) √2 - 2 ≦ y ≦ √2 + 2 の各 y に対し，虚部が y である C 上の点がある
（x = √(4 - (y - √2)²) とすればよい）。 -/
theorem exists_mem_C_im_eq {y : ℝ} (hy : y ∈ Set.Icc (√2 - 2) (√2 + 2)) :
    ∃ z ∈ C, z.im = y := by
  have h4 : 0 ≤ 4 - (y - √2) ^ 2 := by nlinarith [hy.1, hy.2]
  refine ⟨⟨√(4 - (y - √2) ^ 2), y⟩, (mem_C_iff _).2 ?_, rfl⟩
  apply (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1
  rw [Complex.sq_norm, normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  nlinarith [sq_sqrt h4]

/-- y ≧ √2 - 2 のとき √2 y + 1 > 0（√2 y + 1 ≧ 3 - 2√2 > 0）。 -/
theorem sqrt_two_mul_add_one_pos {y : ℝ} (hy : √2 - 2 ≤ y) : 0 < √2 * y + 1 := by
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2 : √2 < 3 / 2 := by nlinarith [sqrt_nonneg 2]
  nlinarith [sqrt_nonneg 2]

/-- (3) f(y) = y - y/(√2 y + 1) の導関数は f'(y) = 1 - 1/(√2 y + 1)²。 -/
theorem hasDerivAt_f {y : ℝ} (hy : √2 * y + 1 ≠ 0) :
    HasDerivAt (fun y ↦ y - y / (√2 * y + 1)) (1 - 1 / (√2 * y + 1) ^ 2) y := by
  have h1 : HasDerivAt (fun y ↦ √2 * y + 1) √2 y := by
    simpa using ((hasDerivAt_id' y).const_mul √2).add_const 1
  have h2 := (hasDerivAt_id' y).div h1 hy
  convert (hasDerivAt_id' y).sub h2 using 1
  field_simp
  ring

/-- (3) √2 - 2 ≦ y ≦ 0 で f'(y) ≦ 0 なので f は減少。 -/
theorem antitoneOn_f : AntitoneOn (fun y ↦ y - y / (√2 * y + 1)) (Set.Icc (√2 - 2) 0) := by
  have hc : ContinuousOn (fun y ↦ y - y / (√2 * y + 1)) (Set.Icc (√2 - 2) 0) := by
    intro y hy
    exact (hasDerivAt_f (sqrt_two_mul_add_one_pos hy.1).ne').continuousAt.continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_f (sqrt_two_mul_add_one_pos hy.1.le).ne').differentiableAt
      |>.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have ha := sqrt_two_mul_add_one_pos hy.1.le
    have ha1 : √2 * y + 1 < 1 := by
      nlinarith [sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num), hy.2]
    rw [(hasDerivAt_f ha.ne').deriv, sub_nonpos, le_div_iff₀ (by positivity)]
    nlinarith

/-- (3) 0 ≦ y ≦ √2 + 2 で f'(y) ≧ 0 なので f は増加。 -/
theorem monotoneOn_f : MonotoneOn (fun y ↦ y - y / (√2 * y + 1)) (Set.Icc 0 (√2 + 2)) := by
  have hpos : ∀ y : ℝ, 0 ≤ y → 0 < √2 * y + 1 := fun y hy ↦ by positivity
  have hc : ContinuousOn (fun y ↦ y - y / (√2 * y + 1)) (Set.Icc 0 (√2 + 2)) := by
    intro y hy
    exact (hasDerivAt_f (hpos y hy.1).ne').continuousAt.continuousWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_f (hpos y hy.1.le).ne').differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have ha1 : 1 < √2 * y + 1 := by
      nlinarith [sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num), hy.1]
    rw [(hasDerivAt_f (hpos y hy.1.le).ne').deriv, sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith

/-- (3) 増減表の値：f(√2 - 2) = 2√2，f(0) = 0，f(√2 + 2) = 2√2。 -/
theorem f_values : (√2 - 2) - (√2 - 2) / (√2 * (√2 - 2) + 1) = 2 * √2 ∧
    (0 : ℝ) - 0 / (√2 * 0 + 1) = 0 ∧
    (√2 + 2) - (√2 + 2) / (√2 * (√2 + 2) + 1) = 2 * √2 := by
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2 : √2 < 3 / 2 := by nlinarith [sqrt_nonneg 2]
  have h1 : √2 * (√2 - 2) + 1 ≠ 0 := by nlinarith [sqrt_nonneg 2]
  have h3 : √2 * (√2 + 2) + 1 ≠ 0 := by nlinarith [sqrt_nonneg 2]
  refine ⟨?_, by simp, ?_⟩
  · field_simp
    linear_combination (-√2) * hs
  · field_simp
    linear_combination (-√2) * hs

/-- (3) z が C 上を動くとき，w の虚部がとりうる値の範囲は 0 以上 2√2 以下。 -/
theorem part3 : (fun z ↦ (w z).im) '' C = Set.Icc 0 (2 * √2) := by
  obtain ⟨hl, h0, hr⟩ := f_values
  have hs2 : √2 < 2 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hy := im_mem_Icc hz
    simp only [im_w hz]
    rcases le_total z.im 0 with h | h
    · -- √2 - 2 ≦ y ≦ 0 では f は減少
      constructor
      · rw [← h0]
        exact antitoneOn_f ⟨hy.1, h⟩ ⟨by linarith, le_rfl⟩ h
      · rw [← hl]
        exact antitoneOn_f ⟨le_rfl, by linarith⟩ ⟨hy.1, h⟩ hy.1
    · -- 0 ≦ y ≦ √2 + 2 では f は増加
      constructor
      · rw [← h0]
        exact monotoneOn_f ⟨le_rfl, by positivity⟩ ⟨h, hy.2⟩ h
      · rw [← hr]
        exact monotoneOn_f ⟨h, hy.2⟩ ⟨by positivity, le_rfl⟩ hy.2
  · intro hv
    -- f は 0 ≦ y ≦ √2 + 2 で連続で，f(0) = 0，f(√2 + 2) = 2√2
    have hc : ContinuousOn (fun y ↦ y - y / (√2 * y + 1)) (Set.Icc 0 (√2 + 2)) := by
      intro y hy
      have : 0 < √2 * y + 1 := by have := hy.1; positivity
      exact (hasDerivAt_f this.ne').continuousAt.continuousWithinAt
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc (by positivity) hc (by rw [h0, hr]; exact hv)
    obtain ⟨z, hz, hzy⟩ := exists_mem_C_im_eq ⟨by linarith [hy.1], hy.2⟩
    exact ⟨z, hz, by simp only [im_w hz, hzy]; exact hfy⟩

namespace Alt.Polar

/-- z = r(cos θ + i sin θ)（r = |z| > 0，θ = arg z）とおくと，
w = (r + 2/r) cos θ + (r - 2/r) sin θ · i。 -/
theorem w_eq_polar {z : ℂ} (hz : z ≠ 0) :
    w z = (((‖z‖ + 2 / ‖z‖) * Real.cos (arg z) : ℝ) : ℂ) +
      (((‖z‖ - 2 / ‖z‖) * Real.sin (arg z) : ℝ) : ℂ) * I := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hn : normSq z = ‖z‖ ^ 2 := (Complex.sq_norm z).symm
  have hre : z.re = ‖z‖ * Real.cos (arg z) := (norm_mul_cos_arg z).symm
  have him : z.im = ‖z‖ * Real.sin (arg z) := (norm_mul_sin_arg z).symm
  apply Complex.ext
  · simp only [w, add_re, div_re, hn, ofReal_re, mul_re, I_re, I_im, ofReal_im, re_ofNat,
      im_ofNat]
    rw [hre]
    field_simp
    ring
  · simp only [w, add_im, div_im, hn, ofReal_re, mul_im, I_re, I_im, ofReal_im, re_ofNat,
      im_ofNat]
    rw [him]
    field_simp
    ring

/-- C 上で r² = 2√2 r sin θ + 2 なので，r - 2/r = 2√2 sin θ。 -/
theorem norm_sub_two_div {z : ℂ} (hz : z ∈ C) :
    ‖z‖ - 2 / ‖z‖ = 2 * √2 * Real.sin (arg z) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_mem_C hz)
  have h := re_sq_add_im_sq hz
  have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have him : z.im = ‖z‖ * Real.sin (arg z) := (norm_mul_sin_arg z).symm
  rw [h1, him] at h
  field_simp
  linear_combination h

/-- C 上で Im w = (r - 2/r) sin θ = 2√2 sin² θ。 -/
theorem im_w_eq {z : ℂ} (hz : z ∈ C) : (w z).im = 2 * √2 * Real.sin (arg z) ^ 2 := by
  rw [w_eq_polar (ne_zero_of_mem_C hz)]
  simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
  rw [norm_sub_two_div hz]
  ring

/-- (2) 別解（極形式）：|w|² = (r + 2/r)² cos² θ + (r - 2/r)² sin² θ
= (r - 2/r)² + 8 cos² θ = 8 sin² θ + 8 cos² θ = 8。 -/
theorem part2 : ∀ z ∈ C, ‖w z‖ = 2 * √2 := by
  intro z hz
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hr : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_mem_C hz)
  have h := norm_sub_two_div hz
  have hp : (‖z‖ + 2 / ‖z‖) ^ 2 = (‖z‖ - 2 / ‖z‖) ^ 2 + 8 := by field_simp; ring
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1
  rw [Complex.sq_norm, normSq_apply, w_eq_polar (ne_zero_of_mem_C hz)]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  rw [h] at hp ⊢
  linear_combination Real.cos (arg z) ^ 2 * hp +
    (8 + 8 * Real.sin (arg z) ^ 2) * Real.sin_sq_add_cos_sq (arg z) +
    (4 * Real.sin (arg z) ^ 2 * (Real.sin (arg z) ^ 2 + Real.cos (arg z) ^ 2) - 4) * hs

/-- 0 ≦ s ≦ 1 に対し，原点を端点とし偏角の正弦が s である半直線は C と交わる
（r = √2 s + √(2s² + 2)，c = √(1 - s²) として z = r(c + si) をとる）。 -/
theorem exists_mem_C_sin_arg_eq {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    ∃ z ∈ C, Real.sin (arg z) = s := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hc : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hq : 0 ≤ 2 * s ^ 2 + 2 := by positivity
  set c := √(1 - s ^ 2) with hcdef
  set r := √2 * s + √(2 * s ^ 2 + 2) with hrdef
  have hc2 : c ^ 2 = 1 - s ^ 2 := sq_sqrt hc
  have hq2 : √(2 * s ^ 2 + 2) ^ 2 = 2 * s ^ 2 + 2 := sq_sqrt hq
  have hr : 0 < r := by
    have : 0 < √(2 * s ^ 2 + 2) := sqrt_pos.2 (by positivity)
    have := hs.1
    positivity
  have hrr : r ^ 2 - 2 * √2 * r * s - 2 = 0 := by
    rw [hrdef]; linear_combination hq2 - s ^ 2 * h2
  let z : ℂ := ⟨r * c, r * s⟩
  have hnz : ‖z‖ = r := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    rw [show (r * c) ^ 2 + (r * s) ^ 2 = r ^ 2 by
      show (r * c) ^ 2 + (r * s) ^ 2 = r ^ 2; rw [mul_pow, hc2]; ring]
    exact sqrt_sq hr.le
  refine ⟨z, (mem_C_iff z).2 ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1
    rw [Complex.sq_norm, normSq_apply]
    simp only [z, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination r ^ 2 * hc2 + hrr + h2
  · rw [Complex.sin_arg, hnz]
    change r * s / r = s
    field_simp

/-- (3) 別解（極形式）：Im w = 2√2 sin² θ で，原点は C の内部にあるので θ はすべての値をとり，
sin² θ は 0 以上 1 以下のすべての値をとる。 -/
theorem part3 : (fun z ↦ (w z).im) '' C = Set.Icc 0 (2 * √2) := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [im_w_eq hz]
    have := Real.sin_sq_le_one (arg z)
    constructor
    · positivity
    · nlinarith [sqrt_nonneg 2]
  · intro hv
    have h22 : (0 : ℝ) < 2 * √2 := by positivity
    have h0 : 0 ≤ v / (2 * √2) := div_nonneg hv.1 h22.le
    have h1 : v / (2 * √2) ≤ 1 := (div_le_one h22).2 hv.2
    obtain ⟨z, hz, hsz⟩ := exists_mem_C_sin_arg_eq (s := √(v / (2 * √2)))
      ⟨sqrt_nonneg _, sqrt_le_one.2 h1⟩
    refine ⟨z, hz, ?_⟩
    simp only [im_w_eq hz, hsz, sq_sqrt h0]
    field_simp

end Alt.Polar

end NyushiMath.YNU.Y2025.LateScience.Problem03
