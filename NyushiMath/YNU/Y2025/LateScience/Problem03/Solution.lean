module

public import Mathlib
import NyushiMath.Lib.Apollonius
import NyushiMath.Lib.ComplexPlane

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

/-- (1) √2|z| = |z + √2 i| は |z - √2 i| = 2 と同値（アポロニウスの円）。 -/
theorem mem_C_iff (z : ℂ) : z ∈ C ↔ ‖z - √2 * I‖ = 2 := by
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  -- |z - (-√2 i)| = √2|z - 0| を満たす点 z 全体はアポロニウスの円：中心 -√2 i/(1 - 2) = √2 i，
  -- 半径 √2·|-√2 i|/|1 - 2| = 2
  have h := congrArg (z ∈ ·) (NyushiMath.setOf_norm_sub_eq_mul_norm_sub (k := √2) (by positivity)
    (by norm_num) (-(√2 * I)) 0)
  simp only [Set.mem_ofPred_eq, sub_zero, mul_zero, sub_neg_eq_add, ← Complex.ofReal_pow, hs,
    norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, mul_one] at h
  norm_num at h
  rw [C, Set.mem_ofPred_eq, eq_comm, h, abs_of_pos (by positivity), ← sq, hs]

/-- (1) C は中心 √2 i，半径 2 の円である。 -/
theorem part1 : C = Metric.sphere (√2 * I) 2 := by
  ext z
  rw [mem_C_iff, Metric.mem_sphere, Complex.dist_eq]

/-- (2) z = x + yi（x, y は実数）とおくと，(1) より C 上で x² + y² = 2√2 y + 2。 -/
theorem re_sq_add_im_sq {z : ℂ} (hz : z ∈ C) : z.re ^ 2 + z.im ^ 2 = 2 * √2 * z.im + 2 := by
  have h := (mem_C_iff z).1 hz
  have h3 : ‖z - √2 * I‖ ^ 2 = z.re ^ 2 + (z.im - √2) ^ 2 := by
    rw [NyushiMath.norm_sq_eq_complex]; simp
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

namespace Alt.InscribedAngle

-- ℂ を実平面とみて向き付きの角を使う
attribute [local instance] Complex.finrank_real_complex_fact

/-- C は中心 c = √2 i の円で ±√2 を通り，弦を見込む中心角（c から見て -√2 から √2 までの角）は
π/2 だから，円周角の定理より，±√2 以外の C 上の点 z から見て -√2 から √2 までの角の 2 倍は
π/2。 -/
theorem two_zsmul_oangle {z : ℂ} (hz : z ∈ C) (h₁ : z ≠ √2) (h₂ : z ≠ -√2) :
    (2 : ℤ) • Complex.orientation.oangle (-√2 - z) (√2 - z) = ((π / 2 : ℝ) : Real.Angle) := by
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hnorm : ∀ x : ℝ, x ^ 2 = 2 → ‖(x : ℂ) - √2 * I‖ = 2 := fun x hx ↦ by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1
    rw [Complex.sq_norm, normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination hx + hs
  have hn₁ : ‖(√2 : ℂ) - √2 * I‖ = 2 := hnorm _ hs
  have hn₂ : ‖-(√2 : ℂ) - √2 * I‖ = 2 := by
    have := hnorm (-√2) (by rw [neg_sq, hs])
    rwa [ofReal_neg] at this
  have hn := (mem_C_iff z).1 hz
  have h := Complex.orientation.oangle_eq_two_zsmul_oangle_sub_of_norm_eq
    (x := z - √2 * I) (y := -√2 - √2 * I) (z := √2 - √2 * I)
    (by simpa using h₂) (by simpa using h₁) (by rw [hn, hn₂]) (by rw [hn, hn₁])
  simp only [sub_sub_sub_cancel_right] at h
  rw [← h, Complex.oangle]
  congr 1
  rw [Complex.arg_eq_pi_div_two_iff]
  constructor
  · simp
  · simp

/-- ±√2 以外の C 上の z について，(z - √2)/(z + √2) の偏角の 2 倍は π/2（偏角は π/4 か -3π/4）
だから，{(z - √2)/(z + √2)}² の偏角は π/2。 -/
theorem arg_sq_eq {z : ℂ} (hz : z ∈ C) (h₁ : z ≠ √2) (h₂ : z ≠ -√2) :
    arg (((z - √2) / (z + √2)) ^ 2) = π / 2 := by
  have h := two_zsmul_oangle hz h₁ h₂
  have h₁' : z - √2 ≠ 0 := sub_ne_zero.2 h₁
  have h₂' : z + √2 ≠ 0 := by rwa [← sub_neg_eq_add, sub_ne_zero]
  -- (z - √2)/(z + √2) は conj(-√2 - z)(√2 - z) の正の実数倍
  have hq : (z - √2) / (z + √2) =
      (((normSq (z + √2))⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (-√2 - z) * (√2 - z)) := by
    rw [div_eq_mul_inv, Complex.inv_def,
      show (-√2 - z : ℂ) = -(z + √2) by ring, map_neg]
    ring
  rw [Complex.oangle, ← Complex.arg_ofReal_mul (inv_pos.2 (normSq_pos.2 h₂')), ← hq, two_zsmul,
    ← Complex.arg_mul_coe_angle (div_ne_zero h₁' h₂') (div_ne_zero h₁' h₂'), ← sq] at h
  rw [← Complex.arg_coe_angle_toReal_eq_arg, h, Real.Angle.toReal_pi_div_two]

/-- z ≠ 0，z ≠ -√2 のとき，w + 2√2 = (z + √2)²/z ≠ 0。 -/
theorem w_add_ne_zero {z : ℂ} (hz : z ≠ 0) (h : z ≠ -√2) : w z + (2 * √2 : ℝ) ≠ 0 := by
  have hs : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h' : z + √2 ≠ 0 := by rwa [← sub_neg_eq_add, sub_ne_zero]
  have e : w z + (2 * √2 : ℝ) = (z + √2) ^ 2 / z := by
    rw [w]
    push_cast
    field_simp
    linear_combination -hs
  rw [e]
  exact div_ne_zero (pow_ne_zero 2 h') hz

/-- (w - 2√2)/(w + 2√2) = {(z - √2)/(z + √2)}²：z + 2/z ∓ 2√2 = (z ∓ √2)²/z による。 -/
theorem w_sub_div_w_add {z : ℂ} (hz : z ≠ 0) (h : z ≠ -√2) :
    (w z - (2 * √2 : ℝ)) / (w z + (2 * √2 : ℝ)) = ((z - √2) / (z + √2)) ^ 2 := by
  have hs : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h' : z + √2 ≠ 0 := by rwa [← sub_neg_eq_add, sub_ne_zero]
  have e₁ : w z - (2 * √2 : ℝ) = (z - √2) ^ 2 / z := by
    rw [w]
    push_cast
    field_simp
    linear_combination -hs
  have e₂ : w z + (2 * √2 : ℝ) = (z + √2) ^ 2 / z := by
    rw [w]
    push_cast
    field_simp
    linear_combination -hs
  rw [e₁, e₂, div_div_div_cancel_right₀ hz, div_pow]

/-- a > 0，w ≠ -a のとき，(w - a)/(w + a) の偏角が π/2 になるのは，w が，±a を直径の両端とする円の
上半分（両端を除く）にあるとき（円周角が直角）。 -/
theorem arg_sub_div_add_eq_iff {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w ≠ -a) :
    arg ((w - a) / (w + a)) = π / 2 ↔ ‖w‖ = a ∧ 0 < w.im := by
  have hn : 0 < normSq (w + a) :=
    normSq_pos.2 (by rwa [← sub_neg_eq_add, sub_ne_zero])
  have hre : ((w - a) / (w + a)).re = (‖w‖ ^ 2 - a ^ 2) / normSq (w + a) := by
    rw [div_re, ← add_div, Complex.sq_norm, normSq_apply w]
    simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im]
    ring
  have him : ((w - a) / (w + a)).im = 2 * a * w.im / normSq (w + a) := by
    rw [div_im, ← sub_div]
    simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im]
    ring
  rw [Complex.arg_eq_pi_div_two_iff, hre, him, div_eq_zero_iff, or_iff_left hn.ne',
    div_pos_iff_of_pos_right hn, sub_eq_zero, pow_left_inj₀ (norm_nonneg _) ha.le two_ne_zero,
    mul_pos_iff_of_pos_left (by positivity)]

/-- z = ±√2 のとき w = ±2√2（複号同順）。 -/
theorem w_sqrt_two : w √2 = (2 * √2 : ℝ) ∧ w (-√2) = -(2 * √2 : ℝ) := by
  have hs : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)).ne'
  constructor
  · rw [w]
    push_cast
    field_simp
    linear_combination -hs
  · rw [w]
    push_cast
    field_simp
    linear_combination hs

/-- z が C 上を動くとき，w は ±2√2 を直径の両端とする円の上半分（両端を含む）にある。 -/
theorem w_mem_semicircle {z : ℂ} (hz : z ∈ C) : ‖w z‖ = 2 * √2 ∧ 0 ≤ (w z).im := by
  have ha : 0 < 2 * √2 := by positivity
  by_cases h₁ : z = √2
  · rw [h₁, w_sqrt_two.1, Complex.norm_real, Real.norm_of_nonneg ha.le, ofReal_im]
    exact ⟨rfl, le_rfl⟩
  by_cases h₂ : z = -√2
  · rw [h₂, w_sqrt_two.2, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le, neg_im,
      ofReal_im, neg_zero]
    exact ⟨rfl, le_rfl⟩
  have h := arg_sq_eq hz h₁ h₂
  have hw : w z ≠ -(2 * √2 : ℝ) := fun hw ↦
    w_add_ne_zero (ne_zero_of_mem_C hz) h₂ (by rw [hw, neg_add_cancel])
  rw [← w_sub_div_w_add (ne_zero_of_mem_C hz) h₂, arg_sub_div_add_eq_iff ha hw] at h
  exact ⟨h.1, h.2.le⟩

/-- (2) 別解（円周角）：C 上の z について |w| = 2√2。 -/
theorem part2 : ∀ z ∈ C, ‖w z‖ = 2 * √2 := fun _ hz ↦ (w_mem_semicircle hz).1

/-- t > 0，u = t(1 + i) のとき，(z - √2)/(z + √2) = u となる z = √2(1 + u)/(1 - u) は C 上にある：
z - √2 i = √2(1 + i)(u - i)/(1 - u) で，|u - i| = |u - 1|。 -/
theorem mem_C_of_smul {t : ℝ} (ht : 0 < t) :
    √2 * (1 + t * (1 + I)) / (1 - t * (1 + I)) ∈ C := by
  have h0 : 1 - (t : ℂ) * (1 + I) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [sub_im, one_im, mul_im, ofReal_re, add_im, I_im, zero_add, mul_one, ofReal_im,
      add_re, one_re, I_re, add_zero, zero_sub, zero_im, neg_eq_zero] at this
    exact ht.ne' this
  have e : √2 * (1 + t * (1 + I)) / (1 - t * (1 + I)) - √2 * I =
      √2 * ((1 + I) * (t * (1 + I) - I)) / (1 - t * (1 + I)) := by
    field_simp
    linear_combination I_sq
  have h₁ : ‖(1 + I : ℂ)‖ = √2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  have h₂ : ‖t * (1 + I) - I‖ = ‖1 - t * (1 + I)‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp
    ring
  rw [mem_C_iff, e, norm_div, norm_mul, norm_mul, h₁, h₂, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg 2), ← mul_assoc, mul_self_sqrt (by norm_num),
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h0)]

/-- 逆に，±2√2 を直径の両端とする円の上半分（両端を除く）の点 W は，C 上のある z に対する w になる：
(W - 2√2)/(W + 2√2) = si（s > 0）なので，u = √(s/2)(1 + i) とおくと u² = si で，
(z - √2)/(z + √2) = u となる z をとればよい。 -/
theorem exists_w_eq {W : ℂ} (hW : ‖W‖ = 2 * √2) (him : 0 < W.im) : ∃ z ∈ C, w z = W := by
  have ha : 0 < 2 * √2 := by positivity
  have hW' : W ≠ -(2 * √2 : ℝ) := by
    rintro rfl
    simp at him
  have hW'' : W + (2 * √2 : ℝ) ≠ 0 := by rwa [← sub_neg_eq_add, sub_ne_zero]
  obtain ⟨hre, hs⟩ := Complex.arg_eq_pi_div_two_iff.1
    ((arg_sub_div_add_eq_iff ha hW').2 ⟨hW, him⟩)
  set q := (W - (2 * √2 : ℝ)) / (W + (2 * √2 : ℝ)) with hq
  have ht : 0 < √(q.im / 2) := sqrt_pos.2 (by positivity)
  have hz := mem_C_of_smul ht
  refine ⟨_, hz, ?_⟩
  set u : ℂ := √(q.im / 2) * (1 + I) with hu
  have huq : u ^ 2 = q := by
    have h2 : (√(q.im / 2) : ℂ) ^ 2 = (q.im / 2 : ℝ) := by
      exact_mod_cast sq_sqrt (show 0 ≤ q.im / 2 by positivity)
    have hq' : q = q.im * I := by
      apply Complex.ext <;> simp [hre]
    rw [hu, mul_pow, h2]
    conv_rhs => rw [hq']
    push_cast
    linear_combination (q.im / 2 : ℂ) * I_sq
  have hu1 : 1 - u ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [hu, sub_im, one_im, mul_im, ofReal_re, ofReal_im, add_im, I_im,
      zero_im] at this
    linarith
  have hs2 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h20 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)).ne'
  -- (z - √2)/(z + √2) = u
  have e₁ : √2 * (1 + u) / (1 - u) - √2 = √2 * 2 * u / (1 - u) := by field_simp; ring
  have e₂ : √2 * (1 + u) / (1 - u) + √2 = √2 * 2 / (1 - u) := by field_simp; ring
  have hz2 : √2 * (1 + u) / (1 - u) ≠ -√2 := by
    rw [ne_eq, ← sub_eq_zero, sub_neg_eq_add, e₂]
    exact div_ne_zero (mul_ne_zero h20 two_ne_zero) hu1
  have h := w_sub_div_w_add (ne_zero_of_mem_C hz) hz2
  rw [e₁, e₂, div_div_div_cancel_right₀ hu1,
    mul_div_cancel_left₀ _ (mul_ne_zero h20 two_ne_zero), huq, hq] at h
  -- (w - 2√2)/(w + 2√2) = (W - 2√2)/(W + 2√2) より w = W
  have hw := w_add_ne_zero (ne_zero_of_mem_C hz) hz2
  rw [div_eq_div_iff hw hW''] at h
  have ha' : ((2 * √2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero ha') (by linear_combination h)

/-- (3) 別解（円周角）：w は ±2√2 を直径の両端とする円の上半分（両端を含む）全体を動くので，
Im w のとりうる値の範囲は 0 以上 2√2 以下。 -/
theorem part3 : (fun z ↦ (w z).im) '' C = Set.Icc 0 (2 * √2) := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h₁, h₂⟩ := w_mem_semicircle hz
    exact ⟨h₂, h₁ ▸ Complex.im_le_norm (w z)⟩
  · rintro ⟨h₁, h₂⟩
    rcases h₁.eq_or_lt with rfl | h₁
    · -- v = 0 は z = √2 のとき
      refine ⟨√2, ?_, by simp only [w_sqrt_two.1, ofReal_im]⟩
      rw [mem_C_iff, ← sub_zero (√2 : ℂ), sub_right_comm, sub_zero]
      apply (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1
      rw [Complex.sq_norm, normSq_apply]
      simp
      norm_num
    · -- v > 0 は半円上の点 √(8 - v²) + vi をとる
      have hs : (2 * √2) ^ 2 = 8 := by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
      have h8 : 0 ≤ 8 - v ^ 2 := by
        rw [← hs]
        exact sub_nonneg.2 (pow_le_pow_left₀ h₁.le h₂ 2)
      obtain ⟨z, hz, hw⟩ := exists_w_eq (W := ⟨√(8 - v ^ 2), v⟩) (by
        rw [Complex.norm_eq_sqrt_sq_add_sq, sq_sqrt h8, sub_add_cancel, ← hs,
          sqrt_sq (by positivity)]) h₁
      exact ⟨z, hz, by simp only [hw]⟩

end Alt.InscribedAngle

end NyushiMath.YNU.Y2025.LateScience.Problem03
