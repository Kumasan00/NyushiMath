module

public import Mathlib
import NyushiMath.Lib.Apollonius

/-!
# 日本医科大学 2026年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/LateMedicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.LateMedicine.Problem02

open Complex

/-- 円 C₁：複素数平面の原点 O を中心とする半径 √2 の円。 -/
def C₁ : Set ℂ := {z | ‖z‖ = √2}

/-- 点 P(z) に対して定まる点 Q(w)：w = ((-1 + 3i)z + 2i)/(2z + 2)。 -/
noncomputable def w (z : ℂ) : ℂ := ((-1 + 3 * I) * z + 2 * I) / (2 * z + 2)

/-- 図形 C₂：点 P(z) が C₁ 上を動くとき，点 Q(w) が動く図形。 -/
noncomputable def C₂ : Set ℂ := w '' C₁

/-- 複素数 v は実数である。 -/
def IsReal (v : ℂ) : Prop := ∃ x : ℝ, v = x

/-- 複素数 v は純虚数である（0 でない実数 y を用いて v = yi と表される。0 は純虚数でない）。 -/
def IsPurelyImaginary (v : ℂ) : Prop := ∃ y : ℝ, y ≠ 0 ∧ v = y * I

/-- 問2 の対象：w² が実数となる C₁ 上の点 P(z) 全体。 -/
def realPoints : Set ℂ := {z | z ∈ C₁ ∧ IsReal (w z ^ 2)}

/-- 問3 の対象：w² が純虚数となる C₁ 上の点 P(z) 全体。 -/
def imaginaryPoints : Set ℂ := {z | z ∈ C₁ ∧ IsPurelyImaginary (w z ^ 2)}

/-- C₁ 上の点 z では，w の分母 2z + 2 は 0 でない（z = -1 は C₁ 上にない）。 -/
theorem denom_ne_zero {z : ℂ} (hz : z ∈ C₁) : 2 * z + 2 ≠ 0 := by
  intro h
  have hz1 : z = -1 := by linear_combination h / 2
  have h1 : ‖z‖ = √2 := hz
  rw [hz1, norm_neg, norm_one, eq_comm, Real.sqrt_eq_one] at h1
  norm_num at h1

/-- w = ((-1 + 3i)z + 2i)/(2z + 2) を z について解く：分母を払うと z(2w + 1 - 3i) = -2(w - i)。 -/
theorem w_eq_iff {z : ℂ} (hz : z ∈ C₁) (v : ℂ) :
    w z = v ↔ z * (2 * v + 1 - 3 * I) = -2 * (v - I) := by
  rw [w, div_eq_iff (denom_ne_zero hz)]
  constructor <;> intro h <;> linear_combination -h

/-- |z| = √2 に z = -2(w - i)/(2w + 1 - 3i) を代入すると，
点 w が C₂ 上にある条件は 2|w - i| = √2|2w + 1 - 3i|。 -/
theorem mem_C₂_iff (v : ℂ) : v ∈ C₂ ↔ 2 * ‖v - I‖ = √2 * ‖2 * v + 1 - 3 * I‖ := by
  constructor
  · rintro ⟨z, hz, hv⟩
    have h := congrArg norm ((w_eq_iff hz v).1 hv)
    have hz' : ‖z‖ = √2 := hz
    rw [norm_mul, norm_mul, hz', norm_neg, Complex.norm_ofNat] at h
    exact h.symm
  · intro h
    -- 2w + 1 - 3i = 0 なら w = i となり，2i + 1 - 3i = 1 - i ≠ 0 に反する。
    have hd : 2 * v + 1 - 3 * I ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at h
      have hv : v = I := sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
      have := congrArg re h0
      simp [hv] at this
    have hz : -2 * (v - I) / (2 * v + 1 - 3 * I) ∈ C₁ := by
      change ‖_‖ = √2
      rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, h,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hd)]
    exact ⟨_, hz, (w_eq_iff hz v).2 (div_mul_cancel₀ _ hd)⟩

/-- 2|w - i| = √2|2w + 1 - 3i| の両辺を2乗して整理すると，|w - (-1 + 2i)| = 1。 -/
theorem norm_eq_iff (v : ℂ) :
    2 * ‖v - I‖ = √2 * ‖2 * v + 1 - 3 * I‖ ↔ ‖v - (-1 + 2 * I)‖ = 1 := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num), ← sq_eq_sq₀ (norm_nonneg (v - (-1 + 2 * I))) zero_le_one]
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
    neg_re, neg_im, one_re, one_im, I_re, I_im, re_ofNat, im_ofNat]
  constructor <;> intro h <;> linarith

/-- C₂ 上の点 w = x + yi は (x + 1)² + (y - 2)² = 1 を満たす。 -/
theorem circle_eq {v : ℂ} (hv : ‖v - (-1 + 2 * I)‖ = 1) :
    (v.re + 1) ^ 2 + (v.im - 2) ^ 2 = 1 := by
  have h : ‖v - (-1 + 2 * I)‖ ^ 2 = 1 := by rw [hv, one_pow]
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
    neg_re, neg_im, one_re, one_im, I_re, I_im, re_ofNat, im_ofNat] at h
  linarith

/-- 円 |w - (-1 + 2i)| = 1 と虚軸の共有点は 2i のみ。 -/
theorem eq_two_I_of_re_eq_zero {v : ℂ} (hv : ‖v - (-1 + 2 * I)‖ = 1) (h : v.re = 0) :
    v = 2 * I := by
  have hc := circle_eq hv
  rw [h] at hc
  have him : v.im - 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  apply Complex.ext
  · simp [h]
  · simpa using sub_eq_zero.1 him

/-- 円 |w - (-1 + 2i)| = 1 は虚軸に点 2i で接する。 -/
theorem imaginary_axis_inter :
    {v : ℂ | v.re = 0} ∩ {v | ‖v - (-1 + 2 * I)‖ = 1} = {2 * I} := by
  ext v
  constructor
  · rintro ⟨h, hv⟩
    exact eq_two_I_of_re_eq_zero hv h
  · rintro rfl
    refine ⟨by simp, ?_⟩
    change ‖2 * I - (-1 + 2 * I)‖ = 1
    rw [show 2 * I - (-1 + 2 * I) = 1 by ring, norm_one]

/-- 問1 C₂ は点 -1 + 2i を中心とする半径 1 の円であり，虚軸に点 2i で接する。 -/
theorem part1 : C₂ = {v | ‖v - (-1 + 2 * I)‖ = 1} ∧ {v : ℂ | v.re = 0} ∩ C₂ = {2 * I} := by
  have h : C₂ = {v | ‖v - (-1 + 2 * I)‖ = 1} :=
    Set.ext fun v ↦ (mem_C₂_iff v).trans (norm_eq_iff v)
  exact ⟨h, h ▸ imaginary_axis_inter⟩

/-- 問1 より，C₁ 上の点 z に対して |w - (-1 + 2i)| = 1。 -/
theorem norm_w_sub {z : ℂ} (hz : z ∈ C₁) : ‖w z - (-1 + 2 * I)‖ = 1 :=
  part1.1.subset ⟨z, hz, rfl⟩

/-- z = x + yi が C₁ 上にある条件は x² + y² = 2。 -/
theorem mem_C₁_iff (z : ℂ) : z ∈ C₁ ↔ z.re ^ 2 + z.im ^ 2 = 2 := by
  change ‖z‖ = √2 ↔ _
  rw [← sq_eq_sq₀ (norm_nonneg z) (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num),
    Complex.sq_norm, normSq_apply, ← sq, ← sq]

/-- w² が実数 ⇔ w² と共役が等しい ⇔ (w̄ - w)(w̄ + w) = 0 ⇔ w は実部か虚部が 0。 -/
theorem isReal_sq_iff (v : ℂ) : IsReal (v ^ 2) ↔ v.im = 0 ∨ v.re = 0 := by
  rw [IsReal, ← conj_eq_iff_real, map_pow, sq_eq_sq_iff_eq_or_eq_neg, conj_eq_iff_im]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg re h
    rw [conj_re, neg_re] at this
    linarith
  · apply Complex.ext <;> simp [h]

/-- w² が純虚数 ⇔ w ≠ 0 かつ w は直線 y = x または y = -x 上にある
（w = x + yi とおくと w² = (x + y)(x - y) + 2xyi）。 -/
theorem isPurelyImaginary_sq_iff (v : ℂ) :
    IsPurelyImaginary (v ^ 2) ↔ v ≠ 0 ∧ (v.im = v.re ∨ v.im = -v.re) := by
  have hre : (v ^ 2).re = (v.re + v.im) * (v.re - v.im) := by rw [sq, mul_re]; ring
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      have := congrArg im h
      simp at this
      exact hy this.symm
    · rw [h, re_ofReal_mul, I_re, mul_zero] at hre
      rcases mul_eq_zero.1 hre.symm with h | h
      · right; linarith
      · left; linarith
  · rintro ⟨h0, h⟩
    have hre0 : (v ^ 2).re = 0 := by rw [hre]; rcases h with h | h <;> rw [h] <;> ring
    have hv : v ^ 2 = (v ^ 2).im * I := by
      apply Complex.ext
      · rw [hre0, re_ofReal_mul, I_re, mul_zero]
      · rw [im_ofReal_mul, I_im, mul_one]
    refine ⟨(v ^ 2).im, fun him ↦ pow_ne_zero 2 h0 ?_, hv⟩
    rw [hv, him, ofReal_zero, zero_mul]

/-- z = -1 - i は C₁ 上にあり，w = 2i。 -/
theorem w_neg_one_sub_I : -1 - I ∈ C₁ ∧ w (-1 - I) = 2 * I := by
  have hz : -1 - I ∈ C₁ := by rw [mem_C₁_iff]; norm_num
  exact ⟨hz, (w_eq_iff hz _).2 (by linear_combination -I_sq)⟩

/-- z = -1 + i は C₁ 上にあり，w = -1 + i。 -/
theorem w_neg_one_add_I : -1 + I ∈ C₁ ∧ w (-1 + I) = -1 + I := by
  have hz : -1 + I ∈ C₁ := by rw [mem_C₁_iff]; norm_num
  exact ⟨hz, (w_eq_iff hz _).2 (by linear_combination -I_sq)⟩

/-- z = (-7 + i)/5 は C₁ 上にあり，w = -2 + 2i。 -/
theorem w_neg_seven_add_I : (-7 + I) / 5 ∈ C₁ ∧ w ((-7 + I) / 5) = -2 + 2 * I := by
  have hz : (-7 + I) / 5 ∈ C₁ := by rw [mem_C₁_iff]; norm_num
  exact ⟨hz, (w_eq_iff hz _).2 (by linear_combination I_sq / 5)⟩

/-- z = -1 - i のとき w = 2i で，w² は実数。 -/
theorem neg_one_sub_I_mem_realPoints : -1 - I ∈ realPoints := by
  refine ⟨w_neg_one_sub_I.1, ?_⟩
  rw [w_neg_one_sub_I.2, isReal_sq_iff]
  simp

/-- z = -1 + i のとき w = -1 + i で，w² は純虚数。 -/
theorem neg_one_add_I_mem_imaginaryPoints : -1 + I ∈ imaginaryPoints := by
  refine ⟨w_neg_one_add_I.1, ?_⟩
  rw [w_neg_one_add_I.2, isPurelyImaginary_sq_iff]
  exact ⟨fun h ↦ by simpa using congrArg re h, by simp⟩

/-- z = (-7 + i)/5 のとき w = -2 + 2i で，w² は純虚数。 -/
theorem neg_seven_add_I_mem_imaginaryPoints : (-7 + I) / 5 ∈ imaginaryPoints := by
  refine ⟨w_neg_seven_add_I.1, ?_⟩
  rw [w_neg_seven_add_I.2, isPurelyImaginary_sq_iff]
  exact ⟨fun h ↦ by simpa using congrArg re h, by simp⟩

/-- 円 |w - (-1 + 2i)| = 1 上の点 w で w² が実数となるのは，w = 2i のみ
（円は実軸と共有点をもたない）。 -/
theorem eq_of_isReal_sq {v : ℂ} (hv : ‖v - (-1 + 2 * I)‖ = 1) (h : IsReal (v ^ 2)) :
    v = 2 * I := by
  rcases (isReal_sq_iff v).1 h with h | h
  · have hc := circle_eq hv
    rw [h] at hc
    nlinarith [sq_nonneg (v.re + 1)]
  · exact eq_two_I_of_re_eq_zero hv h

/-- 円 |w - (-1 + 2i)| = 1 上の点 w で w² が純虚数となるのは，w = -1 + i，-2 + 2i のみ
（円は直線 y = x と共有点をもたず，直線 y = -x とこの2点で交わる）。 -/
theorem eq_of_isPurelyImaginary_sq {v : ℂ} (hv : ‖v - (-1 + 2 * I)‖ = 1)
    (h : IsPurelyImaginary (v ^ 2)) : v = -1 + I ∨ v = -2 + 2 * I := by
  have hc := circle_eq hv
  rcases ((isPurelyImaginary_sq_iff v).1 h).2 with h | h <;> rw [h] at hc
  · nlinarith [sq_nonneg (2 * v.re - 1)]
  · have : (v.re + 1) * (v.re + 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with hx | hx
    · left
      apply Complex.ext <;> simp <;> linarith
    · right
      apply Complex.ext <;> simp <;> linarith

/-- 問2 w² が実数となる C₁ 上の点 P(z) は，z = -1 - i のみである。 -/
theorem part2 : realPoints = {-1 - I} := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    -- z(2w + 1 - 3i) = -2(w - i) に w = 2i を代入して解く。
    have hw := (w_eq_iff hz _).1 (eq_of_isReal_sq (norm_w_sub hz) h)
    change z = _
    linear_combination (1 - I) / 2 * hw + (z / 2 + 1) * I_sq
  · rintro rfl
    exact neg_one_sub_I_mem_realPoints

/-- 問3 w² が純虚数となる C₁ 上の点 P(z) は，z = -1 + i，(-7 + i)/5 の2つである。 -/
theorem part3 : imaginaryPoints = {-1 + I, (-7 + I) / 5} := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    -- z(2w + 1 - 3i) = -2(w - i) に w = -1 + i，-2 + 2i を代入して解く。
    rcases eq_of_isPurelyImaginary_sq (norm_w_sub hz) h with hw | hw <;>
      rw [w_eq_iff hz] at hw
    · left
      linear_combination (-1 + I) / 2 * hw + z / 2 * I_sq
    · right
      change z = _
      linear_combination (-3 - I) / 10 * hw + (z / 10 + 1 / 5) * I_sq
  · rintro (rfl | rfl)
    · exact neg_one_add_I_mem_imaginaryPoints
    · exact neg_seven_add_I_mem_imaginaryPoints

namespace Alt.Apollonius

/-- 問1 別解（アポロニウスの円）：|w - i| = √2|w - (-1 + 3i)/2| と書き直すと，C₂ は2点 i，
(-1 + 3i)/2 からの距離の比が √2 : 1 である点の軌跡（中心 -1 + 2i，半径 1 の円）。 -/
theorem part1 : C₂ = {v | ‖v - (-1 + 2 * I)‖ = 1} ∧ {v : ℂ | v.re = 0} ∩ C₂ = {2 * I} := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast h2
  have hr : √2 * ‖I - (-1 + 3 * I) / 2‖ = 1 := by
    rw [← sq_eq_sq₀ (by positivity) zero_le_one, mul_pow, h2,
      show I - (-1 + 3 * I) / 2 = ((1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.sq_norm, normSq_add_mul_I]
    norm_num
  have h : C₂ = {v | ‖v - (-1 + 2 * I)‖ = 1} := by
    calc C₂ = {v | ‖v - I‖ = √2 * ‖v - (-1 + 3 * I) / 2‖} := by
          ext v
          rw [mem_C₂_iff, show 2 * v + 1 - 3 * I = 2 * (v - (-1 + 3 * I) / 2) by ring, norm_mul,
            Complex.norm_ofNat, mul_left_comm]
          exact mul_right_inj' two_ne_zero
      _ = _ := by
          rw [NyushiMath.setOf_norm_sub_eq_mul_norm_sub (by positivity)
            (by rw [Ne, Real.sqrt_eq_one]; norm_num), hr, h2, h2',
            show (I - 2 * ((-1 + 3 * I) / 2)) / (1 - 2) = -1 + 2 * I by ring]
          norm_num
  exact ⟨h, h ▸ imaginary_axis_inter⟩

end Alt.Apollonius

namespace Alt.Cartesian

/-- z = x + yi を C₁ 上の点とし，w の分母を実数化すると，2|z + 1|² w =
(-2 - x - y) + (8 + 5x - y)i。 -/
theorem w_mul_normSq {z : ℂ} (hz : z ∈ C₁) :
    2 * normSq (z + 1) * (w z).re = -2 - z.re - z.im ∧
      2 * normSq (z + 1) * (w z).im = 8 + 5 * z.re - z.im := by
  have hd := denom_ne_zero hz
  have hc := (mem_C₁_iff z).1 hz
  have h : ((2 * normSq (z + 1) : ℝ) : ℂ) * w z =
      ((-1 + 3 * I) * z + 2 * I) * (starRingEnd ℂ) (z + 1) := by
    rw [w, ofReal_mul, ← mul_conj, ofReal_ofNat, mul_div_assoc', div_eq_iff hd]
    ring
  have h₁ := congrArg re h
  have h₂ := congrArg im h
  rw [re_ofReal_mul] at h₁
  rw [im_ofReal_mul] at h₂
  simp only [map_add, map_one, add_re, add_im, mul_re, mul_im, neg_re, neg_im, one_re, one_im,
    I_re, I_im, re_ofNat, im_ofNat, conj_re, conj_im] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- 問2 別解（z = x + yi とおく）：w の実部か虚部が 0 となる条件は x + y = -2 または y = 5x + 8 で，
円 x² + y² = 2 は前者と点 (-1, -1) で接し，後者と共有点をもたない。 -/
theorem part2 : realPoints = {-1 - I} := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    have hc := (mem_C₁_iff z).1 hz
    obtain ⟨hre, him⟩ := w_mul_normSq hz
    rcases (isReal_sq_iff _).1 h with h | h
    · rw [h, mul_zero] at him
      have hy : z.im = 5 * z.re + 8 := by linarith
      rw [hy] at hc
      nlinarith [sq_nonneg (26 * z.re + 40)]
    · rw [h, mul_zero] at hre
      have hy : z.im = -2 - z.re := by linarith
      rw [hy] at hc
      have hx : z.re + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      apply Complex.ext <;> simp <;> linarith
  · rintro rfl
    exact neg_one_sub_I_mem_realPoints

/-- 問3 別解（z = x + yi とおく）：w の虚部が実部の ±1 倍となる条件は x = -5/3 または y = 2x + 3 で，
円 x² + y² = 2 は前者と共有点をもたず，後者と2点 (-1, 1)，(-7/5, 1/5) で交わる。 -/
theorem part3 : imaginaryPoints = {-1 + I, (-7 + I) / 5} := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    have hc := (mem_C₁_iff z).1 hz
    obtain ⟨hre, him⟩ := w_mul_normSq hz
    rcases ((isPurelyImaginary_sq_iff _).1 h).2 with h | h <;> rw [h] at him
    · have hx : z.re = -5 / 3 := by linarith
      rw [hx] at hc
      nlinarith [sq_nonneg z.im]
    · have hy : z.im = 2 * z.re + 3 := by linarith
      rw [hy] at hc
      have : (z.re + 1) * (5 * z.re + 7) = 0 := by linarith
      rcases mul_eq_zero.1 this with hx | hx
      · left
        apply Complex.ext <;> simp <;> linarith
      · right
        apply Complex.ext <;> simp <;> linarith
  · rintro (rfl | rfl)
    · exact neg_one_add_I_mem_imaginaryPoints
    · exact neg_seven_add_I_mem_imaginaryPoints

end Alt.Cartesian

end NyushiMath.NMS.Y2026.LateMedicine.Problem02
