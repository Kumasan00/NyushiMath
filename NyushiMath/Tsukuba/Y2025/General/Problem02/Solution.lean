module

public import Mathlib
import NyushiMath.Lib.Cubic
import NyushiMath.Lib.Remainder
import NyushiMath.Lib.Vieta

/-!
# 筑波大学 2025年度入試 文理共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem02

/-- 関数 f(x) = x³ - x + p。(2) で方程式 f(x) = 0 の虚数解を扱うため，実数でも複素数でも
使えるように環 R 上で定義する。 -/
def f {R : Type*} [CommRing R] (p x : R) : R := x ^ 3 - x + p

/-- (2)(3) の設定：p は正の実数，a，b，c は実数で c > 0，a，b + ci，b - ci は方程式
f(x) = 0 の解。 -/
def Setting (p a b c : ℝ) : Prop :=
  0 < p ∧ 0 < c ∧ f (p : ℂ) a = 0 ∧ f (p : ℂ) (b + c * Complex.I) = 0 ∧
    f (p : ℂ) (b - c * Complex.I) = 0

/-- 方程式 f(x) = 0 は -x³ + x = p と同値（定数 p を分離する）。 -/
theorem f_eq_zero_iff (p x : ℝ) : f p x = 0 ↔ -x ^ 3 + x = p := by
  unfold f
  constructor <;> intro h <;> linarith

/-- g(x) = -x³ + x の x = -√3/3 での値（極小値）は -2√3/9。 -/
theorem g_neg_sqrt_three_div_three : -(-√3 / 3) ^ 3 + -√3 / 3 = -2 * √3 / 9 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (√3 / 27) * hs

/-- g(x) = -x³ + x の x = √3/3 での値（極大値）は 2√3/9。 -/
theorem g_sqrt_three_div_three : -(√3 / 3) ^ 3 + √3 / 3 = 2 * √3 / 9 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (-√3 / 27) * hs

/-- x ≥ -√3/3 では g(x) = -x³ + x ≤ 2√3/9（極大値）。 -/
theorem g_le_of_ge {x : ℝ} (hx : -√3 / 3 ≤ x) : -x ^ 3 + x ≤ 2 * √3 / 9 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have key : 2 * √3 / 9 - (-x ^ 3 + x) = (x - √3 / 3) ^ 2 * (x + 2 * √3 / 3) := by
    linear_combination (x / 3 - 2 * √3 / 27) * hs
  have : 0 ≤ (x - √3 / 3) ^ 2 * (x + 2 * √3 / 3) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- g(x) = -x³ + x は x ≤ -√3/3 で減少する。 -/
theorem g_strictAntiOn : StrictAntiOn (fun x : ℝ ↦ -x ^ 3 + x) (Set.Iic (-√3 / 3)) := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  intro x hx y hy hxy
  simp only [Set.mem_Iic] at hx hy
  -- g(x) - g(y) = (y - x)(x² + xy + y² - 1) で，x < y ≤ -√3/3 なら x² + xy + y² > 1
  have hx2 : 1 / 3 < x ^ 2 := by nlinarith
  have hy2 : 1 / 3 ≤ y ^ 2 := by nlinarith
  have hxy' : 1 / 3 ≤ x * y := by nlinarith
  have key : (-x ^ 3 + x) - (-y ^ 3 + y) = (y - x) * (x ^ 2 + x * y + y ^ 2 - 1) := by ring
  have : 0 < (y - x) * (x ^ 2 + x * y + y ^ 2 - 1) := mul_pos (by linarith) (by linarith)
  simp only
  linarith

/-- p > 2√3/9 なら，-x³ + x = p の実数解は x < -√3/3 にある。 -/
theorem lt_of_g_eq {p x : ℝ} (hp : 2 * √3 / 9 < p) (hx : -x ^ 3 + x = p) : x < -√3 / 3 := by
  by_contra h
  have := g_le_of_ge (not_lt.1 h)
  linarith

/-- p > 0 なら，-x³ + x = p は x < -√3/3 に実数解をもつ（g(-√3/3) < 0 < p で，
x → -∞ のとき g(x) → ∞）。 -/
theorem exists_g_eq_lt {p : ℝ} (hp : 0 < p) : ∃ x < -√3 / 3, -x ^ 3 + x = p := by
  have hs0 : 0 < √3 := by positivity
  -- x³ - x + p は x = -√3/3 で p + 2√3/9 > 0 なので，x < -√3/3 に解をもつ。
  have h₀ : 0 < (-√3 / 3) ^ 3 - (-√3 / 3) + p := by
    linarith [g_neg_sqrt_three_div_three]
  obtain ⟨x, hx, hx'⟩ := NyushiMath.exists_le_cubic_eq_zero (a := 1) (b := 0) (c := -1) (d := p)
    (x₀ := -√3 / 3) one_pos (by linarith)
  refine ⟨x, lt_of_le_of_ne hx ?_, by linarith⟩
  rintro rfl
  linarith

/-- 0 < p ≤ 2√3/9 なら，-x³ + x = p は x > -√3/3 にも実数解をもつ。 -/
theorem exists_g_eq_gt {p : ℝ} (hp : 0 < p) (hp' : p ≤ 2 * √3 / 9) :
    ∃ x > -√3 / 3, -x ^ 3 + x = p := by
  have hs0 : 0 < √3 := by positivity
  have hle : -√3 / 3 ≤ √3 / 3 := by linarith
  have hc : ContinuousOn (fun x : ℝ ↦ -x ^ 3 + x) (Set.Icc (-√3 / 3) (√3 / 3)) := by fun_prop
  have hmem : p ∈ Set.Icc (-(-√3 / 3) ^ 3 + -√3 / 3) (-(√3 / 3) ^ 3 + √3 / 3) := by
    rw [g_neg_sqrt_three_div_three, g_sqrt_three_div_three]
    constructor <;> linarith
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hle hc hmem
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hx'⟩
  rintro rfl
  simp only at hx'
  rw [g_neg_sqrt_three_div_three] at hx'
  linarith

/-- (1) 正の実数 p について，方程式 f(x) = 0 がただ1つの実数解をもつのは p > 2√3/9 のとき
である。 -/
theorem part1 (p : ℝ) (hp : 0 < p) : {x : ℝ | f p x = 0}.encard = 1 ↔ 2 * √3 / 9 < p := by
  simp_rw [Set.encard_eq_one, f_eq_zero_iff]
  constructor
  · -- p ≤ 2√3/9 なら x < -√3/3 と x > -√3/3 に1つずつ解がある
    rintro ⟨x, hx⟩
    by_contra hle
    obtain ⟨x₁, hx₁, hx₁'⟩ := exists_g_eq_lt hp
    obtain ⟨x₂, hx₂, hx₂'⟩ := exists_g_eq_gt hp (not_lt.1 hle)
    have h₁ : x₁ ∈ ({x} : Set ℝ) := hx ▸ hx₁'
    have h₂ : x₂ ∈ ({x} : Set ℝ) := hx ▸ hx₂'
    rw [Set.mem_singleton_iff] at h₁ h₂
    linarith
  · -- p > 2√3/9 なら解は x < -√3/3 にしかなく，そこで g は減少する
    intro hlt
    obtain ⟨x, hx, hx'⟩ := exists_g_eq_lt hp
    refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx', fun y hy ↦ ?_⟩⟩
    exact g_strictAntiOn.injOn (Set.mem_Iic.2 (lt_of_g_eq hlt hy).le) (Set.mem_Iic.2 hx.le)
      (hy.trans hx'.symm)

/-- 因数定理：方程式 f(x) = 0 が相異なる3つの解 u，v，w をもてば，
f(x) = (x - u)(x - v)(x - w)。 -/
theorem f_eq_mul_of_roots {p u v w : ℂ} (hu : f p u = 0) (hv : f p v = 0) (hw : f p w = 0)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (x : ℂ) :
    f p x = (x - u) * (x - v) * (x - w) := by
  unfold f at *
  -- f(v) - f(u) = (v - u)(v² + uv + u² - 1)
  have hq : v ^ 2 + u * v + u ^ 2 - 1 = 0 := by
    have : (v - u) * (v ^ 2 + u * v + u ^ 2 - 1) = 0 := by linear_combination hv - hu
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 huv.symm)
  have hq' : w ^ 2 + u * w + u ^ 2 - 1 = 0 := by
    have : (w - u) * (w ^ 2 + u * w + u ^ 2 - 1) = 0 := by linear_combination hw - hu
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 huw.symm)
  have hr : w + v + u = 0 := by
    have : (w - v) * (w + v + u) = 0 := by linear_combination hq' - hq
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hvw.symm)
  linear_combination (x ^ 2 - x * (u + v) + u * v) * hr + (x - u) * hq + hu

/-- c > 0 なら，3つの数 a，b + ci，b - ci は相異なる（虚部が 0，c，-c）。 -/
theorem roots_ne {a b c : ℝ} (hc : 0 < c) :
    (a : ℂ) ≠ b + c * Complex.I ∧ (a : ℂ) ≠ b - c * Complex.I ∧
      (b : ℂ) + c * Complex.I ≠ b - c * Complex.I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have := congrArg Complex.im h
    simp at this
    linarith

/-- (2) の設定のもとで，x³ - x + p = (x - a){x - (b + ci)}{x - (b - ci)}
= (x - a){(x - b)² + c²}（実数 x についての恒等式）。 -/
theorem factor {p a b c : ℝ} (h : Setting p a b c) (x : ℝ) :
    x ^ 3 - x + p = (x - a) * ((x - b) ^ 2 + c ^ 2) := by
  obtain ⟨-, hc, ha, hb₁, hb₂⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := roots_ne (a := a) (b := b) hc
  have key := f_eq_mul_of_roots ha hb₁ hb₂ h₁ h₂ h₃ x
  unfold f at key
  have : ((x ^ 3 - x + p : ℝ) : ℂ) = ((x - a) * ((x - b) ^ 2 + c ^ 2) : ℝ) := by
    push_cast
    linear_combination key - (x - a) * c ^ 2 * Complex.I_sq
  exact_mod_cast this

/-- 恒等式の係数を比較して（x = 0，±1 を代入），-a - 2b = 0，2ab + b² + c² = -1，-ab² - ac² = p。 -/
theorem coeff {p a b c : ℝ} (h : Setting p a b c) :
    -a - 2 * b = 0 ∧ 2 * a * b + b ^ 2 + c ^ 2 = -1 ∧ -a * b ^ 2 - a * c ^ 2 = p := by
  have h₀ := factor h 0
  have h₁ := factor h 1
  have h₂ := factor h (-1)
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linear_combination -h₀

/-- (2) の設定のもとで，方程式 f(x) = 0 の実数解は a だけ。 -/
theorem real_roots_eq {p a b c : ℝ} (h : Setting p a b c) : {x : ℝ | f p x = 0} = {a} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  unfold f
  rw [factor h x]
  have : 0 < (x - b) ^ 2 + c ^ 2 := by have := h.2.1; positivity
  constructor
  · intro hx
    exact sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_right this.ne')
  · rintro rfl
    ring

/-- 2√3/9 < 2b(4b² - 1) ⇔ (√3b - 1)(2√3b + 1)² > 0 ⇔ b > 1/√3。 -/
theorem lt_iff {b : ℝ} : 2 * √3 / 9 < 2 * b * (4 * b ^ 2 - 1) ↔ 1 / √3 < b := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have key : (√3 * b - 1) * (2 * √3 * b + 1) ^ 2 =
      3 * √3 / 2 * (2 * b * (4 * b ^ 2 - 1) - 2 * √3 / 9) := by
    linear_combination (4 * √3 * b ^ 3 + 1 / 3) * hs
  rw [div_lt_iff₀ hs0, ← sub_pos, ← mul_pos_iff_of_pos_left (by positivity : 0 < 3 * √3 / 2),
    ← key]
  have hsq := sq_nonneg (2 * √3 * b + 1)
  constructor
  · intro hpos
    by_contra hn
    have : (√3 * b - 1) * (2 * √3 * b + 1) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hsq
    linarith
  · intro hb
    exact mul_pos (by linarith) (pow_pos (by nlinarith) 2)

/-- b > 1/√3 なら，a = -2b，c = √(3b² - 1)，p = 2b(4b² - 1) は (2) の設定を満たす。 -/
theorem setting_of_lt {b : ℝ} (hb : 1 / √3 < b) :
    Setting (2 * b * (4 * b ^ 2 - 1)) (-2 * b) b √(3 * b ^ 2 - 1) := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have hsb : 1 < √3 * b := by rwa [div_lt_iff₀ hs0, mul_comm] at hb
  have h3 : 0 < 3 * b ^ 2 - 1 := by nlinarith
  have hc2 : ((√(3 * b ^ 2 - 1) : ℝ) : ℂ) ^ 2 = 3 * b ^ 2 - 1 := by
    exact_mod_cast Real.sq_sqrt h3.le
  refine ⟨lt_trans (by positivity) (lt_iff.2 hb), Real.sqrt_pos.2 h3, ?_, ?_, ?_⟩ <;>
    unfold f <;> push_cast
  · ring
  · linear_combination (-3 * b - √(3 * b ^ 2 - 1) * Complex.I) * hc2 +
      (3 * b * √(3 * b ^ 2 - 1) ^ 2 + √(3 * b ^ 2 - 1) ^ 3 * Complex.I) * Complex.I_sq
  · linear_combination (-3 * b + √(3 * b ^ 2 - 1) * Complex.I) * hc2 +
      (3 * b * √(3 * b ^ 2 - 1) ^ 2 - √(3 * b ^ 2 - 1) ^ 3 * Complex.I) * Complex.I_sq

/-- (2) a = -2b，c = √(3b² - 1)，p = 2b(4b² - 1) であり，b のとりうる値の範囲は b > 1/√3
である。 -/
theorem part2 :
    (∀ p a b c : ℝ, Setting p a b c →
      a = -2 * b ∧ c = √(3 * b ^ 2 - 1) ∧ p = 2 * b * (4 * b ^ 2 - 1)) ∧
    ∀ b : ℝ, (∃ p a c : ℝ, Setting p a b c) ↔ 1 / √3 < b := by
  refine ⟨fun p a b c h ↦ ?_, fun b ↦ ⟨?_, fun hb ↦ ⟨_, _, _, setting_of_lt hb⟩⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := coeff h
    have ha : a = -2 * b := by linarith
    subst ha
    refine ⟨rfl, ?_, by linear_combination -h₃ + 2 * b * h₂⟩
    rw [← Real.sqrt_sq h.2.1.le]
    congr 1
    linarith
  · -- (1) より p > 2√3/9
    rintro ⟨p, a, c, h⟩
    have hp := (part1 p h.1).1 (by rw [real_roots_eq h]; exact Set.encard_singleton a)
    obtain ⟨h₁, h₂, h₃⟩ := coeff h
    have ha : a = -2 * b := by linarith
    subst ha
    have hp' : p = 2 * b * (4 * b ^ 2 - 1) := by linear_combination -h₃ + 2 * b * h₂
    exact lt_iff.1 (hp' ▸ hp)

/-- (2) より 3b² = c² + 1。 -/
theorem three_mul_sq {p a b c : ℝ} (h : Setting p a b c) : 3 * b ^ 2 = c ^ 2 + 1 := by
  obtain ⟨h₁, h₂, -⟩ := coeff h
  have ha : a = -2 * b := by linarith
  subst ha
  linarith

/-- 整数 n について，n² + 1 は 3 の倍数でない（n² を 3 で割った余りは 0 か 1）。 -/
theorem not_three_dvd_sq_add_one (n : ℤ) : ¬(3 : ℤ) ∣ n ^ 2 + 1 := by
  rcases NyushiMath.sq_emod_three n with h | h <;> omega

/-- (3) (2) の b，c について，少なくともどちらか一方は整数でない。 -/
theorem part3 {p a b c : ℝ} (h : Setting p a b c) : (¬∃ m : ℤ, b = m) ∨ ¬∃ n : ℤ, c = n := by
  -- b，c がともに整数なら c² + 1 = 3b² が 3 の倍数になる
  by_contra hn
  push Not at hn
  obtain ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩ := hn
  have key : (3 * m ^ 2 : ℤ) = n ^ 2 + 1 := by exact_mod_cast three_mul_sq h
  exact not_three_dvd_sq_add_one n ⟨m ^ 2, key.symm⟩

namespace Alt.ExtremeValues

/-- f'(x) = 3x² - 1 は x = -√3/3，√3/3 で 0 になる。 -/
theorem critical_points : 3 * 1 * (-√3 / 3) ^ 2 + 2 * 0 * (-√3 / 3) + -1 = 0 ∧
    3 * 1 * (√3 / 3) ^ 2 + 2 * 0 * (√3 / 3) + -1 = 0 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> linear_combination (1 / 3) * hs

/-- 極大値 f(-√3/3) = p + 2√3/9。 -/
theorem f_neg_sqrt_three_div_three (p : ℝ) : f p (-√3 / 3) = p + 2 * √3 / 9 := by
  unfold f
  linarith [g_neg_sqrt_three_div_three]

/-- 極小値 f(√3/3) = p - 2√3/9。 -/
theorem f_sqrt_three_div_three (p : ℝ) : f p (√3 / 3) = p - 2 * √3 / 9 := by
  unfold f
  linarith [g_sqrt_three_div_three]

/-- p > 0 のとき，極値の積 (p + 2√3/9)(p - 2√3/9) が正 ⟺ p > 2√3/9。 -/
theorem extremum_mul_pos_iff {p : ℝ} (hp : 0 < p) :
    0 < (p + 2 * √3 / 9) * (p - 2 * √3 / 9) ↔ 2 * √3 / 9 < p := by
  have hs0 : 0 < √3 := by positivity
  constructor
  · intro h
    by_contra hn
    have : (p + 2 * √3 / 9) * (p - 2 * √3 / 9) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [not_lt.1 hn])
    linarith
  · intro h
    exact mul_pos (by linarith) (by linarith)

/-- (1) 別解（極値の積）：正の実数 p について，方程式 f(x) = 0 がただ1つの実数解をもつのは
p > 2√3/9 のときである。 -/
theorem part1 (p : ℝ) (hp : 0 < p) : {x : ℝ | f p x = 0}.encard = 1 ↔ 2 * √3 / 9 < p := by
  have hs0 : 0 < √3 := by positivity
  have hS : {x : ℝ | f p x = 0} = {x : ℝ | 1 * x ^ 3 + 0 * x ^ 2 + -1 * x + p = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, f]
    ring_nf
  -- 解の個数は極値の積 f(-√3/3)f(√3/3) の符号で決まる
  have hα : 1 * (-√3 / 3) ^ 3 + 0 * (-√3 / 3) ^ 2 + -1 * (-√3 / 3) + p = p + 2 * √3 / 9 := by
    rw [← f_neg_sqrt_three_div_three]
    unfold f
    ring
  have hβ : 1 * (√3 / 3) ^ 3 + 0 * (√3 / 3) ^ 2 + -1 * (√3 / 3) + p = p - 2 * √3 / 9 := by
    rw [← f_sqrt_three_div_three]
    unfold f
    ring
  rw [hS, NyushiMath.encard_cubic_eq_zero one_ne_zero (by linarith) critical_points.1
    critical_points.2, hα, hβ, ← extremum_mul_pos_iff hp]
  split_ifs with hneg hzero
  · -- 極値の積が負なら解は3個
    simp only [OfNat.ofNat_ne_one, false_iff]
    linarith
  · -- 極値の積が 0 なら解は2個
    simp only [OfNat.ofNat_ne_one, false_iff]
    linarith
  · -- 極値の積が正なら解は1個
    simp only [true_iff]
    exact lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hzero)

end Alt.ExtremeValues

namespace Alt.RealImag

/-- f(b + ci) の実部は b³ - 3bc² - b + p，虚部は 3b²c - c³ - c。 -/
theorem f_add_mul_I (p b c : ℝ) :
    f (p : ℂ) (b + c * Complex.I) =
      ((b ^ 3 - 3 * b * c ^ 2 - b + p : ℝ) : ℂ) + ((3 * b ^ 2 * c - c ^ 3 - c : ℝ) : ℂ) *
        Complex.I := by
  unfold f
  push_cast
  linear_combination (3 * b * c ^ 2 + c ^ 3 * Complex.I) * Complex.I_sq

/-- f(b + ci) = 0 の実部と虚部を比べて，b³ - 3bc² - b + p = 0，3b²c - c³ - c = 0。 -/
theorem re_im_eq_zero {p a b c : ℝ} (h : Setting p a b c) :
    b ^ 3 - 3 * b * c ^ 2 - b + p = 0 ∧ 3 * b ^ 2 * c - c ^ 3 - c = 0 := by
  have h' := h.2.2.2.1
  rw [f_add_mul_I] at h'
  simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im] at h'
  constructor <;> linarith [h'.1, h'.2]

/-- 虚部 = 0 と c > 0 から c² = 3b² - 1，実部 = 0 から p = 2b(4b² - 1)。 -/
theorem c_sq_and_p_eq {p a b c : ℝ} (h : Setting p a b c) :
    c ^ 2 = 3 * b ^ 2 - 1 ∧ p = 2 * b * (4 * b ^ 2 - 1) := by
  obtain ⟨hre, him⟩ := re_im_eq_zero h
  have hc2 : c ^ 2 = 3 * b ^ 2 - 1 := by
    have : c * (3 * b ^ 2 - 1 - c ^ 2) = 0 := by linear_combination him
    linarith [(mul_eq_zero.1 this).resolve_left h.2.1.ne']
  exact ⟨hc2, by linear_combination hre + 3 * b * hc2⟩

/-- 実数解 a について，x³ - x + 2b(4b² - 1) = (x + 2b){(x - b)² + 3b² - 1} で，
3b² - 1 = c² > 0 より a = -2b。 -/
theorem a_eq {p a b c : ℝ} (h : Setting p a b c) : a = -2 * b := by
  obtain ⟨hc2, hp⟩ := c_sq_and_p_eq h
  have ha : a ^ 3 - a + p = 0 := by
    have := h.2.2.1
    unfold f at this
    exact_mod_cast this
  have key : (a + 2 * b) * ((a - b) ^ 2 + c ^ 2) = 0 := by
    linear_combination ha - hp + (a + 2 * b) * hc2
  have : 0 < (a - b) ^ 2 + c ^ 2 := by have := h.2.1; positivity
  linarith [(mul_eq_zero.1 key).resolve_right this.ne']

/-- (2) 別解（実部と虚部の比較）：a = -2b，c = √(3b² - 1)，p = 2b(4b² - 1) であり，b のとりうる
値の範囲は b > 1/√3 である。 -/
theorem part2 :
    (∀ p a b c : ℝ, Setting p a b c →
      a = -2 * b ∧ c = √(3 * b ^ 2 - 1) ∧ p = 2 * b * (4 * b ^ 2 - 1)) ∧
    ∀ b : ℝ, (∃ p a c : ℝ, Setting p a b c) ↔ 1 / √3 < b := by
  refine ⟨fun p a b c h ↦ ?_, fun b ↦ ⟨?_, fun hb ↦ ⟨_, _, _, setting_of_lt hb⟩⟩⟩
  · obtain ⟨hc2, hp⟩ := c_sq_and_p_eq h
    exact ⟨a_eq h, by rw [← hc2, Real.sqrt_sq h.2.1.le], hp⟩
  · -- c² = 3b² - 1 > 0 と p = 2b(4b² - 1) > 0 から b > 0，3b² > 1
    rintro ⟨p, a, c, h⟩
    obtain ⟨hc2, hp⟩ := c_sq_and_p_eq h
    have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 < √3 := by positivity
    have h3 : 1 < 3 * b ^ 2 := by nlinarith [h.2.1]
    have hb : 0 < b := by
      have : 0 < b * (4 * b ^ 2 - 1) := by nlinarith [h.1]
      exact pos_of_mul_pos_left this (by nlinarith)
    rw [div_lt_iff₀ hs0]
    nlinarith [mul_pos hb hs0]

end Alt.RealImag

namespace Alt.Vieta

/-- 解と係数の関係：3解 a，b + ci，b - ci について，a + 2b = 0，2ab + b² + c² = -1，
-a(b² + c²) = p。 -/
theorem vieta {p a b c : ℝ} (h : Setting p a b c) :
    a + 2 * b = 0 ∧ 2 * a * b + b ^ 2 + c ^ 2 = -1 ∧ -a * (b ^ 2 + c ^ 2) = p := by
  obtain ⟨-, hc, ha, hb₁, hb₂⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := roots_ne (a := a) (b := b) hc
  unfold f at ha hb₁ hb₂
  obtain ⟨e₁, e₂, e₃⟩ := NyushiMath.vieta_cubic (a := (1 : ℂ)) (b := 0) (c := -1) (d := p)
    one_ne_zero h₁ h₃ h₂.symm (by linear_combination ha) (by linear_combination hb₁)
    (by linear_combination hb₂)
  refine ⟨?_, ?_, ?_⟩
  · have : ((a + 2 * b : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination e₁
    exact_mod_cast this
  · have : ((2 * a * b + b ^ 2 + c ^ 2 : ℝ) : ℂ) = -1 := by
      push_cast
      linear_combination e₂ + c ^ 2 * Complex.I_sq
    exact_mod_cast this
  · have : ((-a * (b ^ 2 + c ^ 2) : ℝ) : ℂ) = p := by
      push_cast
      linear_combination -e₃ - a * c ^ 2 * Complex.I_sq
    exact_mod_cast this

/-- (2) 別解（解と係数の関係）：a = -2b，c = √(3b² - 1)，p = 2b(4b² - 1) であり，b のとりうる
値の範囲は b > 1/√3 である。 -/
theorem part2 :
    (∀ p a b c : ℝ, Setting p a b c →
      a = -2 * b ∧ c = √(3 * b ^ 2 - 1) ∧ p = 2 * b * (4 * b ^ 2 - 1)) ∧
    ∀ b : ℝ, (∃ p a c : ℝ, Setting p a b c) ↔ 1 / √3 < b := by
  refine ⟨fun p a b c h ↦ ?_, fun b ↦ ⟨?_, fun hb ↦ ⟨_, _, _, setting_of_lt hb⟩⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := vieta h
    have ha : a = -2 * b := by linarith
    subst ha
    refine ⟨rfl, ?_, by linear_combination -h₃ + 2 * b * h₂⟩
    rw [← Real.sqrt_sq h.2.1.le]
    congr 1
    linarith
  · -- (1) より p > 2√3/9
    rintro ⟨p, a, c, h⟩
    have hp := (Problem02.part1 p h.1).1 (by rw [real_roots_eq h]; exact Set.encard_singleton a)
    obtain ⟨h₁, h₂, h₃⟩ := vieta h
    have ha : a = -2 * b := by linarith
    subst ha
    have hp' : p = 2 * b * (4 * b ^ 2 - 1) := by linear_combination -h₃ + 2 * b * h₂
    exact lt_iff.1 (hp' ▸ hp)

/-- (2) より 3b² = c² + 1。 -/
theorem three_mul_sq {p a b c : ℝ} (h : Setting p a b c) : 3 * b ^ 2 = c ^ 2 + 1 := by
  obtain ⟨h₁, h₂, -⟩ := vieta h
  have ha : a = -2 * b := by linarith
  subst ha
  linarith

/-- (3) 別解（解と係数の関係）：(2) の b，c について，少なくともどちらか一方は整数でない。 -/
theorem part3 {p a b c : ℝ} (h : Setting p a b c) : (¬∃ m : ℤ, b = m) ∨ ¬∃ n : ℤ, c = n := by
  -- b，c がともに整数なら c² + 1 = 3b² が 3 の倍数になる
  by_contra hn
  push Not at hn
  obtain ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩ := hn
  have key : (3 * m ^ 2 : ℤ) = n ^ 2 + 1 := by exact_mod_cast three_mul_sq h
  exact not_three_dvd_sq_add_one n ⟨m ^ 2, key.symm⟩

end Alt.Vieta

end NyushiMath.Tsukuba.Y2025.General.Problem02
