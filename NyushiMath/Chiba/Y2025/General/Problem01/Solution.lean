module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem01

/-- (1) 10⁸³ < 12⁷⁷ < 10⁸⁴（log₁₀ 12⁷⁷ = 77(2 log₁₀ 2 + log₁₀ 3) = 83.0907 の評価に当たる。
問題文の近似値は等式としては使えないので，整数の大小として直接示す）。 -/
theorem pow_lt_twelve_pow_lt : 10 ^ 83 < 12 ^ 77 ∧ 12 ^ 77 < 10 ^ 84 := by
  norm_num

/-- 10ᵏ ≦ n < 10ᵏ⁺¹ ならば n は k + 1 桁。 -/
theorem length_digits_eq {n k : ℕ} (h₁ : 10 ^ k ≤ n) (h₂ : n < 10 ^ (k + 1)) :
    (Nat.digits 10 n).length = k + 1 :=
  le_antisymm ((Nat.digits_length_le_iff (by norm_num) n).2 h₂)
    ((Nat.lt_digits_length_iff (by norm_num) n).2 h₁)

/-- (1) 12⁷⁷ < 2·10⁸³（小数部分 0.0907 < 0.3010 = log₁₀ 2 の評価に当たる）。 -/
theorem twelve_pow_lt : 12 ^ 77 < 2 * 10 ^ 83 := by
  norm_num

/-- 10ᵏ ≦ n < 2·10ᵏ ならば n の最高位の数字は 1。 -/
theorem getLast?_digits_eq_one {n k : ℕ} (h₁ : 10 ^ k ≤ n) (h₂ : n < 2 * 10 ^ k) :
    (Nat.digits 10 n).getLast? = some 1 := by
  have hdiv : n / 10 ^ k = 1 :=
    Nat.div_eq_of_lt_le (by simpa using h₁) (by simpa [add_mul] using h₂)
  have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity) h₁).ne'
  rw [Nat.self_div_pow_eq_ofDigits_drop k n (by norm_num)] at hdiv
  -- n を 10ᵏ で割った商 1 の各位の数字は，n の各位の数字の下 k 桁を除いたもの
  have hdrop : (Nat.digits 10 n).drop k = [1] := by
    rw [← Nat.digits_ofDigits 10 (by norm_num) ((Nat.digits 10 n).drop k)
      (fun l hl ↦ Nat.digits_lt_base (by norm_num) (List.mem_of_mem_drop hl))
      (fun h ↦ by rw [List.getLast_drop]; exact Nat.getLast_digit_ne_zero 10 hn), hdiv]
    norm_num
  rw [← List.take_append_drop k (Nat.digits 10 n), List.getLast?_append, hdrop]
  simp

/-- (1) 12⁷⁷ は 84 桁で，最高位の数字は 1。（問題文の log₁₀2 = 0.3010，log₁₀3 = 0.4771 は
近似値で，等式としては偽なので仮定にしない。） -/
theorem part1 :
    (Nat.digits 10 (12 ^ 77)).length = 84 ∧ (Nat.digits 10 (12 ^ 77)).getLast? = some 1 := by
  exact ⟨length_digits_eq pow_lt_twelve_pow_lt.1.le pow_lt_twelve_pow_lt.2,
    getLast?_digits_eq_one pow_lt_twelve_pow_lt.1.le twelve_pow_lt⟩

/-- (1/√2)² = 1/2。 -/
theorem one_div_sqrt_two_sq : (1 / √2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- 方程式 x³ - 3ax + 1/√2 = 0 は実数解をもつ（中間値の定理）。 -/
theorem exists_real_root (a : ℝ) : ∃ r : ℝ, r ^ 3 - 3 * a * r + 1 / √2 = 0 := by
  have hc := one_div_sqrt_two_sq
  have hc0 : (0 : ℝ) < 1 / √2 := by positivity
  set c := 1 / √2
  set t := 3 * |a| + 1
  have ht : 1 ≤ t := by have := abs_nonneg a; linarith
  have hf : Continuous fun x : ℝ ↦ x ^ 3 - 3 * a * x + c := by fun_prop
  -- x = -(3|a| + 1) で負，x = 0 で正
  have h₁ : (-t) ^ 3 - 3 * a * (-t) + c ≤ 0 := by
    have h₃ : a * t ≤ |a| * t := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
    have h₄ : t ≤ t ^ 2 := by nlinarith
    have h₅ : t * t ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left h₄ (by linarith)
    have h₆ : c < 1 := by nlinarith
    nlinarith
  have h₂ : 0 ≤ (0 : ℝ) ^ 3 - 3 * a * 0 + c := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
      zero_add]
    positivity
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by linarith : -t ≤ 0) hf.continuousOn ⟨h₁, h₂⟩
  exact ⟨r, hr⟩

/-- 実数解 r をもつとき，z³ - 3az + 1/√2 = (z - r)(z² + rz + r² - 3a)。 -/
theorem factor {a r : ℝ} (hr : r ^ 3 - 3 * a * r + 1 / √2 = 0) (z : ℂ) :
    z ^ 3 - 3 * a * z + 1 / (√2 : ℝ) = (z - r) * (z ^ 2 + r * z + r ^ 2 - 3 * a) := by
  have hr' : (r : ℂ) ^ 3 - 3 * a * r + 1 / (√2 : ℝ) = 0 := by exact_mod_cast hr
  linear_combination hr'

/-- 実数解 r に対し，方程式が虚数解をもつのは r² > 4a のとき（2次の因数
z² + rz + r² - 3a の判別式が負）。 -/
theorem exists_im_ne_zero_iff_lt_sq {a r : ℝ} (hr : r ^ 3 - 3 * a * r + 1 / √2 = 0) :
    (∃ z : ℂ, z.im ≠ 0 ∧ z ^ 3 - 3 * a * z + 1 / (√2 : ℝ) = 0) ↔ 4 * a < r ^ 2 := by
  constructor
  · rintro ⟨z, hz, hf⟩
    rw [factor hr] at hf
    have hzr : z - r ≠ 0 := fun h ↦ hz (by simpa using congrArg Complex.im h)
    have hq := (mul_eq_zero.1 hf).resolve_left hzr
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    simp only [pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, Complex.re_ofNat, Complex.im_ofNat,
      Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im, add_zero, Complex.zero_im]
      at hre him
    -- 虚部より z の実部は -r/2，実部より (z の虚部)² = 3r²/4 - 3a
    have hu : 2 * z.re + r = 0 := by
      have : (2 * z.re + r) * z.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hz
    have : 0 < z.im ^ 2 := by positivity
    nlinarith
  · intro h
    set v := √(3 * r ^ 2 / 4 - 3 * a)
    have hv : v ^ 2 = 3 * r ^ 2 / 4 - 3 * a := Real.sq_sqrt (by linarith)
    have hv0 : 0 < v := Real.sqrt_pos.2 (by linarith)
    -- z = -r/2 + vi は z² + rz + r² - 3a = 0 の解
    refine ⟨⟨-r / 2, v⟩, hv0.ne', ?_⟩
    rw [factor hr]
    apply mul_eq_zero_of_right
    apply Complex.ext <;> simp [pow_two] <;> nlinarith

/-- 実数解 r に対し，r² > 4a となるのは，y = f(x) のグラフが x 軸と接することがなく，
x 軸と共有点を2つ以上もたないとき。 -/
theorem lt_sq_iff {a r : ℝ} (hr : r ^ 3 - 3 * a * r + 1 / √2 = 0) :
    4 * a < r ^ 2 ↔
      (∀ x : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → 3 * x ^ 2 - 3 * a ≠ 0) ∧
      (∀ x y : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → y ^ 3 - 3 * a * y + 1 / √2 = 0 → x = y) := by
  -- r² > 4a ならば，実数解 x はすべて r に等しい
  have key : 4 * a < r ^ 2 → ∀ x : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → x = r := by
    intro h x hx
    have : (x - r) * ((x + r / 2) ^ 2 + 3 * r ^ 2 / 4 - 3 * a) = 0 := by
      linear_combination hx - hr
    have hpos : 0 < (x + r / 2) ^ 2 + 3 * r ^ 2 / 4 - 3 * a := by
      nlinarith [sq_nonneg (x + r / 2)]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hpos.ne')
  constructor
  · intro h
    refine ⟨fun x hx hx' ↦ ?_, fun x y hx hy ↦ (key h x hx).trans (key h y hy).symm⟩
    obtain rfl := key h x hx
    nlinarith [sq_nonneg x]
  · rintro ⟨htan, huniq⟩
    by_contra h
    push Not at h
    -- r² ≦ 4a ならば，s = (-r + √(12a - 3r²))/2 も実数解
    set s := (-r + √(12 * a - 3 * r ^ 2)) / 2
    have hs2 : √(12 * a - 3 * r ^ 2) ^ 2 = 12 * a - 3 * r ^ 2 := Real.sq_sqrt (by linarith)
    have hq : s ^ 2 + r * s + r ^ 2 - 3 * a = 0 := by
      simp only [s]
      linear_combination hs2 / 4
    have hs : s ^ 3 - 3 * a * s + 1 / √2 = 0 := by linear_combination hr + (s - r) * hq
    -- s = r ならば r は重解で，グラフは x 軸に接する
    have := huniq s r hs hr
    rw [this] at hq
    exact htan r hr (by linear_combination hq)

/-- (2) 実数係数の3次方程式 f(x) = x³ - 3ax + 1/√2 = 0 が虚数解をもつ条件は，
y = f(x) のグラフが x 軸と接することがなく，x 軸と共有点を2つ以上もたないこと。 -/
theorem exists_im_ne_zero_iff (a : ℝ) :
    (∃ z : ℂ, z.im ≠ 0 ∧ z ^ 3 - 3 * a * z + 1 / (√2 : ℝ) = 0) ↔
      (∀ x : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → 3 * x ^ 2 - 3 * a ≠ 0) ∧
      (∀ x y : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → y ^ 3 - 3 * a * y + 1 / √2 = 0 → x = y) := by
  obtain ⟨r, hr⟩ := exists_real_root a
  rw [exists_im_ne_zero_iff_lt_sq hr, lt_sq_iff hr]

/-- a ≦ 0 のとき，f(x) = x³ - 3ax + 1/√2 は単調に増加する。 -/
theorem strictMono_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    StrictMono fun x : ℝ ↦ x ^ 3 - 3 * a * x + 1 / √2 := by
  intro x y hxy
  have h : 0 < x ^ 2 + x * y + y ^ 2 := by
    nlinarith [sq_nonneg (x + y), sq_pos_of_pos (sub_pos.2 hxy)]
  have : 0 < (y - x) * (x ^ 2 + x * y + y ^ 2 - 3 * a) :=
    mul_pos (sub_pos.2 hxy) (by linarith)
  simp only
  linear_combination this

/-- (2) a ≦ 0 のとき，y = f(x) のグラフは x 軸と接することがなく，x 軸と共有点を
2つ以上もたない。 -/
theorem cond_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    (∀ x : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → 3 * x ^ 2 - 3 * a ≠ 0) ∧
      (∀ x y : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → y ^ 3 - 3 * a * y + 1 / √2 = 0 → x = y) := by
  refine ⟨fun x hx hx' ↦ ?_,
    fun x y hx hy ↦ (strictMono_of_nonpos ha).injective (hx.trans hy.symm)⟩
  -- f'(x) = 0 となるのは a = 0，x = 0 のときだけで，f(0) = 1/√2 ≠ 0
  have hx0 : x = 0 := by nlinarith [sq_nonneg x]
  subst hx0
  have : (0 : ℝ) < 1 / √2 := by positivity
  linarith [hx]

/-- (2) a > 0 のとき，y = f(x) のグラフが x 軸と接することがなく，x 軸と共有点を2つ以上
もたないのは，極値 f(√a)，f(-√a) が同符号のとき。 -/
theorem cond_iff_of_pos {a : ℝ} (ha : 0 < a) :
    ((∀ x : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → 3 * x ^ 2 - 3 * a ≠ 0) ∧
      (∀ x y : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → y ^ 3 - 3 * a * y + 1 / √2 = 0 → x = y)) ↔
      0 < (√a ^ 3 - 3 * a * √a + 1 / √2) * ((-√a) ^ 3 - 3 * a * (-√a) + 1 / √2) := by
  have hc0 : (0 : ℝ) < 1 / √2 := by positivity
  set c := 1 / √2
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ a = s ^ 2 :=
    ⟨√a, Real.sqrt_pos.2 ha, (Real.sq_sqrt ha.le).symm⟩
  rw [Real.sqrt_sq hs0.le]
  -- 極大値 f(-√a) = 2a√a + 1/√2 > 0
  have hneg : 0 < (-s) ^ 3 - 3 * s ^ 2 * (-s) + c := by nlinarith [pow_pos hs0 3]
  set fs := s ^ 3 - 3 * s ^ 2 * s + c with hfs
  constructor
  · rintro ⟨htan, huniq⟩
    refine mul_pos ?_ hneg
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · -- f(√a) < 0 < f(-√a)，f(2√a) > 0 より，-√a ≦ x < √a < y ≦ 2√a に解がある
      have hf : Continuous fun x : ℝ ↦ x ^ 3 - 3 * s ^ 2 * x + c := by fun_prop
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (by linarith : -s ≤ s) hf.continuousOn
        ⟨h.le, hneg.le⟩
      have h2s : 0 < (2 * s) ^ 3 - 3 * s ^ 2 * (2 * s) + c := by nlinarith [pow_pos hs0 3]
      obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc (by linarith : s ≤ 2 * s) hf.continuousOn
        ⟨h.le, h2s.le⟩
      have hxs : x ≠ s := by rintro rfl; simp only at hfx; linarith
      have hys : y ≠ s := by rintro rfl; simp only at hfy; linarith
      have := huniq x y hfx hfy
      have : x < s := lt_of_le_of_ne hx.2 hxs
      have : s < y := lt_of_le_of_ne hy.1 hys.symm
      linarith
    · -- f(√a) = 0 ならば，グラフは x = √a で x 軸に接する
      exact htan s h (by ring)
  · intro h
    have hfs0 : 0 < fs := pos_of_mul_pos_left h hneg.le
    -- f(x) = f(√a) + (x - √a)²(x + 2√a) より，解はすべて x < -2√a にある
    have hroot : ∀ x : ℝ, x ^ 3 - 3 * s ^ 2 * x + c = 0 → x < -2 * s := by
      intro x hx
      have : x ^ 3 - 3 * s ^ 2 * x + c = fs + (x - s) ^ 2 * (x + 2 * s) := by rw [hfs]; ring
      by_contra hx'
      push Not at hx'
      nlinarith [mul_nonneg (sq_nonneg (x - s)) (by linarith : 0 ≤ x + 2 * s)]
    refine ⟨fun x hx hx' ↦ ?_, fun x y hx hy ↦ ?_⟩
    · have := hroot x hx
      nlinarith
    · -- x ≦ -√a で f は単調に増加する
      have hx' := hroot x hx
      have hy' := hroot y hy
      have : (x - y) * (x ^ 2 + x * y + y ^ 2 - 3 * s ^ 2) = 0 := by
        linear_combination hx - hy
      have hpos : 0 < x ^ 2 + x * y + y ^ 2 - 3 * s ^ 2 := by nlinarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hpos.ne')

/-- (2) a > 0 のとき，f(√a)·f(-√a) = -4a³ + 1/2。 -/
theorem mul_eq {a : ℝ} (ha : 0 < a) :
    (√a ^ 3 - 3 * a * √a + 1 / √2) * ((-√a) ^ 3 - 3 * a * (-√a) + 1 / √2) =
      -4 * a ^ 3 + 1 / 2 := by
  have hs : √a ^ 2 = a := Real.sq_sqrt ha.le
  linear_combination (-(√a ^ 4) + 5 * a * √a ^ 2 - 4 * a ^ 2) * hs + one_div_sqrt_two_sq

/-- -4a³ + 1/2 > 0 となるのは a < 1/2 のとき。 -/
theorem pos_iff (a : ℝ) : 0 < -4 * a ^ 3 + 1 / 2 ↔ a < 1 / 2 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    nlinarith [sq_nonneg a, mul_nonneg (sub_nonneg.2 h') (sq_nonneg a)]
  · intro h
    have : (0 : ℝ) < 1 / 4 + a / 2 + a ^ 2 := by nlinarith [sq_nonneg (a + 1 / 4)]
    nlinarith [mul_pos (sub_pos.2 h) this]

/-- (2) 方程式 x³ - 3ax + 1/√2 = 0 が虚数解（虚部が 0 でない複素数の解）をもつのは
a < 1/2 のとき。 -/
theorem part2 (a : ℝ) :
    (∃ z : ℂ, z.im ≠ 0 ∧ z ^ 3 - 3 * a * z + 1 / (√2 : ℝ) = 0) ↔ a < 1 / 2 := by
  rw [exists_im_ne_zero_iff]
  rcases le_or_gt a 0 with ha | ha
  · -- [1] a ≦ 0 のとき
    exact iff_of_true (cond_of_nonpos ha) (by linarith)
  · -- [2] a > 0 のとき
    rw [cond_iff_of_pos ha, mul_eq ha, pos_iff]

namespace Alt.Discriminant

/-- 実数解 r に対し，(r² - a)²(r² - 4a) = -4a³ + 1/2（3次方程式 x³ - 3ax + 1/√2 = 0 の
判別式 108a³ - 27/2 の -1/27 倍）。 -/
theorem disc_eq {a r : ℝ} (hr : r ^ 3 - 3 * a * r + 1 / √2 = 0) :
    (r ^ 2 - a) ^ 2 * (r ^ 2 - 4 * a) = -4 * a ^ 3 + 1 / 2 := by
  linear_combination (r ^ 3 - 3 * a * r - 1 / √2) * hr + one_div_sqrt_two_sq

/-- 実数解 r に対し，r² > 4a となるのは判別式が負（-4a³ + 1/2 > 0）のとき。 -/
theorem lt_sq_iff_pos {a r : ℝ} (hr : r ^ 3 - 3 * a * r + 1 / √2 = 0) :
    4 * a < r ^ 2 ↔ 0 < -4 * a ^ 3 + 1 / 2 := by
  rw [← disc_eq hr]
  constructor
  · intro h
    have : 0 < r ^ 2 - a := by nlinarith [sq_nonneg r]
    positivity
  · intro h
    by_contra h'
    push Not at h'
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r ^ 2 - a))
      (by linarith : r ^ 2 - 4 * a ≤ 0)]

/-- (2) 別解（3次方程式の判別式）：方程式 x³ - 3ax + 1/√2 = 0 が虚数解（虚部が 0 でない
複素数の解）をもつのは a < 1/2 のとき。 -/
theorem part2 (a : ℝ) :
    (∃ z : ℂ, z.im ≠ 0 ∧ z ^ 3 - 3 * a * z + 1 / (√2 : ℝ) = 0) ↔ a < 1 / 2 := by
  obtain ⟨r, hr⟩ := exists_real_root a
  rw [exists_im_ne_zero_iff_lt_sq hr, lt_sq_iff_pos hr, pos_iff]

end Alt.Discriminant

namespace Alt.Tangent

/-- y = x³ + 1/√2 の点 (t, t³ + 1/√2) における接線 y = 3t²(x - t) + t³ + 1/√2 が原点を
通るのは t = 1/√2 のとき（このとき接線は y = 3x/2）。 -/
theorem tangent_through_origin (t : ℝ) :
    0 = 3 * t ^ 2 * (0 - t) + t ^ 3 + 1 / √2 ↔ t = 1 / √2 := by
  have hc := one_div_sqrt_two_sq
  set c := 1 / √2
  have h3 : t ^ 3 = c ^ 3 ↔ t = c := (Odd.strictMono_pow (by decide : Odd 3)).injective.eq_iff
  rw [← h3]
  constructor <;> intro h
  · linear_combination (1 / 2) * h - c * hc
  · linear_combination 2 * h + 2 * c * hc

/-- 曲線 y = x³ + 1/√2 と原点を通る接線 y = 3x/2 の差は (x - 1/√2)²(x + 2/√2)。 -/
theorem sub_tangent (x : ℝ) :
    x ^ 3 + 1 / √2 - 3 / 2 * x = (x - 1 / √2) ^ 2 * (x + 2 * (1 / √2)) := by
  linear_combination (3 * x - 2 * (1 / √2)) * one_div_sqrt_two_sq

/-- 3a < 3/2 のとき，y = x³ + 1/√2 と y = 3ax のグラフは接することがなく，共有点を2つ以上
もたない。 -/
theorem cond_of_lt {a : ℝ} (h : 3 * a < 3 / 2) :
    (∀ x : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → 3 * x ^ 2 - 3 * a ≠ 0) ∧
      (∀ x y : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → y ^ 3 - 3 * a * y + 1 / √2 = 0 → x = y) := by
  have hc0 : (0 : ℝ) < 1 / √2 := by positivity
  -- 共有点の x 座標は負（x > 0 では曲線は接線 y = 3x/2 より上（接点を除く）で，
  -- 接線は直線 y = 3ax より上）
  have hneg : ∀ x : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → x < 0 := by
    intro x hx
    by_contra hx'
    push Not at hx'
    rcases hx'.lt_or_eq with hx' | rfl
    · have := sub_tangent x
      nlinarith [mul_nonneg (sq_nonneg (x - 1 / √2)) (by linarith : 0 ≤ x + 2 * (1 / √2))]
    · linarith
  set c := 1 / √2
  refine ⟨fun x hx hx' ↦ ?_, fun x y hx hy ↦ ?_⟩
  · -- 接するならば x² = a で 2x³ = 1/√2 > 0 となり，x < 0 に反する
    have h₁ := hneg x hx
    have : 2 * x ^ 3 = c := by linear_combination -hx + x * hx'
    nlinarith [pow_pos (neg_pos.2 h₁) 3]
  · -- x < 0 で (x³ + 1/√2)/x は単調に減少するので，共有点は1つ
    have hx' := hneg x hx
    have hy' := hneg y hy
    by_contra hxy
    have : (x - y) * (x * y * (x + y) - c) = 0 := by linear_combination y * hx - x * hy
    have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)
    nlinarith [mul_pos (mul_pos_of_neg_of_neg hx' hy') (by linarith : 0 < -(x + y))]

/-- 3a ≧ 3/2 のとき，y = x³ + 1/√2 と y = 3ax のグラフは接するか，共有点を2つ以上もつ。 -/
theorem not_cond_of_le {a : ℝ} (h : 3 / 2 ≤ 3 * a) :
    ¬((∀ x : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → 3 * x ^ 2 - 3 * a ≠ 0) ∧
      (∀ x y : ℝ, x ^ 3 - 3 * a * x + 1 / √2 = 0 → y ^ 3 - 3 * a * y + 1 / √2 = 0 → x = y)) := by
  rintro ⟨htan, huniq⟩
  have hc := one_div_sqrt_two_sq
  have hc0 : (0 : ℝ) < 1 / √2 := by positivity
  set c := 1 / √2
  -- x = 1/√2 で曲線は直線 y = 3ax より下にあるか，直線と接する
  have hfc : c ^ 3 - 3 * a * c + c = c * (3 / 2 - 3 * a) := by linear_combination c * hc
  rcases h.lt_or_eq with h | h
  · -- f(0) > 0 > f(1/√2)，f(√(3a)) > 0 より，0 ≦ x < 1/√2 < y ≦ √(3a) に解がある
    have hf : Continuous fun x : ℝ ↦ x ^ 3 - 3 * a * x + c := by fun_prop
    have hneg : c ^ 3 - 3 * a * c + c < 0 := by rw [hfc]; nlinarith
    have hs : √(3 * a) ^ 2 = 3 * a := Real.sq_sqrt (by linarith)
    have hcs : c ≤ √(3 * a) := by nlinarith [Real.sqrt_nonneg (3 * a)]
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hc0.le hf.continuousOn
      ⟨hneg.le, by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
          zero_add]
        positivity⟩
    have hs3 : √(3 * a) ^ 3 = 3 * a * √(3 * a) := by rw [pow_succ, hs]
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hcs hf.continuousOn
      ⟨hneg.le, show 0 ≤ √(3 * a) ^ 3 - 3 * a * √(3 * a) + c by linarith⟩
    have hxs : x ≠ c := by rintro rfl; simp only at hfx; linarith
    have hys : y ≠ c := by rintro rfl; simp only at hfy; linarith
    have := huniq x y hfx hfy
    have : x < c := lt_of_le_of_ne hx.2 hxs
    have : c < y := lt_of_le_of_ne hy.1 hys.symm
    linarith
  · -- 3a = 3/2 ならば，x = 1/√2 で接する
    exact htan c (by linear_combination hfc + c * h) (by linear_combination 3 * hc + h)

/-- (2) 別解（原点を通る接線）：方程式 x³ - 3ax + 1/√2 = 0 が虚数解（虚部が 0 でない
複素数の解）をもつのは a < 1/2 のとき。 -/
theorem part2 (a : ℝ) :
    (∃ z : ℂ, z.im ≠ 0 ∧ z ^ 3 - 3 * a * z + 1 / (√2 : ℝ) = 0) ↔ a < 1 / 2 := by
  rw [exists_im_ne_zero_iff]
  constructor
  · intro hcond
    by_contra h
    exact not_cond_of_le (by linarith) hcond
  · intro h
    exact cond_of_lt (by linarith)

end Alt.Tangent

end NyushiMath.Chiba.Y2025.General.Problem01
