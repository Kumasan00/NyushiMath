module

public import Mathlib

/-!
# 2次方程式の判別式と実数解

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- a ≠ 0 のとき，2次方程式 ax² + bx + c = 0 が実数解をもつのは，判別式 D = b² - 4ac が D ≥ 0 のとき。
  x の係数が偶数（ax² + 2b'x + c = 0）なら D/4 = b'² - ac ≥ 0 のとき。
- a ≠ 0 のとき，2次方程式 ax² + bx + c = 0 の実数解の個数は，D > 0 なら2個，D = 0 なら1個，
  D < 0 なら0個。相異なる2つの実数解をもつのは D > 0 のとき。D/4 の形と，x² - px + q = 0 の形。
- 解と係数の関係の逆：s + t = p，st = q を満たす相異なる実数 s, t があるのは p² - 4q > 0 のとき
  （s, t は u² - pu + q = 0 の相異なる2解）。

Mathlib には，解があれば判別式 `discrim a b c` が平方であること（`discrim_eq_sq_of_quadratic_eq_zero`）と，
判別式が平方なら解があること（`exists_quadratic_eq_zero`），判別式が平方 s² のときの解
x = (-b ± s)/(2a)（`quadratic_eq_zero_iff`），D = 0 のときの重解 x = -b/(2a)
（`quadratic_eq_zero_iff_of_discrim_eq_zero`）はあるが，D ≥ 0，D > 0 との同値の形と個数の形はない。
-/

@[expose] public section

namespace NyushiMath

/-- 2次方程式が実数解をもつ条件：a ≠ 0 のとき，ax² + bx + c = 0 が実数解をもつのは
判別式 D = b² - 4ac が D ≥ 0 のとき。 -/
theorem exists_quadratic_eq_zero_iff {a b c : ℝ} (ha : a ≠ 0) :
    (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔ 0 ≤ b ^ 2 - 4 * a * c := by
  have hd : discrim a b c = b ^ 2 - 4 * a * c := by rw [discrim]
  constructor
  -- 解 x があれば D = (2ax + b)² ≥ 0。
  · rintro ⟨x, hx⟩
    rw [← hd, discrim_eq_sq_of_quadratic_eq_zero (x := x) (by linear_combination hx)]
    exact sq_nonneg _
  -- D ≥ 0 なら D = (√D)² だから解 x = (-b + √D)/(2a) がある。
  · intro h
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha
      ⟨√(discrim a b c), (Real.mul_self_sqrt (hd ▸ h)).symm⟩
    exact ⟨x, by linear_combination hx⟩

/-- 2次方程式が実数解をもつ条件（x の係数が偶数）：a ≠ 0 のとき，ax² + 2b'x + c = 0 が実数解をもつのは
D/4 = b'² - ac ≥ 0 のとき。`exists_quadratic_eq_zero_iff` で b = 2b' の場合。 -/
theorem exists_quadratic_eq_zero_iff_two_mul {a b' c : ℝ} (ha : a ≠ 0) :
    (∃ x : ℝ, a * x ^ 2 + 2 * b' * x + c = 0) ↔ 0 ≤ b' ^ 2 - a * c := by
  rw [exists_quadratic_eq_zero_iff ha]
  constructor <;> intro h <;> nlinarith

/-! ### 実数解の個数 -/

/-- 2次方程式の実数解の個数：a ≠ 0 のとき，ax² + bx + c = 0 の実数解の個数は，判別式
D = b² - 4ac について D > 0 なら2個（x = (-b ± √D)/(2a)），D = 0 なら1個（重解 x = -b/(2a)），
D < 0 なら0個。 -/
theorem encard_quadratic_eq_zero {a b c : ℝ} (ha : a ≠ 0) :
    {x : ℝ | a * x ^ 2 + b * x + c = 0}.encard =
      if 0 < b ^ 2 - 4 * a * c then 2 else if b ^ 2 - 4 * a * c = 0 then 1 else 0 := by
  have hd : discrim a b c = b ^ 2 - 4 * a * c := by rw [discrim]
  have hx (x : ℝ) : a * x ^ 2 + b * x + c = a * (x * x) + b * x + c := by ring
  split_ifs with hD hD0
  -- D > 0 なら，解は x = (-b ± √D)/(2a) の2つで，√D > 0 だから相異なる。
  · have hs : discrim a b c = √(b ^ 2 - 4 * a * c) * √(b ^ 2 - 4 * a * c) := by
      rw [hd, Real.mul_self_sqrt hD.le]
    have hS : {x : ℝ | a * x ^ 2 + b * x + c = 0} =
        {(-b + √(b ^ 2 - 4 * a * c)) / (2 * a), (-b - √(b ^ 2 - 4 * a * c)) / (2 * a)} := by
      ext x
      rw [Set.mem_ofPred_eq, hx, quadratic_eq_zero_iff ha hs]
      rfl
    rw [hS]
    refine Set.encard_pair fun h ↦ ?_
    rw [div_left_inj₀ (mul_ne_zero two_ne_zero ha)] at h
    linarith [Real.sqrt_pos.2 hD]
  -- D = 0 なら，解は重解 x = -b/(2a) だけ。
  · have hS : {x : ℝ | a * x ^ 2 + b * x + c = 0} = {-b / (2 * a)} := by
      ext x
      rw [Set.mem_ofPred_eq, hx, quadratic_eq_zero_iff_of_discrim_eq_zero ha (hd.trans hD0)]
      rfl
    rw [hS, Set.encard_singleton]
  -- D < 0 なら，実数解はない。
  · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact (lt_of_le_of_ne (not_lt.1 hD) hD0).not_ge ((exists_quadratic_eq_zero_iff ha).1 ⟨x, hx⟩)

/-- 2次方程式が相異なる2つの実数解をもつ条件：a ≠ 0 のとき，ax² + bx + c = 0 が相異なる2つの
実数解をもつのは，判別式 D = b² - 4ac が D > 0 のとき（実数解の個数が2個であるとき）。 -/
theorem exists_ne_quadratic_eq_zero_iff {a b c : ℝ} (ha : a ≠ 0) :
    (∃ x y : ℝ, x ≠ y ∧ a * x ^ 2 + b * x + c = 0 ∧ a * y ^ 2 + b * y + c = 0) ↔
      0 < b ^ 2 - 4 * a * c := by
  have h : (∃ x y : ℝ, x ≠ y ∧ a * x ^ 2 + b * x + c = 0 ∧ a * y ^ 2 + b * y + c = 0) ↔
      1 < {x : ℝ | a * x ^ 2 + b * x + c = 0}.encard := by
    rw [Set.one_lt_encard_iff]
    simp only [Set.mem_ofPred_eq]
    tauto
  rw [h, encard_quadratic_eq_zero ha]
  split_ifs with hD hD0 <;> simp [hD]

/-- 2次方程式の実数解の個数（x の係数が偶数）：a ≠ 0 のとき，ax² + 2b'x + c = 0 の実数解の個数は，
D/4 = b'² - ac について D/4 > 0 なら2個，D/4 = 0 なら1個，D/4 < 0 なら0個。
`encard_quadratic_eq_zero` で b = 2b' の場合。 -/
theorem encard_quadratic_eq_zero_two_mul {a b' c : ℝ} (ha : a ≠ 0) :
    {x : ℝ | a * x ^ 2 + 2 * b' * x + c = 0}.encard =
      if 0 < b' ^ 2 - a * c then 2 else if b' ^ 2 - a * c = 0 then 1 else 0 := by
  rw [encard_quadratic_eq_zero ha, show (2 * b') ^ 2 - 4 * a * c = 4 * (b' ^ 2 - a * c) by ring]
  simp

/-- 2次方程式が相異なる2つの実数解をもつ条件（x の係数が偶数）：a ≠ 0 のとき，
ax² + 2b'x + c = 0 が相異なる2つの実数解をもつのは D/4 = b'² - ac > 0 のとき。
`exists_ne_quadratic_eq_zero_iff` で b = 2b' の場合。 -/
theorem exists_ne_quadratic_eq_zero_iff_two_mul {a b' c : ℝ} (ha : a ≠ 0) :
    (∃ x y : ℝ, x ≠ y ∧ a * x ^ 2 + 2 * b' * x + c = 0 ∧ a * y ^ 2 + 2 * b' * y + c = 0) ↔
      0 < b' ^ 2 - a * c := by
  rw [exists_ne_quadratic_eq_zero_iff ha]
  constructor <;> intro h <;> nlinarith

/-- 2次方程式の実数解の個数（x² - px + q = 0 の形）：x² - px + q = 0 の実数解の個数は，
D = p² - 4q について D > 0 なら2個，D = 0 なら1個，D < 0 なら0個。
`encard_quadratic_eq_zero` で a = 1，b = -p，c = q の場合。 -/
theorem encard_sq_sub_mul_add_eq_zero (p q : ℝ) :
    {x : ℝ | x ^ 2 - p * x + q = 0}.encard =
      if 0 < p ^ 2 - 4 * q then 2 else if p ^ 2 - 4 * q = 0 then 1 else 0 := by
  have h := encard_quadratic_eq_zero (a := 1) (b := -p) (c := q) one_ne_zero
  simp only [one_mul, neg_mul, ← sub_eq_add_neg, even_two, Even.neg_pow, mul_one] at h
  exact h

/-- 2次方程式が相異なる2つの実数解をもつ条件（x² - px + q = 0 の形）：x² - px + q = 0 が相異なる
2つの実数解をもつのは p² - 4q > 0 のとき。`exists_ne_quadratic_eq_zero_iff` で a = 1，b = -p，
c = q の場合。 -/
theorem exists_ne_sq_sub_mul_add_eq_zero_iff (p q : ℝ) :
    (∃ x y : ℝ, x ≠ y ∧ x ^ 2 - p * x + q = 0 ∧ y ^ 2 - p * y + q = 0) ↔ 0 < p ^ 2 - 4 * q := by
  have h := exists_ne_quadratic_eq_zero_iff (a := 1) (b := -p) (c := q) one_ne_zero
  simp only [one_mul, neg_mul, ← sub_eq_add_neg, even_two, Even.neg_pow, mul_one] at h
  exact h

/-- 解と係数の関係の逆：s + t = p，st = q を満たす相異なる実数 s, t があるのは p² - 4q > 0 のとき。
s, t は u² - pu + q = 0 の相異なる2解だから（`exists_ne_sq_sub_mul_add_eq_zero_iff`），
逆に u² - pu + q = 0 の相異なる2解 s, t について (s - t)(s + t - p) = 0 から s + t = p，st = q。 -/
theorem exists_ne_add_eq_mul_eq_iff (p q : ℝ) :
    (∃ s t : ℝ, s ≠ t ∧ s + t = p ∧ s * t = q) ↔ 0 < p ^ 2 - 4 * q := by
  rw [← exists_ne_sq_sub_mul_add_eq_zero_iff]
  refine exists₂_congr fun s t ↦ and_congr_right fun hst ↦ ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring
  · rintro ⟨hs, ht⟩
    have h : (s - t) * (s + t - p) = 0 := by linear_combination hs - ht
    have hp : s + t = p := by
      linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hst)
    exact ⟨hp, by linear_combination -hs + s * hp⟩

end NyushiMath
