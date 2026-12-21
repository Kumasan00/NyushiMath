module

public import Mathlib
import NyushiMath.Lib.Graph

/-!
# 2次方程式・2次不等式と判別式

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- a ≠ 0 のとき，2次方程式 ax² + bx + c = 0 が実数解をもつのは，判別式 D = b² - 4ac が D ≥ 0 のとき。
  x の係数が偶数（ax² + 2b'x + c = 0）なら D/4 = b'² - ac ≥ 0 のとき。
- a ≠ 0 のとき，2次方程式 ax² + bx + c = 0 の実数解の個数は，D > 0 なら2個，D = 0 なら1個，
  D < 0 なら0個。相異なる2つの実数解をもつのは D > 0 のとき。D/4 の形と，x² - px + q = 0 の形，
  N s² = D（N > 0）の形。
- 解と係数の関係の逆：s + t = p，st = q を満たす相異なる実数 s, t があるのは p² - 4q > 0 のとき
  （s, t は u² - pu + q = 0 の相異なる2解）。
- a > 0 のとき，ax² + bx + c = 0 の2解 α < β の差は β - α = √D/a。
- 2次不等式：a > 0 のとき，ax² + bx + c > 0 がすべての x で成り立つのは D < 0 のとき
  （≧ 0 なら D ≦ 0）。D ≧ 0 のとき，ax² + bx + c ≦ 0 の解は2解の間 α ≦ x ≦ β，≧ 0 の解は外側。
- 2次方程式の解の配置：a > 0 のとき，ax² + bx + c = 0 が x > k（x ≧ k）に解をもつ条件，
  l ≦ x ≦ r に解をもつ条件，k より大きい相異なる2解をもつ条件を，端点での値・軸・判別式で表す。
- 直線が放物線に接する条件（重解条件）：直線 y = mx + k が放物線 y = ax² + bx + c の x = t における
  接線であるのは，ax² + (b - m)x + (c - k) = 0 の判別式が 0 で，t がその重解 (m - b)/(2a) のとき。
  放物線 y = x² + px + q の形。
- 実数係数の2次方程式の虚数解：D = b² - 4ac ≦ 0 のとき，ax² + bx + c = 0 の複素数解は
  z = (-b ± √(4ac - b²) i)/(2a)（D/4 の形も）。特に z² + z + 1 = 0 の解は
  ω = (-1 ± √3 i)/2 で，ω³ = 1。

Mathlib には，解があれば判別式 `discrim a b c` が平方であること（`discrim_eq_sq_of_quadratic_eq_zero`）と，
判別式が平方なら解があること（`exists_quadratic_eq_zero`），判別式が平方 s² のときの解
x = (-b ± s)/(2a)（`quadratic_eq_zero_iff`），D = 0 のときの重解 x = -b/(2a)
（`quadratic_eq_zero_iff_of_discrim_eq_zero`），つねに正（0 以上）なら D < 0（D ≦ 0）であること
（`discrim_lt_zero`・`discrim_le_zero`。逆向きはない）はあるが，D ≥ 0，D > 0 との同値の形と個数の形，
2解の差の形，2次不等式の解，解の配置，接線の重解条件，D < 0 のときの虚数解を √ と虚数単位で
書いた形はない。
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

/-- 2次方程式 N s² = D（N > 0）の実数解の個数は，D > 0 なら2個，D = 0 なら1個，D < 0 なら0個。
`encard_quadratic_eq_zero` で a = N，b = 0，c = -D（判別式 4ND）の場合。 -/
theorem encard_mul_sq_eq {N : ℝ} (hN : 0 < N) (D : ℝ) :
    {s : ℝ | N * s ^ 2 = D}.encard = if 0 < D then 2 else if D = 0 then 1 else 0 := by
  have hs : {s : ℝ | N * s ^ 2 = D} = {s | N * s ^ 2 + 0 * s + -D = 0} := by
    ext s
    simp only [Set.mem_ofPred_eq, zero_mul, add_zero, add_neg_eq_zero]
  have hd : (0 : ℝ) ^ 2 - 4 * N * -D = 4 * N * D := by ring
  rw [hs, encard_quadratic_eq_zero hN.ne', hd]
  have h4N : 0 < 4 * N := by positivity
  simp only [mul_pos_iff_of_pos_left h4N, mul_eq_zero, h4N.ne', false_or]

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

/-! ### 2解の差 -/

/-- 2次方程式の2解の差：a > 0 のとき，ax² + bx + c = 0 の2解 α < β について
β - α = √D/a（D = b² - 4ac）。2式の差から b = -a(α + β) で，D = (a(β - α))² となる。 -/
theorem sub_eq_sqrt_discrim {a b c α β : ℝ} (ha : 0 < a) (hαβ : α < β)
    (hα : a * α ^ 2 + b * α + c = 0) (hβ : a * β ^ 2 + b * β + c = 0) :
    β - α = √(b ^ 2 - 4 * a * c) / a := by
  -- 2式の差から (α - β)(a(α + β) + b) = 0 で，α ≠ β だから a(α + β) + b = 0。
  have hb : a * (α + β) + b = 0 := by
    have h : (α - β) * (a * (α + β) + b) = 0 := by linear_combination hα - hβ
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hαβ.ne)
  -- よって D = b² - 4ac = (a(β - α))²。
  have hD : b ^ 2 - 4 * a * c = (a * (β - α)) ^ 2 := by
    linear_combination (b + 3 * a * α - a * β) * hb - 4 * a * hα
  rw [hD, Real.sqrt_sq (mul_nonneg ha.le (sub_nonneg.2 hαβ.le)), mul_div_cancel_left₀ _ ha.ne']

/-! ### 2次不等式 -/

/-- 2次式が常に正の条件：a > 0 のとき，すべての実数 x で ax² + bx + c > 0 となるのは，
判別式 D = b² - 4ac が D < 0 のとき。 -/
theorem forall_quadratic_pos_iff {a b c : ℝ} (ha : 0 < a) :
    (∀ x : ℝ, 0 < a * x ^ 2 + b * x + c) ↔ b ^ 2 - 4 * a * c < 0 := by
  constructor
  -- ⇒ は Mathlib の `discrim_lt_zero`。
  · intro h
    have := discrim_lt_zero (b := b) (c := c) ha.ne' fun x ↦ by linarith [h x]
    rwa [discrim] at this
  -- ⇐ は 4a(ax² + bx + c) = (2ax + b)² - D > 0（平方完成）。
  · intro hD x
    nlinarith [sq_nonneg (2 * a * x + b)]

/-- 2次式が常に 0 以上の条件：a > 0 のとき，すべての実数 x で ax² + bx + c ≧ 0 となるのは，
判別式 D = b² - 4ac が D ≦ 0 のとき。 -/
theorem forall_quadratic_nonneg_iff {a b c : ℝ} (ha : 0 < a) :
    (∀ x : ℝ, 0 ≤ a * x ^ 2 + b * x + c) ↔ b ^ 2 - 4 * a * c ≤ 0 := by
  constructor
  -- ⇒ は Mathlib の `discrim_le_zero`。
  · intro h
    have := discrim_le_zero (a := a) (b := b) (c := c) fun x ↦ by linarith [h x]
    rwa [discrim] at this
  -- ⇐ は 4a(ax² + bx + c) = (2ax + b)² - D ≧ 0（平方完成）。
  · intro hD x
    nlinarith [sq_nonneg (2 * a * x + b)]

/-- 2次不等式の解（≦ 0）：a > 0，D = b² - 4ac ≧ 0 のとき，ax² + bx + c ≦ 0 の解は，
ax² + bx + c = 0 の2解 α = (-b - √D)/(2a) ≦ β = (-b + √D)/(2a) の間 α ≦ x ≦ β。 -/
theorem quadratic_nonpos_iff {a b c x : ℝ} (ha : 0 < a) (hD : 0 ≤ b ^ 2 - 4 * a * c) :
    a * x ^ 2 + b * x + c ≤ 0 ↔
      x ∈ Set.Icc ((-b - √(b ^ 2 - 4 * a * c)) / (2 * a))
        ((-b + √(b ^ 2 - 4 * a * c)) / (2 * a)) := by
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (b ^ 2 - 4 * a * c)
  generalize √(b ^ 2 - 4 * a * c) = s at hs hs0 ⊢
  -- ax² + bx + c = a(x - α)(x - β)。
  have hf : a * x ^ 2 + b * x + c = a * (x - (-b - s) / (2 * a)) * (x - (-b + s) / (2 * a)) := by
    field_simp
    linear_combination hs
  have hαβ : (-b - s) / (2 * a) ≤ (-b + s) / (2 * a) := by
    gcongr
    linarith
  rw [hf, Set.mem_Icc]
  generalize (-b - s) / (2 * a) = α at hαβ ⊢
  generalize (-b + s) / (2 * a) = β at hαβ ⊢
  constructor
  · intro h
    constructor <;> by_contra! h'
    · nlinarith [mul_pos (mul_pos ha (sub_pos.2 h')) (sub_pos.2 (h'.trans_le hαβ))]
    · nlinarith [mul_pos (mul_pos ha (sub_pos.2 (hαβ.trans_lt h'))) (sub_pos.2 h')]
  · rintro ⟨h₁, h₂⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) (sub_nonpos.2 h₂)]

/-- 2次不等式の解（≧ 0）：a > 0，D = b² - 4ac ≧ 0 のとき，ax² + bx + c ≧ 0 の解は，
ax² + bx + c = 0 の2解 α = (-b - √D)/(2a) ≦ β = (-b + √D)/(2a) の外側 x ≦ α または β ≦ x。 -/
theorem quadratic_nonneg_iff {a b c x : ℝ} (ha : 0 < a) (hD : 0 ≤ b ^ 2 - 4 * a * c) :
    0 ≤ a * x ^ 2 + b * x + c ↔
      x ≤ (-b - √(b ^ 2 - 4 * a * c)) / (2 * a) ∨ (-b + √(b ^ 2 - 4 * a * c)) / (2 * a) ≤ x := by
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (b ^ 2 - 4 * a * c)
  generalize √(b ^ 2 - 4 * a * c) = s at hs hs0 ⊢
  -- ax² + bx + c = a(x - α)(x - β)。
  have hf : a * x ^ 2 + b * x + c = a * (x - (-b - s) / (2 * a)) * (x - (-b + s) / (2 * a)) := by
    field_simp
    linear_combination hs
  have hαβ : (-b - s) / (2 * a) ≤ (-b + s) / (2 * a) := by
    gcongr
    linarith
  rw [hf]
  generalize (-b - s) / (2 * a) = α at hαβ ⊢
  generalize (-b + s) / (2 * a) = β at hαβ ⊢
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_pos (mul_pos ha (sub_pos.2 h'.1)) (sub_pos.2 h'.2)]
  · rintro (h | h)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)) (by linarith)
    · exact mul_nonneg (mul_nonneg ha.le (by linarith)) (by linarith)

/-! ### 2次方程式の解の配置 -/

/-- 2次方程式の解の配置（k より大きい解）：a > 0，f(x) = ax² + bx + c のとき，f(x) = 0 が x > k の
範囲に解をもつのは，f(k) < 0 であるか，判別式 D = b² - 4ac が D ≧ 0 で軸 x = -b/(2a) が k より
大きいとき。 -/
theorem exists_quadratic_eq_zero_Ioi_iff {a b c k : ℝ} (ha : 0 < a) :
    (∃ x > k, a * x ^ 2 + b * x + c = 0) ↔
      a * k ^ 2 + b * k + c < 0 ∨ (0 ≤ b ^ 2 - 4 * a * c ∧ k < -b / (2 * a)) := by
  rw [lt_div_iff₀ (by positivity)]
  constructor
  -- f(k) ≥ 0 で軸が k 以下なら，x > k で f(x) - f(k) = (x - k)(a(x + k) + b) > 0 となり解はない。
  · rintro ⟨x, hkx, hx⟩
    by_cases hk : a * k ^ 2 + b * k + c < 0
    · exact Or.inl hk
    refine Or.inr ⟨(exists_quadratic_eq_zero_iff ha.ne').1 ⟨x, hx⟩, ?_⟩
    by_contra! h
    nlinarith [mul_pos (sub_pos.2 hkx) (by nlinarith : 0 < a * (x + k) + b)]
  -- 大きい方の解 x = (-b + √D)/(2a) が k より大きい。
  · intro h
    have hD : 0 ≤ b ^ 2 - 4 * a * c := by
      rcases h with h | h
      · nlinarith [sq_nonneg (2 * a * k + b)]
      · exact h.1
    have hs := Real.sq_sqrt hD
    have hs0 := Real.sqrt_nonneg (b ^ 2 - 4 * a * c)
    generalize √(b ^ 2 - 4 * a * c) = s at hs hs0
    refine ⟨(-b + s) / (2 * a), ?_, ?_⟩
    · rw [gt_iff_lt, lt_div_iff₀ (by positivity)]
      rcases h with h | ⟨-, h⟩
      · nlinarith [sq_nonneg (2 * a * k + b)]
      · linarith
    · field_simp
      linear_combination hs

/-- 2次方程式の解の配置（k 以上の解）：a > 0，f(x) = ax² + bx + c のとき，f(x) = 0 が x ≧ k の
範囲に解をもつのは，f(k) ≦ 0 であるか，判別式 D = b² - 4ac が D ≧ 0 で軸 x = -b/(2a) が k より
大きいとき。`exists_quadratic_eq_zero_Ioi_iff` に x = k の場合を足したもの。 -/
theorem exists_quadratic_eq_zero_Ici_iff {a b c k : ℝ} (ha : 0 < a) :
    (∃ x ≥ k, a * x ^ 2 + b * x + c = 0) ↔
      a * k ^ 2 + b * k + c ≤ 0 ∨ (0 ≤ b ^ 2 - 4 * a * c ∧ k < -b / (2 * a)) := by
  constructor
  · rintro ⟨x, hkx, hx⟩
    rcases hkx.lt_or_eq with hkx | rfl
    · rcases (exists_quadratic_eq_zero_Ioi_iff ha).1 ⟨x, hkx, hx⟩ with h | h
      · exact Or.inl h.le
      · exact Or.inr h
    · exact Or.inl hx.le
  · rintro (h | h)
    · rcases h.lt_or_eq with h | h
      · obtain ⟨x, hkx, hx⟩ := (exists_quadratic_eq_zero_Ioi_iff ha).2 (Or.inl h)
        exact ⟨x, hkx.le, hx⟩
      · exact ⟨k, le_rfl, h⟩
    · obtain ⟨x, hkx, hx⟩ := (exists_quadratic_eq_zero_Ioi_iff ha).2 (Or.inr h)
      exact ⟨x, hkx.le, hx⟩

/-- 2次方程式の解の配置（区間内の解）：a > 0，f(x) = ax² + bx + c，l ≦ r のとき，f(x) = 0 が
l ≦ x ≦ r の範囲に解をもつのは，f(l)f(r) ≦ 0 であるか，f(l) ≧ 0，f(r) ≧ 0，判別式
D = b² - 4ac ≧ 0 で軸 x = -b/(2a) が l ≦ x ≦ r にあるとき。 -/
theorem exists_quadratic_eq_zero_Icc_iff {a b c l r : ℝ} (ha : 0 < a) (hlr : l ≤ r) :
    (∃ x ∈ Set.Icc l r, a * x ^ 2 + b * x + c = 0) ↔
      (a * l ^ 2 + b * l + c) * (a * r ^ 2 + b * r + c) ≤ 0 ∨
        (0 ≤ a * l ^ 2 + b * l + c ∧ 0 ≤ a * r ^ 2 + b * r + c ∧ 0 ≤ b ^ 2 - 4 * a * c ∧
          l ≤ -b / (2 * a) ∧ -b / (2 * a) ≤ r) := by
  have hc : Continuous fun x : ℝ ↦ a * x ^ 2 + b * x + c := by fun_prop
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · rintro ⟨x, ⟨hlx, hxr⟩, hx⟩
    by_cases hm : (a * l ^ 2 + b * l + c) * (a * r ^ 2 + b * r + c) ≤ 0
    · exact Or.inl hm
    right
    push Not at hm
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hm with ⟨hl, hr⟩ | ⟨hl, hr⟩
    -- f(l) > 0，f(r) > 0 なら，軸が区間の外にあると区間で f は単調で 0 にならない。
    · refine ⟨hl.le, hr.le, (exists_quadratic_eq_zero_iff ha.ne').1 ⟨x, hx⟩, ?_, ?_⟩
      · by_contra! h
        nlinarith [mul_nonneg (sub_nonneg.2 hlx) (by nlinarith : 0 ≤ a * (x + l) + b)]
      · by_contra! h
        nlinarith [mul_nonneg (sub_nonneg.2 hxr) (by nlinarith : 0 ≤ -(a * (x + r) + b))]
    -- f(l) < 0，f(r) < 0 なら，下に凸だから区間で f < 0。
    · exfalso
      have hid : (r - l) * (a * x ^ 2 + b * x + c) = (r - x) * (a * l ^ 2 + b * l + c) +
          (x - l) * (a * r ^ 2 + b * r + c) + a * (r - l) * (x - l) * (x - r) := by ring
      rcases hlx.lt_or_eq with hlt | rfl
      · nlinarith [mul_nonneg (sub_nonneg.2 hxr) (by linarith : 0 ≤ -(a * l ^ 2 + b * l + c)),
          mul_nonneg (mul_nonneg (mul_nonneg ha.le (sub_nonneg.2 hlr)) (sub_nonneg.2 hlx))
            (sub_nonneg.2 hxr),
          mul_pos (sub_pos.2 hlt) (by linarith : 0 < -(a * r ^ 2 + b * r + c))]
      · linarith
  · rintro (h | ⟨hl, -, hD, h₁, h₂⟩)
    -- 端点の値が異符号なら中間値の定理。
    · rcases mul_nonpos_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact intermediate_value_Icc' hlr hc.continuousOn ⟨h₂, h₁⟩
      · exact intermediate_value_Icc hlr hc.continuousOn ⟨h₁, h₂⟩
    -- f(l) ≥ 0 ≥ f(軸) なので l と軸の間に解がある。
    · obtain ⟨x, ⟨hx₁, hx₂⟩, hx⟩ := intermediate_value_Icc' (a := l) (b := -b / (2 * a))
        (by rw [le_div_iff₀ (by positivity)]; exact h₁) hc.continuousOn
        ⟨by field_simp; nlinarith, hl⟩
      refine ⟨x, ⟨hx₁, hx₂.trans ?_⟩, hx⟩
      rw [div_le_iff₀ (by positivity)]
      exact h₂

/-- 2次方程式の解の配置（2解がともに k より大きい）：a > 0，f(x) = ax² + bx + c のとき，f(x) = 0 が
k より大きい相異なる2解 y < z をもつのは，判別式 D = b² - 4ac が D > 0，軸 x = -b/(2a) が
k より大きく，f(k) > 0 のとき。 -/
theorem exists_lt_quadratic_eq_zero_gt_iff {a b c k : ℝ} (ha : 0 < a) :
    (∃ y z, k < y ∧ y < z ∧ a * y ^ 2 + b * y + c = 0 ∧ a * z ^ 2 + b * z + c = 0) ↔
      0 < b ^ 2 - 4 * a * c ∧ k < -b / (2 * a) ∧ 0 < a * k ^ 2 + b * k + c := by
  rw [lt_div_iff₀ (by positivity)]
  constructor
  · rintro ⟨y, z, hky, hyz, hy, hz⟩
    -- 2解 y < z について b = -a(y + z)，c = ayz。
    have hb : a * (y + z) + b = 0 := by
      have h : (y - z) * (a * (y + z) + b) = 0 := by linear_combination hy - hz
      exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hyz.ne)
    have hc : c = a * y * z := by linear_combination hy - y * hb
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_pos (mul_pos ha ha) (pow_pos (sub_pos.2 hyz) 2)]
    · nlinarith
    · nlinarith [mul_pos (mul_pos ha (sub_pos.2 hky)) (sub_pos.2 (hky.trans hyz))]
  · rintro ⟨hD, hk, hfk⟩
    have hs := Real.sq_sqrt hD.le
    have hs0 := Real.sqrt_pos.2 hD
    generalize √(b ^ 2 - 4 * a * c) = s at hs hs0
    refine ⟨(-b - s) / (2 * a), (-b + s) / (2 * a), ?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * a * k + b)]
    · gcongr
      linarith
    · field_simp
      linear_combination hs
    · field_simp
      linear_combination hs


/-! ### 直線が放物線に接する条件 -/

/-- 直線が放物線に接する条件（重解条件）：a ≠ 0 のとき，直線 y = mx + k が放物線 y = ax² + bx + c の
x = t における接線（点 (t, at² + bt + c) を通り傾きが微分係数の直線）であるのは，
ax² + bx + c = mx + k すなわち ax² + (b - m)x + (c - k) = 0 の判別式 D = (b - m)² - 4a(c - k) が
D = 0 で，t がその重解 x = (m - b)/(2a) のとき。 -/
theorem line_eq_tangent_quadratic_iff {a b c m k t : ℝ} (ha : a ≠ 0) :
    {X : ℝ × ℝ | X.2 = m * X.1 + k} =
        {X | X.2 = deriv (fun x ↦ a * x ^ 2 + b * x + c) t * (X.1 - t) + (a * t ^ 2 + b * t + c)} ↔
      t = (m - b) / (2 * a) ∧ (b - m) ^ 2 - 4 * a * (c - k) = 0 := by
  -- 接線は y = (2at + b)x + (c - at²) だから，2直線の傾きと切片を比べる。
  have hd : deriv (fun x ↦ a * x ^ 2 + b * x + c) t = 2 * a * t + b := by
    have := (((hasDerivAt_pow 2 t).const_mul a).fun_add
      ((hasDerivAt_id' t).const_mul b)).add_const c
    rw [this.deriv]
    ring
  have hT : {X : ℝ × ℝ | X.2 = (2 * a * t + b) * (X.1 - t) + (a * t ^ 2 + b * t + c)} =
      {X | X.2 = (2 * a * t + b) * X.1 + (c - a * t ^ 2)} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linear_combination h
  rw [hd, hT, line_eq_line_iff]
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp
      ring
    · ring
  · rintro ⟨rfl, h⟩
    constructor
    · field_simp
      ring
    · field_simp
      linear_combination h

/-- 直線が放物線に接する条件（重解条件）：a ≠ 0 のとき，直線 y = mx + k が放物線 y = ax² + bx + c の
接線（ある点での接線）であるのは，ax² + (b - m)x + (c - k) = 0 の判別式
D = (b - m)² - 4a(c - k) が D = 0 のとき。`line_eq_tangent_quadratic_iff` で接点を消した形。 -/
theorem exists_line_eq_tangent_quadratic_iff {a b c m k : ℝ} (ha : a ≠ 0) :
    (∃ t, {X : ℝ × ℝ | X.2 = m * X.1 + k} =
        {X | X.2 = deriv (fun x ↦ a * x ^ 2 + b * x + c) t * (X.1 - t) + (a * t ^ 2 + b * t + c)}) ↔
      (b - m) ^ 2 - 4 * a * (c - k) = 0 := by
  simp only [line_eq_tangent_quadratic_iff ha, exists_eq_left]

/-- 直線が放物線 y = x² + px + q に接する条件：直線 y = mx + k が x = t における接線であるのは，
x² + (p - m)x + (q - k) = 0 の判別式 (p - m)² - 4(q - k) が 0 で，t がその重解 (m - p)/2 のとき。
`line_eq_tangent_quadratic_iff` で a = 1 の場合。 -/
theorem line_eq_tangent_sq_add_iff {p q m k t : ℝ} :
    {X : ℝ × ℝ | X.2 = m * X.1 + k} =
        {X | X.2 = deriv (fun x ↦ x ^ 2 + p * x + q) t * (X.1 - t) + (t ^ 2 + p * t + q)} ↔
      t = (m - p) / 2 ∧ (p - m) ^ 2 - 4 * (q - k) = 0 := by
  simpa only [one_mul, mul_one] using line_eq_tangent_quadratic_iff (a := 1) (b := p) (c := q)
    (m := m) (k := k) (t := t) one_ne_zero

/-- 直線が放物線 y = x² + px + q に接する条件：直線 y = mx + k が接線（ある点での接線）であるのは，
x² + (p - m)x + (q - k) = 0 の判別式 (p - m)² - 4(q - k) が 0 のとき。
`exists_line_eq_tangent_quadratic_iff` で a = 1 の場合。 -/
theorem exists_line_eq_tangent_sq_add_iff {p q m k : ℝ} :
    (∃ t, {X : ℝ × ℝ | X.2 = m * X.1 + k} =
        {X | X.2 = deriv (fun x ↦ x ^ 2 + p * x + q) t * (X.1 - t) + (t ^ 2 + p * t + q)}) ↔
      (p - m) ^ 2 - 4 * (q - k) = 0 := by
  simpa only [one_mul, mul_one] using exists_line_eq_tangent_quadratic_iff (a := 1) (b := p)
    (c := q) (m := m) (k := k) one_ne_zero

/-! ### 虚数解 -/

section Complex

open Complex

/-- 2次方程式の解の公式（虚数解）：a ≠ 0，判別式 D = b² - 4ac ≦ 0 のとき，実数係数の2次方程式
az² + bz + c = 0 の複素数解は z = (-b ± √(4ac - b²) i)/(2a)（D < 0 なら虚数解，D = 0 なら重解）。 -/
theorem quadratic_eq_zero_iff_of_discrim_nonpos {a b c : ℝ} (ha : a ≠ 0)
    (hD : b ^ 2 - 4 * a * c ≤ 0) (z : ℂ) :
    a * z ^ 2 + b * z + c = 0 ↔
      z = (-b + √(4 * a * c - b ^ 2) * I) / (2 * a) ∨
        z = (-b - √(4 * a * c - b ^ 2) * I) / (2 * a) := by
  -- D = (√(-D) i)² として Mathlib の `quadratic_eq_zero_iff` を使う。
  have hs : ((√(4 * a * c - b ^ 2) : ℝ) : ℂ) ^ 2 = 4 * a * c - b ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  have hd : discrim (a : ℂ) b c = (√(4 * a * c - b ^ 2) * I) * (√(4 * a * c - b ^ 2) * I) := by
    rw [discrim]
    linear_combination (-I ^ 2) * hs - (4 * a * c - b ^ 2 : ℂ) * I_sq
  rw [show (a : ℂ) * z ^ 2 + b * z + c = a * (z * z) + b * z + c by ring,
    quadratic_eq_zero_iff (by exact_mod_cast ha) hd]

/-- 2次方程式の解の公式（虚数解，x の係数が偶数）：a ≠ 0，D/4 = b'² - ac ≦ 0 のとき，実数係数の
2次方程式 az² + 2b'z + c = 0 の複素数解は z = (-b' ± √(ac - b'²) i)/a。
`quadratic_eq_zero_iff_of_discrim_nonpos` で b = 2b' の場合。 -/
theorem quadratic_eq_zero_iff_of_discrim_nonpos_two_mul {a b' c : ℝ} (ha : a ≠ 0)
    (hD : b' ^ 2 - a * c ≤ 0) (z : ℂ) :
    a * z ^ 2 + 2 * b' * z + c = 0 ↔
      z = (-b' + √(a * c - b' ^ 2) * I) / a ∨ z = (-b' - √(a * c - b' ^ 2) * I) / a := by
  have h := quadratic_eq_zero_iff_of_discrim_nonpos (b := 2 * b') ha (by linarith) z
  rw [show 4 * a * c - (2 * b') ^ 2 = 2 ^ 2 * (a * c - b' ^ 2) by ring,
    Real.sqrt_mul' _ (by linarith), Real.sqrt_sq (by norm_num)] at h
  push_cast at h
  rw [h]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  congr! 2 <;> field_simp

/-- 1 の虚数立方根 ω：z² + z + 1 = 0 の解は z = (-1 ± √3 i)/2。
`quadratic_eq_zero_iff_of_discrim_nonpos` で a = b = c = 1 の場合。 -/
theorem sq_add_add_one_eq_zero_iff (z : ℂ) :
    z ^ 2 + z + 1 = 0 ↔ z = (-1 + √3 * I) / 2 ∨ z = (-1 - √3 * I) / 2 := by
  have h := quadratic_eq_zero_iff_of_discrim_nonpos (a := 1) (b := 1) (c := 1) one_ne_zero
    (by norm_num) z
  norm_num at h
  exact h

/-- 1 の虚数立方根 ω：ω = (-1 ± √3 i)/2 は ω³ = 1 を満たす。ω² + ω + 1 = 0
（`sq_add_add_one_eq_zero_iff`）と ω³ - 1 = (ω - 1)(ω² + ω + 1) による。 -/
theorem pow_three_eq_one_of_eq {z : ℂ} (h : z = (-1 + √3 * I) / 2 ∨ z = (-1 - √3 * I) / 2) :
    z ^ 3 = 1 := by
  linear_combination (z - 1) * (sq_add_add_one_eq_zero_iff z).2 h

end Complex

end NyushiMath
