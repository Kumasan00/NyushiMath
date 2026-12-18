module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第7問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem07/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem07

open Complex Real

/-- 複素数 z = (1 + i)/√2。 -/
noncomputable def z : ℂ := (1 + I) / (√2 : ℝ)

/-- (√2)² = 2（複素数として）。 -/
theorem sqrt_two_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- z = √2/2 + (√2/2)i。 -/
theorem z_eq : z = ((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * I := by
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have := sqrt_two_sq
    rw [h] at this
    norm_num at this
  rw [z, div_eq_iff h0]
  push_cast
  linear_combination (-(1 + I) / 2) * sqrt_two_sq

/-- 極形式：z = cos(π/4) + i sin(π/4)。 -/
theorem z_eq_cos_add_sin : z = (Real.cos (π / 4) : ℂ) + I * (Real.sin (π / 4) : ℂ) := by
  rw [z_eq, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- 極形式を指数関数で書くと z = e^{(π/4)i}。 -/
theorem z_eq_exp : z = cexp ((π / 4 : ℝ) * I) := by
  rw [z_eq_cos_add_sin, exp_mul_I, ofReal_cos, ofReal_sin]
  ring

/-- (1) 整数 n に対して zⁿ = cos(nπ/4) + i sin(nπ/4)。 -/
theorem part1 (n : ℤ) :
    z ^ n = (Real.cos (n * π / 4) : ℂ) + I * (Real.sin (n * π / 4) : ℂ) := by
  -- ド・モアブルの定理
  rw [z_eq_exp, ← Complex.exp_intCast_mul, ofReal_cos, ofReal_sin, mul_comm I, ← exp_mul_I]
  congr 1
  push_cast
  ring

/-- |z| = 1。 -/
theorem norm_z : ‖z‖ = 1 := by
  rw [z_eq_exp, norm_exp_ofReal_mul_I]

/-- z² = i。 -/
theorem z_sq : z ^ 2 = I := by
  rw [z_eq]
  push_cast
  linear_combination (I / 2) * sqrt_two_sq + (((√2 : ℝ) : ℂ) ^ 2 / 4) * I_sq

/-- z⁴ = -1。 -/
theorem z_pow_four : z ^ 4 = -1 := by
  rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, z_sq, I_sq]

/-- 実数 c₀, …, c₃ について
|c₀ + c₁z + c₂z² + c₃z³|² = c₀² + c₁² + c₂² + c₃² + √2{c₀(c₁ - c₃) + c₂(c₁ + c₃)}。 -/
theorem norm_sq_cubic (c₀ c₁ c₂ c₃ : ℝ) :
    ‖(c₀ : ℂ) + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3‖ ^ 2 =
      c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + √2 * (c₀ * (c₁ - c₃) + c₂ * (c₁ + c₃)) := by
  -- 実部は c₀ + (c₁ - c₃)/√2，虚部は c₂ + (c₁ + c₃)/√2
  have h : (c₀ : ℂ) + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 =
      ((c₀ + (c₁ - c₃) * (√2 / 2) : ℝ) : ℂ) + ((c₂ + (c₁ + c₃) * (√2 / 2) : ℝ) : ℂ) * I := by
    rw [show z ^ 3 = z ^ 2 * z by ring, z_sq, z_eq]
    push_cast
    linear_combination ((c₃ : ℂ) * ((√2 : ℝ) : ℂ) / 2) * I_sq
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h, Complex.sq_norm, normSq_add_mul_I]
  linear_combination (((c₁ - c₃) ^ 2 + (c₁ + c₃) ^ 2) / 4) * hs

/-- √2 は無理数だから，整数 A, B について A + B√2 = 0 ならば A = B = 0。 -/
theorem eq_zero_of_add_mul_sqrt_two_eq_zero {A B : ℤ} (h : (A : ℝ) + B * √2 = 0) :
    A = 0 ∧ B = 0 := by
  have hB : B = 0 := by
    by_contra hB
    have hB' : (B : ℝ) ≠ 0 := Int.cast_ne_zero.2 hB
    refine irrational_sqrt_two ⟨(-A / B : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hB']
    linarith
  subst hB
  refine ⟨?_, rfl⟩
  simpa using h

/-- 整数 c₀, …, c₃ について |c₀ + c₁z + c₂z² + c₃z³| = 1 ならば，√2 が無理数であることから
c₀² + c₁² + c₂² + c₃² = 1 かつ c₀(c₁ - c₃) + c₂(c₁ + c₃) = 0。 -/
theorem sum_sq_eq_one_of_norm_eq_one {c₀ c₁ c₂ c₃ : ℤ}
    (h : ‖(c₀ : ℂ) + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3‖ = 1) :
    c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 1 ∧ c₀ * (c₁ - c₃) + c₂ * (c₁ + c₃) = 0 := by
  have h2 := norm_sq_cubic c₀ c₁ c₂ c₃
  push_cast at h2
  rw [h, one_pow] at h2
  obtain ⟨hA, hB⟩ := eq_zero_of_add_mul_sqrt_two_eq_zero
    (A := c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 - 1) (B := c₀ * (c₁ - c₃) + c₂ * (c₁ + c₃))
    (by push_cast; linarith)
  exact ⟨by linarith, hB⟩

/-- (2) |a₀ + a₁z| = 1 となる整数の組 (a₀, a₁) は (1, 0)，(-1, 0)，(0, 1)，(0, -1)。 -/
theorem part2 :
    {(a₀, a₁) : ℤ × ℤ | ‖(a₀ : ℂ) + a₁ * z‖ = 1} = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
  ext ⟨a₀, a₁⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    -- a₀² + a₁² - 1 + √2 a₀a₁ = 0 より a₀² + a₁² = 1，a₀a₁ = 0
    obtain ⟨h₁, h₂⟩ := sum_sq_eq_one_of_norm_eq_one (c₀ := a₀) (c₁ := a₁) (c₂ := 0) (c₃ := 0)
      (by simpa using h)
    have h₂' : a₀ * a₁ = 0 := by linarith
    rcases mul_eq_zero.1 h₂' with rfl | rfl
    · -- a₀ = 0 のとき a₁² = 1
      have h₃ : (a₁ - 1) * (a₁ + 1) = 0 := by linear_combination h₁
      rcases mul_eq_zero.1 h₃ with h₄ | h₄
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith⟩))
    · -- a₁ = 0 のとき a₀² = 1
      have h₃ : (a₀ - 1) * (a₀ + 1) = 0 := by linear_combination h₁
      rcases mul_eq_zero.1 h₃ with h₄ | h₄
      · exact Or.inl ⟨by linarith, rfl⟩
      · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [norm_z]

/-- (3) の条件：w はある整数 a₀, a₁, …, aₙ（n ≥ 0）により w = a₀ + a₁z + ⋯ + aₙzⁿ と表される。 -/
def IsIntPoly (w : ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin (n + 1) → ℤ), w = ∑ k : Fin (n + 1), (a k : ℂ) * z ^ (k : ℕ)

/-- z⁴ = -1 より，z^k（k ≥ 0）は整数 c₀, …, c₃ により c₀ + c₁z + c₂z² + c₃z³ と表される。 -/
theorem exists_cubic_z_pow (k : ℕ) :
    ∃ c₀ c₁ c₂ c₃ : ℤ, z ^ k = c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 := by
  induction k with
  | zero => exact ⟨1, 0, 0, 0, by simp⟩
  | succ k ih =>
    obtain ⟨c₀, c₁, c₂, c₃, h⟩ := ih
    refine ⟨-c₃, c₀, c₁, c₂, ?_⟩
    rw [pow_succ, h]
    push_cast
    linear_combination (c₃ : ℂ) * z_pow_four

/-- 整数 a₀, …, aₙ により a₀ + a₁z + ⋯ + aₙzⁿ と表される w は，整数 c₀, …, c₃ により
c₀ + c₁z + c₂z² + c₃z³ と表される。 -/
theorem exists_cubic_of_isIntPoly {w : ℂ} (hw : IsIntPoly w) :
    ∃ c₀ c₁ c₂ c₃ : ℤ, w = c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 := by
  obtain ⟨n, a, rfl⟩ := hw
  refine Finset.sum_induction _
    (fun w : ℂ ↦ ∃ c₀ c₁ c₂ c₃ : ℤ, w = c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3) ?_
    ⟨0, 0, 0, 0, by simp⟩ ?_
  · rintro _ _ ⟨c₀, c₁, c₂, c₃, rfl⟩ ⟨d₀, d₁, d₂, d₃, rfl⟩
    exact ⟨c₀ + d₀, c₁ + d₁, c₂ + d₂, c₃ + d₃, by push_cast; ring⟩
  · intro k _
    obtain ⟨c₀, c₁, c₂, c₃, h⟩ := exists_cubic_z_pow k
    exact ⟨a k * c₀, a k * c₁, a k * c₂, a k * c₃, by rw [h]; push_cast; ring⟩

/-- 整数の2乗4つの和が 1 ならば，どれか1つが ±1 で他はすべて 0。 -/
theorem eq_of_sum_sq_eq_one {c₀ c₁ c₂ c₃ : ℤ} (h : c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 1) :
    ((c₀ = 1 ∨ c₀ = -1) ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) ∨
    (c₀ = 0 ∧ (c₁ = 1 ∨ c₁ = -1) ∧ c₂ = 0 ∧ c₃ = 0) ∨
    (c₀ = 0 ∧ c₁ = 0 ∧ (c₂ = 1 ∨ c₂ = -1) ∧ c₃ = 0) ∨
    (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ (c₃ = 1 ∨ c₃ = -1)) := by
  -- 2乗が 1 以下の整数は 0，±1，2乗が 0 以下の整数は 0
  have key (c : ℤ) (hc : c ^ 2 ≤ 1) : c = 0 ∨ c = 1 ∨ c = -1 := by
    have h₁ : -1 ≤ c := by nlinarith
    have h₂ : c ≤ 1 := by nlinarith
    omega
  have zero (c : ℤ) (hc : c ^ 2 ≤ 0) : c = 0 := by
    nlinarith
  have s₀ := sq_nonneg c₀
  have s₁ := sq_nonneg c₁
  have s₂ := sq_nonneg c₂
  have s₃ := sq_nonneg c₃
  rcases key c₀ (by linarith) with rfl | rfl | rfl
  · rcases key c₁ (by linarith) with rfl | rfl | rfl
    · rcases key c₂ (by linarith) with rfl | rfl | rfl
      · rcases key c₃ (by linarith) with rfl | rfl | rfl
        · norm_num at h
        · simp
        · simp
      · simp [zero c₃ (by linarith)]
      · simp [zero c₃ (by linarith)]
    · simp [zero c₂ (by linarith), zero c₃ (by linarith)]
    · simp [zero c₂ (by linarith), zero c₃ (by linarith)]
  · simp [zero c₁ (by linarith), zero c₂ (by linarith), zero c₃ (by linarith)]
  · simp [zero c₁ (by linarith), zero c₂ (by linarith), zero c₃ (by linarith)]

/-- z^k（k ≥ 0）は a₀ + a₁z + ⋯ + a_k z^k（a_k = 1，他は 0）と表される。 -/
theorem isIntPoly_z_pow (k : ℕ) : IsIntPoly (z ^ k) := by
  refine ⟨k, fun j ↦ if (j : ℕ) = k then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single (Fin.last k)]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext (by simpa using h))
    simp [this]
  · simp

/-- (3) |w| = 1 かつ整数 a₀, …, aₙ により w = a₀ + a₁z + ⋯ + aₙzⁿ と表される w は
z^k（k = 0, 1, …, 7）。 -/
theorem part3 : {w : ℂ | ‖w‖ = 1 ∧ IsIntPoly w} = {w | ∃ k : ℕ, k ≤ 7 ∧ w = z ^ k} := by
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, hw⟩
    obtain ⟨c₀, c₁, c₂, c₃, rfl⟩ := exists_cubic_of_isIntPoly hw
    obtain ⟨h₁, -⟩ := sum_sq_eq_one_of_norm_eq_one hn
    rcases eq_of_sum_sq_eq_one h₁ with ⟨rfl | rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl | rfl⟩
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨4, by norm_num, by simp [z_pow_four]⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨5, by norm_num, by simp [show z ^ 5 = z ^ 4 * z by ring, z_pow_four]⟩
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨6, by norm_num, by simp [show z ^ 6 = z ^ 4 * z ^ 2 by ring, z_pow_four]⟩
    · exact ⟨3, by norm_num, by simp⟩
    · exact ⟨7, by norm_num, by simp [show z ^ 7 = z ^ 4 * z ^ 3 by ring, z_pow_four]⟩
  · rintro ⟨k, -, rfl⟩
    exact ⟨by rw [norm_pow, norm_z, one_pow], isIntPoly_z_pow k⟩

namespace Alt.CompletingSquare

/-- 実数 a₀, a₁ について |a₀ + a₁z|² = (a₀ + a₁/√2)² + a₁²/2。 -/
theorem norm_sq_linear (a₀ a₁ : ℝ) :
    ‖(a₀ : ℂ) + a₁ * z‖ ^ 2 = (a₀ + a₁ * (√2 / 2)) ^ 2 + a₁ ^ 2 / 2 := by
  have h := norm_sq_cubic a₀ a₁ 0 0
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ofReal_zero, zero_mul, add_zero] at h
  rw [h]
  linear_combination (-a₁ ^ 2 / 4) * hs

/-- |a₀ + a₁z| = 1 となる整数 a₀, a₁ について，a₁²/2 ≤ 1 より a₁ は -1，0，1 のいずれか。 -/
theorem a₁_eq {a₀ a₁ : ℤ} (h : ‖(a₀ : ℂ) + a₁ * z‖ = 1) : a₁ = -1 ∨ a₁ = 0 ∨ a₁ = 1 := by
  have h2 := norm_sq_linear a₀ a₁
  push_cast at h2
  rw [h, one_pow] at h2
  have h3 : (a₁ : ℝ) ^ 2 ≤ 2 := by nlinarith [sq_nonneg ((a₀ : ℝ) + a₁ * (√2 / 2))]
  have h4 : a₁ ^ 2 ≤ 2 := by exact_mod_cast h3
  have h5 : -1 ≤ a₁ := by nlinarith
  have h6 : a₁ ≤ 1 := by nlinarith
  omega

/-- 整数 a が a(a + √2) = 0 を満たせば a = 0（√2 は無理数だから a = -√2 とはならない）。 -/
theorem eq_zero_of_mul_add_sqrt_two {a : ℤ} (h : (a : ℝ) * (a + √2) = 0) : a = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact_mod_cast h
  · exact absurd (by push_cast; linarith) (irrational_sqrt_two.ne_int (-a))

/-- (2) 別解（平方完成による a₁ の絞り込み）：|a₀ + a₁z| = 1 となる整数の組 (a₀, a₁) は
(1, 0)，(-1, 0)，(0, 1)，(0, -1)。 -/
theorem part2 :
    {(a₀, a₁) : ℤ × ℤ | ‖(a₀ : ℂ) + a₁ * z‖ = 1} = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
  ext ⟨a₀, a₁⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have h2 := norm_sq_linear a₀ a₁
    push_cast at h2
    rw [h, one_pow] at h2
    have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rcases a₁_eq h with rfl | rfl | rfl
    · -- a₁ = -1 のとき (a₀ - 1/√2)² = 1/2 より a₀ = 0，√2
      have h3 : ((-a₀ : ℤ) : ℝ) * ((-a₀ : ℤ) + √2) = 0 := by
        push_cast
        linear_combination -h2 - (1 / 4) * hs
      have h4 := eq_zero_of_mul_add_sqrt_two h3
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, rfl⟩))
    · -- a₁ = 0 のとき a₀² = 1
      have h3 : (a₀ - 1) * (a₀ + 1) = 0 := by
        have : (a₀ : ℝ) ^ 2 = 1 := by linear_combination -h2
        have : a₀ ^ 2 = 1 := by exact_mod_cast this
        linear_combination this
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inl ⟨by linarith, rfl⟩
      · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
    · -- a₁ = 1 のとき (a₀ + 1/√2)² = 1/2 より a₀ = 0，-√2
      have h3 : (a₀ : ℝ) * (a₀ + √2) = 0 := by
        linear_combination -h2 - (1 / 4) * hs
      have h4 := eq_zero_of_mul_add_sqrt_two h3
      exact Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [norm_z]

end Alt.CompletingSquare

namespace Alt.RealImag

/-- z^k（k ≥ 0）の実部・虚部は 0，±1，±1/√2 のいずれかだから，整数 p, q, r, s により
z^k = (p + q/√2) + (r + s/√2)i と表される。 -/
theorem exists_form_z_pow (k : ℕ) : ∃ p q r s : ℤ,
    z ^ k = ((p + q * (√2 / 2) : ℝ) : ℂ) + ((r + s * (√2 / 2) : ℝ) : ℂ) * I := by
  -- z² = i を掛けると実部と虚部が入れ替わるので，k = 0, 1 から 2 つ飛ばしに確かめる
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨1, 0, 0, 0, by simp⟩
  | one => exact ⟨0, 1, 0, 1, by rw [pow_one, z_eq]; push_cast; ring⟩
  | more k ih _ =>
    obtain ⟨p, q, r, s, h⟩ := ih
    refine ⟨-r, -s, p, q, ?_⟩
    rw [pow_add, z_sq, h]
    push_cast
    linear_combination ((r : ℂ) + s * (((√2 : ℝ) : ℂ) / 2)) * I_sq

/-- 整数 a₀, …, aₙ により a₀ + a₁z + ⋯ + aₙzⁿ と表される w は，整数 p, q, r, s により
w = (p + q/√2) + (r + s/√2)i と表される。 -/
theorem exists_form_of_isIntPoly {w : ℂ} (hw : IsIntPoly w) : ∃ p q r s : ℤ,
    w = ((p + q * (√2 / 2) : ℝ) : ℂ) + ((r + s * (√2 / 2) : ℝ) : ℂ) * I := by
  obtain ⟨n, a, rfl⟩ := hw
  refine Finset.sum_induction _ (fun w : ℂ ↦ ∃ p q r s : ℤ,
    w = ((p + q * (√2 / 2) : ℝ) : ℂ) + ((r + s * (√2 / 2) : ℝ) : ℂ) * I) ?_
    ⟨0, 0, 0, 0, by simp⟩ ?_
  · rintro _ _ ⟨p, q, r, s, rfl⟩ ⟨p', q', r', s', rfl⟩
    exact ⟨p + p', q + q', r + r', s + s', by push_cast; ring⟩
  · intro k _
    obtain ⟨p, q, r, s, h⟩ := exists_form_z_pow k
    exact ⟨a k * p, a k * q, a k * r, a k * s, by rw [h]; push_cast; ring⟩

/-- 整数 p, q, r, s について |(p + q/√2) + (r + s/√2)i| = 1 ならば，√2 が無理数であることから
p² + r² + (q² + s²)/2 = 1 かつ pq + rs = 0。 -/
theorem eq_of_norm_eq_one {p q r s : ℤ}
    (h : ‖((p + q * (√2 / 2) : ℝ) : ℂ) + ((r + s * (√2 / 2) : ℝ) : ℂ) * I‖ = 1) :
    2 * p ^ 2 + 2 * r ^ 2 + q ^ 2 + s ^ 2 = 2 ∧ p * q + r * s = 0 := by
  have h2 : ‖((p + q * (√2 / 2) : ℝ) : ℂ) + ((r + s * (√2 / 2) : ℝ) : ℂ) * I‖ ^ 2 = 1 := by
    rw [h, one_pow]
  rw [Complex.sq_norm, normSq_add_mul_I] at h2
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hA, hB⟩ := eq_zero_of_add_mul_sqrt_two_eq_zero
    (A := 2 * p ^ 2 + 2 * r ^ 2 + q ^ 2 + s ^ 2 - 2) (B := 2 * (p * q + r * s))
    (by push_cast; linear_combination 2 * h2 - (((q : ℝ) ^ 2 + s ^ 2) / 2) * hs)
  exact ⟨by linarith, by linarith⟩

/-- 整数 p, q, r, s が p² + r² + (q² + s²)/2 = 1 を満たせば，(p² + r², q² + s²) = (1, 0)，(0, 2) で，
(p, r, q, s) = (±1, 0, 0, 0)，(0, ±1, 0, 0)，(0, 0, ±1, ±1)（複号任意）。 -/
theorem eq_of_sum_eq_two {p q r s : ℤ} (h : 2 * p ^ 2 + 2 * r ^ 2 + q ^ 2 + s ^ 2 = 2) :
    ((p = 1 ∨ p = -1) ∧ r = 0 ∧ q = 0 ∧ s = 0) ∨
    (p = 0 ∧ (r = 1 ∨ r = -1) ∧ q = 0 ∧ s = 0) ∨
    (p = 0 ∧ r = 0 ∧ (q = 1 ∨ q = -1) ∧ (s = 1 ∨ s = -1)) := by
  -- 2乗が 2 以下の整数は 0，±1，2乗が 0 以下の整数は 0
  have key (c : ℤ) (hc : c ^ 2 ≤ 2) : c = 0 ∨ c = 1 ∨ c = -1 := by
    have h₁ : -1 ≤ c := by nlinarith
    have h₂ : c ≤ 1 := by nlinarith
    omega
  have zero (c : ℤ) (hc : c ^ 2 ≤ 0) : c = 0 := by
    nlinarith
  have hp := sq_nonneg p
  have hq := sq_nonneg q
  have hr := sq_nonneg r
  have hs := sq_nonneg s
  rcases key p (by linarith) with rfl | rfl | rfl
  · rcases key r (by linarith) with rfl | rfl | rfl
    · rcases key q (by linarith) with rfl | rfl | rfl
      · rcases key s (by linarith) with rfl | rfl | rfl <;> norm_num at h
      · rcases key s (by linarith) with rfl | rfl | rfl
        · norm_num at h
        · simp
        · simp
      · rcases key s (by linarith) with rfl | rfl | rfl
        · norm_num at h
        · simp
        · simp
    · simp [zero q (by linarith), zero s (by linarith)]
    · simp [zero q (by linarith), zero s (by linarith)]
  · simp [zero r (by linarith), zero q (by linarith), zero s (by linarith)]
  · simp [zero r (by linarith), zero q (by linarith), zero s (by linarith)]

/-- (3) 別解（実部・虚部を整数 + 整数/√2 の形に表す）：|w| = 1 かつ整数 a₀, …, aₙ により
w = a₀ + a₁z + ⋯ + aₙzⁿ と表される w は z^k（k = 0, 1, …, 7）。 -/
theorem part3 : {w : ℂ | ‖w‖ = 1 ∧ IsIntPoly w} = {w | ∃ k : ℕ, k ≤ 7 ∧ w = z ^ k} := by
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, hw⟩
    obtain ⟨p, q, r, s, rfl⟩ := exists_form_of_isIntPoly hw
    obtain ⟨h₁, -⟩ := eq_of_norm_eq_one hn
    rcases eq_of_sum_eq_two h₁ with ⟨rfl | rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl | rfl, rfl | rfl⟩
    · -- w = 1
      exact ⟨0, by norm_num, by simp⟩
    · -- w = -1
      exact ⟨4, by norm_num, by simp [z_pow_four]⟩
    · -- w = i
      exact ⟨2, by norm_num, by simp [z_sq]⟩
    · -- w = -i
      exact ⟨6, by norm_num, by simp [show z ^ 6 = z ^ 4 * z ^ 2 by ring, z_pow_four, z_sq]⟩
    · -- w = (1 + i)/√2
      exact ⟨1, by norm_num, by rw [pow_one, z_eq]; push_cast; ring⟩
    · -- w = (1 - i)/√2
      refine ⟨7, by norm_num, ?_⟩
      rw [show z ^ 7 = z ^ 4 * z ^ 2 * z by ring, z_pow_four, z_sq, z_eq]
      push_cast
      linear_combination (((√2 : ℝ) : ℂ) / 2) * I_sq
    · -- w = (-1 + i)/√2
      refine ⟨3, by norm_num, ?_⟩
      rw [show z ^ 3 = z ^ 2 * z by ring, z_sq, z_eq]
      push_cast
      linear_combination (-((√2 : ℝ) : ℂ) / 2) * I_sq
    · -- w = (-1 - i)/√2
      refine ⟨5, by norm_num, ?_⟩
      rw [show z ^ 5 = z ^ 4 * z by ring, z_pow_four, z_eq]
      push_cast
      ring
  · rintro ⟨k, -, rfl⟩
    exact ⟨by rw [norm_pow, norm_z, one_pow], isIntPoly_z_pow k⟩

end Alt.RealImag

namespace Alt.Kronecker

/-- z は 1 の原始 8 乗根。 -/
theorem isPrimitiveRoot_z : IsPrimitiveRoot z 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : cexp (2 * π * I / (8 : ℕ)) = z := by
    rw [z_eq_exp]
    congr 1
    push_cast
    ring
  rwa [e] at h

/-- ℚ(z) は ℚ の 8 分体。 -/
theorem isCyclotomicExtension_adjoin_z :
    IsCyclotomicExtension {8} ℚ (IntermediateField.adjoin ℚ {z}) :=
  isPrimitiveRoot_z.intermediateField_adjoin_isCyclotomicExtension ℚ

/-- 8 分体 ℚ(z) に含まれる 1 のべき根は 1 の 8 乗根。 -/
theorem pow_eight_eq_one {x : IntermediateField.adjoin ℚ {z}} (hx : IsOfFinOrder x) :
    x ^ 8 = 1 := by
  have := isCyclotomicExtension_adjoin_z
  have : NumberField (IntermediateField.adjoin ℚ {z}) :=
    IsCyclotomicExtension.numberField {8} ℚ _
  let ζ : IntermediateField.adjoin ℚ {z} := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  have hζ : IsPrimitiveRoot ζ 8 := IsPrimitiveRoot.coe_submonoidClass_iff.mp isPrimitiveRoot_z
  have hl := IsPrimitiveRoot.orderOf x
  have hpos : orderOf x ≠ 0 := (orderOf_pos_iff.2 hx).ne'
  -- x の位数 l は 2 · 8 の約数で，φ(lcm(l, 8)) ≤ [ℚ(z) : ℚ] = φ(8) = 4
  have hdvd : orderOf x ∣ 2 ^ 4 := hl.dvd_of_isCyclotomicExtension 8 hpos
  have htot := hl.lcm_totient_le_finrank hζ (K := ℚ)
    (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos (Nat.pos_of_ne_zero hpos) (by norm_num)))
  rw [IsCyclotomicExtension.Rat.finrank 8] at htot
  obtain ⟨m, hm, hm'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  rw [hm'] at htot
  -- l = 16 とすると φ(lcm(16, 8)) = 8 > 4 となり矛盾
  have hm3 : m ≤ 3 := by
    by_contra h
    have : m = 4 := by omega
    subst this
    revert htot
    decide
  have h8 : orderOf x ∣ 8 := hm' ▸ pow_dvd_pow 2 hm3
  exact orderOf_dvd_iff_pow_eq_one.1 h8

/-- |w| = 1 かつ w が整数係数の z の多項式で表されるならば，w は ℚ(z) の代数的整数で，
その共役の絶対値はすべて 1 だから，クロネッカーの定理より 1 のべき根。 -/
theorem exists_isOfFinOrder {w : ℂ} (hn : ‖w‖ = 1) (hw : IsIntPoly w) :
    ∃ x : IntermediateField.adjoin ℚ {z}, (x : ℂ) = w ∧ IsOfFinOrder x := by
  have := isCyclotomicExtension_adjoin_z
  have : NumberField (IntermediateField.adjoin ℚ {z}) :=
    IsCyclotomicExtension.numberField {8} ℚ _
  obtain ⟨n, a, rfl⟩ := hw
  let ζ : IntermediateField.adjoin ℚ {z} := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  have hζ : IsPrimitiveRoot ζ 8 := IsPrimitiveRoot.coe_submonoidClass_iff.mp isPrimitiveRoot_z
  let x : IntermediateField.adjoin ℚ {z} := ∑ k : Fin (n + 1), (a k : _) * ζ ^ (k : ℕ)
  -- y は x の「複素共役」に当たる元（ζ⁸ = 1 より ζ ≠ 0 で，ζ⁻¹ = ζ⁷ は ζ の共役）
  let y : IntermediateField.adjoin ℚ {z} := ∑ k : Fin (n + 1), (a k : _) * ζ⁻¹ ^ (k : ℕ)
  have hxw : (x : ℂ) = ∑ k : Fin (n + 1), (a k : ℂ) * z ^ (k : ℕ) := by
    simp [x, ζ]
  -- 埋め込み φ : ℚ(z) → ℂ について，φ(ζ)⁸ = 1 より |φ(ζ)| = 1 だから，φ(x) の複素共役は φ(y)
  have hconj (φ : IntermediateField.adjoin ℚ {z} →+* ℂ) :
      (starRingEnd ℂ) (φ x) = φ y := by
    have h1 : ‖φ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := 8)
      (by rw [← map_pow, hζ.pow_eq_one, map_one]) (by norm_num)
    simp only [x, y, map_sum, map_mul, map_pow, map_intCast, map_inv₀, Complex.inv_eq_conj h1]
  -- x y = w w̄ = |w|² = 1
  have hxy : x * y = 1 := by
    have h : (starRingEnd ℂ) (x : ℂ) = (y : ℂ) :=
      hconj (algebraMap (IntermediateField.adjoin ℚ {z}) ℂ)
    have h' : ((x * y : IntermediateField.adjoin ℚ {z}) : ℂ) = 1 := by
      rw [MulMemClass.coe_mul, ← h, Complex.mul_conj', hxw, hn]
      norm_num
    exact Subtype.ext h'
  -- よって |φ(x)|² = φ(x y) = 1
  have hnorm (φ : IntermediateField.adjoin ℚ {z} →+* ℂ) : ‖φ x‖ = 1 := by
    have h : φ x * (starRingEnd ℂ) (φ x) = 1 := by rw [hconj, ← map_mul, hxy, map_one]
    rw [Complex.mul_conj'] at h
    have h' : ‖φ x‖ ^ 2 = 1 := by exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
  have hint : IsIntegral ℤ x :=
    IsIntegral.sum _ fun k _ ↦ (isIntegral_algebraMap (x := a k)).mul
      ((hζ.isIntegral (by norm_num)).pow _)
  obtain ⟨N, hN, hxN⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one
    (IntermediateField.adjoin ℚ {z}) ℂ hint hnorm
  exact ⟨x, hxw, isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hxN⟩⟩

/-- (3) 別解（クロネッカーの定理）：|w| = 1 かつ整数 a₀, …, aₙ により w = a₀ + a₁z + ⋯ + aₙzⁿ と
表される w は z^k（k = 0, 1, …, 7）。 -/
theorem part3 : {w : ℂ | ‖w‖ = 1 ∧ IsIntPoly w} = {w | ∃ k : ℕ, k ≤ 7 ∧ w = z ^ k} := by
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, hw⟩
    obtain ⟨x, rfl, hx⟩ := exists_isOfFinOrder hn hw
    have h8 : (x : ℂ) ^ 8 = 1 := by exact_mod_cast congrArg Subtype.val (pow_eight_eq_one hx)
    obtain ⟨k, hk, hk'⟩ := isPrimitiveRoot_z.eq_pow_of_pow_eq_one h8
    exact ⟨k, by omega, hk'.symm⟩
  · rintro ⟨k, -, rfl⟩
    exact ⟨by rw [norm_pow, norm_z, one_pow], isIntPoly_z_pow k⟩

end Alt.Kronecker

end NyushiMath.Chiba.Y2026.General.Problem07
