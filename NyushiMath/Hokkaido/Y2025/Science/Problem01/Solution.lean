module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 北海道大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Science.Problem01

/-- 数列 {aₙ} の条件：a₁ = α で公比が r の等比数列（a_{n+1} = r aₙ (n = 1, 2, 3, …)）。 -/
def IsGeom (α r : ℝ) (a : ℕ → ℝ) : Prop :=
  a 1 = α ∧ ∀ n : ℕ, 1 ≤ n → a (n + 1) = r * a n

/-- 条件を満たす数列が存在する：aₙ = α rⁿ⁻¹ は条件を満たす。 -/
theorem exists_isGeom (α r : ℝ) : ∃ a, IsGeom α r a := by
  refine ⟨fun n ↦ α * r ^ (n - 1), by simp, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  ring

/-- 数列 {bₙ}：bₙ = log_{aₙ}(a_{n+1}) (n = 1, 2, 3, …)。 -/
noncomputable def b (a : ℕ → ℝ) (n : ℕ) : ℝ := Real.logb (a n) (a (n + 1))

/-- 一般項：a_{n+1} = α rⁿ (n = 0, 1, 2, …)。 -/
theorem a_succ {α r : ℝ} {a : ℕ → ℝ} (ha : IsGeom α r a) (n : ℕ) : a (n + 1) = α * r ^ n := by
  rw [← ha.1]
  simpa using NyushiMath.eq_mul_pow_of_succ_of_one_le ha.2 (Nat.le_add_left 1 n)

/-- α > 1，r > 1 より aₙ > 1 (n = 1, 2, 3, …)。特に bₙ の底と真数は 1 より大きく，対数が定義される。 -/
theorem one_lt_a {α r : ℝ} (hα : 1 < α) (hr : 1 < r) {a : ℕ → ℝ} (ha : IsGeom α r a)
    {n : ℕ} (hn : 1 ≤ n) : 1 < a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [a_succ ha k]
  nlinarith [one_le_pow₀ (n := k) hr.le]

/-- 底の変換：aₙ > 1 のとき，底を α にそろえると bₙ = log_α a_{n+1} / log_α aₙ。 -/
theorem b_eq_div {α : ℝ} (hα : 1 < α) {a : ℕ → ℝ} {n : ℕ} (h : 1 < a n) :
    b a n = Real.logb α (a (n + 1)) / Real.logb α (a n) := by
  rw [eq_div_iff (Real.logb_pos hα h).ne']
  have hlα : Real.log α ≠ 0 := (Real.log_pos hα).ne'
  have hla : Real.log (a n) ≠ 0 := (Real.log_pos h).ne'
  unfold b Real.logb
  field_simp

/-- log_α a_{n+1} = log_α (α rⁿ) = 1 + n log_α r (n = 0, 1, 2, …)。 -/
theorem logb_a_succ {α r : ℝ} (hα : 1 < α) (hr : 1 < r) {a : ℕ → ℝ} (ha : IsGeom α r a)
    (n : ℕ) : Real.logb α (a (n + 1)) = 1 + n * Real.logb α r := by
  rw [a_succ ha n, Real.logb_mul (by positivity) (by positivity), Real.logb_self_eq_one hα,
    Real.logb_pow]

/-- (1) bₙ = (1 + n log_α r)/(1 + (n - 1) log_α r) (n = 1, 2, 3, …)。 -/
theorem part1 {α r : ℝ} (hα : 1 < α) (hr : 1 < r) {a : ℕ → ℝ} (ha : IsGeom α r a)
    {n : ℕ} (hn : 1 ≤ n) :
    b a n = (1 + n * Real.logb α r) / (1 + ((n : ℝ) - 1) * Real.logb α r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [b_eq_div hα (one_lt_a hα hr ha hn), logb_a_succ hα hr ha, logb_a_succ hα hr ha]
  push_cast
  ring_nf

/-- log_α r = 1/2 ⟺ r = α^(1/2) = √α。 -/
theorem logb_eq_half_iff {α r : ℝ} (hα : 1 < α) (hr : 1 < r) :
    Real.logb α r = 1 / 2 ↔ r = √α := by
  rw [Real.logb_eq_iff_rpow_eq (by linarith) hα.ne' (by linarith), Real.sqrt_eq_rpow, eq_comm]

/-- n = 1 のとき (1) より b₁ = 1 + log_α r。 -/
theorem b_one {α r : ℝ} (hα : 1 < α) (hr : 1 < r) {a : ℕ → ℝ} (ha : IsGeom α r a) :
    b a 1 = 1 + Real.logb α r := by
  rw [part1 hα hr ha le_rfl]
  norm_num

/-- log_α r = 1/2 のとき (1) より bₙ = (1 + n/2)/(1 + (n - 1)/2) = (n + 2)/(n + 1)。 -/
theorem b_of_logb_eq_half {α r : ℝ} (hα : 1 < α) (hr : 1 < r) {a : ℕ → ℝ} (ha : IsGeom α r a)
    (hc : Real.logb α r = 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    b a n = ((n : ℝ) + 2) / (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [part1 hα hr ha hn, hc, div_eq_div_iff (by nlinarith) (by positivity)]
  ring

/-- (2) すべての自然数 n について bₙ = (n + 2)/(n + 1) が成り立つための必要十分条件は r = √α。 -/
theorem part2 {α r : ℝ} (hα : 1 < α) (hr : 1 < r) {a : ℕ → ℝ} (ha : IsGeom α r a) :
    (∀ n : ℕ, 1 ≤ n → b a n = ((n : ℝ) + 2) / (n + 1)) ↔ r = √α := by
  rw [← logb_eq_half_iff hα hr]
  constructor
  · intro h
    have h₁ := h 1 le_rfl
    rw [b_one hα hr ha] at h₁
    norm_num at h₁
    linarith
  · intro hc n hn
    exact b_of_logb_eq_half hα hr ha hc hn

/-- r = √α のとき a_{n+1} = α (√α)ⁿ = α^((n + 2)/2) (n = 0, 1, 2, …)。 -/
theorem a_succ_eq_rpow {α : ℝ} (hα : 1 < α) {a : ℕ → ℝ} (ha : IsGeom α √α a) (n : ℕ) :
    a (n + 1) = α ^ (((n : ℝ) + 2) / 2) := by
  have hα₀ : 0 < α := by linarith
  rw [a_succ ha n, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hα₀.le]
  conv_lhs => arg 1; rw [← Real.rpow_one α]
  rw [← Real.rpow_add hα₀]
  congr 1
  ring

/-- r = √α のとき a₁a₂ = α^(5/2)，a₁a₂a₃ = α^(9/2)，a₁a₂a₃a₄ = α⁷。 -/
theorem prod_eq {α : ℝ} (hα : 1 < α) {a : ℕ → ℝ} (ha : IsGeom α √α a) :
    a 1 * a 2 = α ^ ((5 : ℝ) / 2) ∧ a 1 * a 2 * a 3 = α ^ ((9 : ℝ) / 2) ∧
      a 1 * a 2 * a 3 * a 4 = α ^ (7 : ℝ) := by
  have hα₀ : 0 < α := by linarith
  rw [a_succ_eq_rpow hα ha 0, a_succ_eq_rpow hα ha 1, a_succ_eq_rpow hα ha 2,
    a_succ_eq_rpow hα ha 3, ← Real.rpow_add hα₀, ← Real.rpow_add hα₀, ← Real.rpow_add hα₀]
  norm_num

/-- 0 以上の実数 X の整数部分が k + 1 桁 ⟺ 10ᵏ ≤ X < 10^(k+1)。 -/
theorem digits_length_floor_eq_iff {X : ℝ} (hX : 0 ≤ X) (k : ℕ) :
    (Nat.digits 10 ⌊X⌋₊).length = k + 1 ↔ (10 : ℝ) ^ k ≤ X ∧ X < 10 ^ (k + 1) := by
  rw [le_antisymm_iff, and_comm, Nat.digits_length_le_iff (by norm_num),
    Nat.add_one_le_iff, Nat.lt_digits_length_iff (by norm_num), Nat.le_floor_iff hX,
    Nat.floor_lt hX]
  push_cast
  rfl

/-- α > 0，c > 0 のとき 10ˢ ≤ α^c ⟺ 10^(s/c) ≤ α（両辺を 1/c 乗する）。 -/
theorem ten_rpow_le_rpow_iff {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (s : ℝ) :
    (10 : ℝ) ^ s ≤ α ^ c ↔ (10 : ℝ) ^ (s / c) ≤ α := by
  rw [← Real.rpow_le_rpow_iff (by positivity) hα.le hc, ← Real.rpow_mul (by norm_num),
    div_mul_cancel₀ s hc.ne']

/-- α > 0，c > 0 のとき α^c < 10ˢ ⟺ α < 10^(s/c)（両辺を 1/c 乗する）。 -/
theorem rpow_lt_ten_rpow_iff {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (s : ℝ) :
    α ^ c < (10 : ℝ) ^ s ↔ α < (10 : ℝ) ^ (s / c) := by
  rw [← Real.rpow_lt_rpow_iff hα.le (by positivity) hc, ← Real.rpow_mul (by norm_num),
    div_mul_cancel₀ s hc.ne']

/-- α > 0，c > 0 のとき α^c の整数部分が k + 1 桁 ⟺ 10^(k/c) ≤ α < 10^((k+1)/c)。 -/
theorem digits_length_rpow_iff {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (k : ℕ) :
    (Nat.digits 10 ⌊α ^ c⌋₊).length = k + 1 ↔
      (10 : ℝ) ^ ((k : ℝ) / c) ≤ α ∧ α < (10 : ℝ) ^ (((k : ℝ) + 1) / c) := by
  rw [digits_length_floor_eq_iff (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
    ten_rpow_le_rpow_iff hα hc, rpow_lt_ten_rpow_iff hα hc]
  push_cast
  rfl

/-- 3つの範囲 10^(2/5) ≤ α < 10^(4/5)，10^(4/9) ≤ α < 10^(2/3)，10^(3/7) ≤ α < 10^(4/7) の
共通部分は，2/5 < 3/7 < 4/9，4/7 < 2/3 < 4/5 より 10^(4/9) ≤ α < 10^(4/7)。 -/
theorem inter_iff {α : ℝ} :
    ((10 : ℝ) ^ ((2 : ℝ) / 5) ≤ α ∧ α < (10 : ℝ) ^ ((4 : ℝ) / 5)) ∧
        ((10 : ℝ) ^ ((4 : ℝ) / 9) ≤ α ∧ α < (10 : ℝ) ^ ((2 : ℝ) / 3)) ∧
        ((10 : ℝ) ^ ((3 : ℝ) / 7) ≤ α ∧ α < (10 : ℝ) ^ ((4 : ℝ) / 7)) ↔
      α ∈ Set.Ico ((10 : ℝ) ^ ((4 : ℝ) / 9)) ((10 : ℝ) ^ ((4 : ℝ) / 7)) := by
  have hle : ∀ p q : ℝ, p ≤ q → (10 : ℝ) ^ p ≤ (10 : ℝ) ^ q := fun p q h ↦
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  rw [Set.mem_Ico]
  constructor
  · rintro ⟨-, ⟨hlo, -⟩, -, hhi⟩
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨(hle _ _ (by norm_num)).trans hlo, hhi.trans_le (hle _ _ (by norm_num))⟩,
      ⟨hlo, hhi.trans_le (hle _ _ (by norm_num))⟩, (hle _ _ (by norm_num)).trans hlo, hhi⟩

/-- (3) (2) の答え r = √α を代入：積 a₁a₂，a₁a₂a₃，a₁a₂a₃a₄ の整数部分がそれぞれ 2 桁，3 桁，
4 桁になるような α の範囲は 10^(4/9) ≤ α < 10^(4/7)。 -/
theorem part3 {α : ℝ} (hα : 1 < α) {a : ℕ → ℝ} (ha : IsGeom α √α a) :
    ((Nat.digits 10 ⌊a 1 * a 2⌋₊).length = 2 ∧
        (Nat.digits 10 ⌊a 1 * a 2 * a 3⌋₊).length = 3 ∧
        (Nat.digits 10 ⌊a 1 * a 2 * a 3 * a 4⌋₊).length = 4) ↔
      α ∈ Set.Ico ((10 : ℝ) ^ ((4 : ℝ) / 9)) ((10 : ℝ) ^ ((4 : ℝ) / 7)) := by
  have hα₀ : 0 < α := by linarith
  obtain ⟨h₂, h₃, h₄⟩ := prod_eq hα ha
  have e₁ := digits_length_rpow_iff hα₀ (c := 5 / 2) (by norm_num) 1
  have e₂ := digits_length_rpow_iff hα₀ (c := 9 / 2) (by norm_num) 2
  have e₃ := digits_length_rpow_iff hα₀ (c := 7) (by norm_num) 3
  norm_num at e₁ e₂ e₃ h₄
  rw [h₄, h₃, h₂, e₁, e₂, e₃]
  exact inter_iff

namespace Alt.Identity

/-- (1) の式で，bₙ = (n + 2)/(n + 1) は分母を払うと
(n + 1)(1 + n log_α r) = (n + 2)(1 + (n - 1) log_α r)，整理して 2 log_α r = 1 と同値。 -/
theorem b_eq_iff {α r : ℝ} (hα : 1 < α) (hr : 1 < r) {a : ℕ → ℝ} (ha : IsGeom α r a)
    {n : ℕ} (hn : 1 ≤ n) :
    b a n = ((n : ℝ) + 2) / (n + 1) ↔ Real.logb α r = 1 / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < Real.logb α r := Real.logb_pos hα hr
  rw [part1 hα hr ha hn, div_eq_div_iff (by nlinarith) (by positivity)]
  constructor <;> intro h
  · linear_combination h / 2
  · linear_combination 2 * h

/-- (2) 別解（恒等式の整理）：すべての自然数 n について bₙ = (n + 2)/(n + 1) が成り立つための
必要十分条件は r = √α。 -/
theorem part2 {α r : ℝ} (hα : 1 < α) (hr : 1 < r) {a : ℕ → ℝ} (ha : IsGeom α r a) :
    (∀ n : ℕ, 1 ≤ n → b a n = ((n : ℝ) + 2) / (n + 1)) ↔ r = √α := by
  rw [← logb_eq_half_iff hα hr]
  constructor
  · intro h
    exact (b_eq_iff hα hr ha le_rfl).1 (h 1 le_rfl)
  · intro hc n hn
    exact (b_eq_iff hα hr ha hn).2 hc

end Alt.Identity

namespace Alt.CommonLog

/-- α > 0，c > 0 のとき，x = log₁₀ α とおくと α^c の整数部分が k + 1 桁 ⟺ k ≤ cx < k + 1
（10ᵏ ≤ α^c < 10^(k+1) の常用対数をとる）。 -/
theorem digits_length_rpow_iff {α c : ℝ} (hα : 0 < α) (k : ℕ) :
    (Nat.digits 10 ⌊α ^ c⌋₊).length = k + 1 ↔
      (k : ℝ) ≤ c * Real.logb 10 α ∧ c * Real.logb 10 α < k + 1 := by
  have h₀ : 0 < α ^ c := by positivity
  have hlog : ∀ m : ℕ, Real.logb 10 ((10 : ℝ) ^ m) = m := fun m ↦ by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [digits_length_floor_eq_iff h₀.le,
    ← Real.logb_le_logb (b := 10) (by norm_num) (by positivity) h₀,
    ← Real.logb_lt_logb_iff (b := 10) (by norm_num) h₀ (by positivity), hlog, hlog,
    Real.logb_rpow_eq_mul_logb_of_pos hα]
  push_cast
  rfl

/-- x = log₁₀ α の3つの範囲 2/5 ≤ x < 4/5，4/9 ≤ x < 2/3，3/7 ≤ x < 4/7 の共通部分は
4/9 ≤ x < 4/7。 -/
theorem inter_iff (x : ℝ) :
    ((1 : ℝ) ≤ 5 / 2 * x ∧ 5 / 2 * x < 2) ∧ ((2 : ℝ) ≤ 9 / 2 * x ∧ 9 / 2 * x < 3) ∧
        ((3 : ℝ) ≤ 7 * x ∧ 7 * x < 4) ↔
      4 / 9 ≤ x ∧ x < 4 / 7 := by
  constructor
  · rintro ⟨-, ⟨h₁, -⟩, -, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- (3) 別解（常用対数）：(2) の答え r = √α を代入：積 a₁a₂，a₁a₂a₃，a₁a₂a₃a₄ の整数部分が
それぞれ 2 桁，3 桁，4 桁になるような α の範囲は 10^(4/9) ≤ α < 10^(4/7)。 -/
theorem part3 {α : ℝ} (hα : 1 < α) {a : ℕ → ℝ} (ha : IsGeom α √α a) :
    ((Nat.digits 10 ⌊a 1 * a 2⌋₊).length = 2 ∧
        (Nat.digits 10 ⌊a 1 * a 2 * a 3⌋₊).length = 3 ∧
        (Nat.digits 10 ⌊a 1 * a 2 * a 3 * a 4⌋₊).length = 4) ↔
      α ∈ Set.Ico ((10 : ℝ) ^ ((4 : ℝ) / 9)) ((10 : ℝ) ^ ((4 : ℝ) / 7)) := by
  have hα₀ : 0 < α := by linarith
  obtain ⟨h₂, h₃, h₄⟩ := prod_eq hα ha
  have e₁ := digits_length_rpow_iff hα₀ (c := 5 / 2) 1
  have e₂ := digits_length_rpow_iff hα₀ (c := 9 / 2) 2
  have e₃ := digits_length_rpow_iff hα₀ (c := 7) 3
  norm_num at e₁ e₂ e₃ h₄
  rw [h₄, h₃, h₂, e₁, e₂, e₃, inter_iff, Set.mem_Ico,
    ← Real.le_logb_iff_rpow_le (by norm_num) hα₀, ← Real.logb_lt_iff_lt_rpow (by norm_num) hα₀]

end Alt.CommonLog

end NyushiMath.Hokkaido.Y2025.Science.Problem01
