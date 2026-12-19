module

public import Mathlib

/-!
# 神戸大学 2025年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.LateScience.Problem02

/-- 整数 a に対する x の 2 次関数 f(x) = a²x² - 2a(a - 1)x + 2。 -/
def f (a : ℤ) (x : ℝ) : ℝ := (a : ℝ) ^ 2 * x ^ 2 - 2 * a * (a - 1) * x + 2

/-- 平方完成：a ≠ 0 のとき f(x) = a²(x - (a - 1)/a)² - (a - 1)² + 2。 -/
theorem f_eq_vertex {a : ℤ} (ha : a ≠ 0) (x : ℝ) :
    f a x = (a : ℝ) ^ 2 * (x - ((a : ℝ) - 1) / a) ^ 2 - ((a : ℝ) - 1) ^ 2 + 2 := by
  have : (a : ℝ) ≠ 0 := Int.cast_ne_zero.2 ha
  unfold f
  field_simp
  ring

/-- a ≠ 0 のとき，軸 x = (a - 1)/a からの距離（の2乗）が，整数の集合 S のどの要素でも整数 m での
値に等しく，S にない整数では m での値より大きいなら，整数 n に対する f(n) の最小値は f(m) で，
最小値をとる n は S の要素全体。 -/
theorem isLeast_of_sq_lt {a : ℤ} (ha : a ≠ 0) {S : Set ℤ} {m : ℤ}
    (hS : ∀ n ∈ S, ((n : ℝ) - ((a : ℝ) - 1) / a) ^ 2 = ((m : ℝ) - ((a : ℝ) - 1) / a) ^ 2)
    (hlt : ∀ n ∉ S,
      ((m : ℝ) - ((a : ℝ) - 1) / a) ^ 2 < ((n : ℝ) - ((a : ℝ) - 1) / a) ^ 2) :
    IsLeast (Set.range fun n : ℤ ↦ f a n) (f a m) ∧ {n : ℤ | f a n = f a m} = S := by
  have ha2 : (0 : ℝ) < (a : ℝ) ^ 2 := by
    have : (a : ℝ) ≠ 0 := Int.cast_ne_zero.2 ha
    positivity
  have hlt' : ∀ n ∉ S, f a m < f a n := fun n hn ↦ by
    rw [f_eq_vertex ha, f_eq_vertex ha]
    have := mul_lt_mul_of_pos_left (hlt n hn) ha2
    linarith
  have heq : ∀ n ∈ S, f a n = f a m := fun n hn ↦ by
    rw [f_eq_vertex ha, f_eq_vertex ha, hS n hn]
  refine ⟨⟨⟨m, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    by_cases hn : n ∈ S
    · exact (heq n hn).ge
    · exact (hlt' n hn).le
  · refine Set.ext fun n ↦ ⟨fun h ↦ ?_, heq n⟩
    by_contra hn
    exact (hlt' n hn).ne' h

/-- 軸 x = p からの距離が 1/2 未満の整数 m は，軸に最も近いただ1つの整数である。 -/
theorem sq_lt_of_abs_lt_half {p : ℝ} {m : ℤ} (hm : |(m : ℝ) - p| < 1 / 2) {n : ℤ}
    (hn : n ≠ m) : ((m : ℝ) - p) ^ 2 < ((n : ℝ) - p) ^ 2 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hm
  rcases lt_or_gt_of_ne hn with h | h
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    nlinarith
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    nlinarith

/-- 軸 x = m + 1/2 は整数 m，m + 1 からの距離がともに 1/2。 -/
theorem sq_eq_of_half {m n : ℤ} (hn : n = m ∨ n = m + 1) :
    ((n : ℝ) - (m + 1 / 2)) ^ 2 = 1 / 4 := by
  rcases hn with rfl | rfl <;> push_cast <;> ring

/-- 軸 x = m + 1/2 からの距離は，m，m + 1 以外の整数では 1/2 より大きい。 -/
theorem sq_lt_of_half {m n : ℤ} (hn : n ≠ m) (hn' : n ≠ m + 1) :
    1 / 4 < ((n : ℝ) - (m + 1 / 2)) ^ 2 := by
  rcases lt_or_gt_of_ne hn with h | h
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    nlinarith
  · have : (m : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : m + 2 ≤ n)
    nlinarith

/-- 軸 x = (a - 1)/a からの距離が 1/2 未満の整数 m があれば，整数 n に対する f(n) は
n = m のときだけ最小値 f(m) をとる。 -/
theorem isLeast_of_abs_axis_lt {a : ℤ} (ha : a ≠ 0) {m : ℤ}
    (hm : |(m : ℝ) - ((a : ℝ) - 1) / a| < 1 / 2) :
    IsLeast (Set.range fun n : ℤ ↦ f a n) (f a m) ∧ {n : ℤ | f a n = f a m} = {m} :=
  isLeast_of_sq_lt ha (fun n hn ↦ by rw [Set.mem_singleton_iff.1 hn])
    fun _ hn ↦ sq_lt_of_abs_lt_half hm hn

/-- 軸 x = (a - 1)/a が整数 m，m + 1 の中点なら，整数 n に対する f(n) は n = m，m + 1 のときだけ
最小値 f(m) をとる。 -/
theorem isLeast_of_axis_eq_half {a : ℤ} (ha : a ≠ 0) {m : ℤ}
    (hp : ((a : ℝ) - 1) / a = m + 1 / 2) :
    IsLeast (Set.range fun n : ℤ ↦ f a n) (f a m) ∧ {n : ℤ | f a n = f a m} = {m, m + 1} := by
  refine isLeast_of_sq_lt ha (fun n hn ↦ ?_) fun n hn ↦ ?_
  · rw [hp, sq_eq_of_half hn, sq_eq_of_half (Or.inl rfl)]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
    rw [hp, sq_eq_of_half (Or.inl rfl)]
    exact sq_lt_of_half hn.1 hn.2

/-- a ≥ 3 のとき，軸 x = (a - 1)/a は 1/2 < (a - 1)/a < 1 を満たし，1 との距離は 1/2 未満。 -/
theorem abs_one_sub_axis_lt_of_three_le {a : ℤ} (ha : 3 ≤ a) :
    |((1 : ℤ) : ℝ) - ((a : ℝ) - 1) / a| < 1 / 2 := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : 1 / 2 < ((a : ℝ) - 1) / a := by rw [lt_div_iff₀ (by linarith)]; linarith
  have h₂ : ((a : ℝ) - 1) / a < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
  rw [abs_lt]
  push_cast
  constructor <;> linarith

/-- a ≤ -3 のとき，軸 x = (a - 1)/a は 1 < (a - 1)/a < 3/2 を満たし，1 との距離は 1/2 未満。 -/
theorem abs_one_sub_axis_lt_of_le_neg_three {a : ℤ} (ha : a ≤ -3) :
    |((1 : ℤ) : ℝ) - ((a : ℝ) - 1) / a| < 1 / 2 := by
  have ha' : (a : ℝ) ≤ -3 := by exact_mod_cast ha
  have h₁ : 1 < ((a : ℝ) - 1) / a := by rw [lt_div_iff_of_neg (by linarith)]; linarith
  have h₂ : ((a : ℝ) - 1) / a < 3 / 2 := by rw [div_lt_iff_of_neg (by linarith)]; linarith
  rw [abs_lt]
  push_cast
  constructor <;> linarith

/-- n = 1 での値は f(1) = -a² + 2a + 2。 -/
theorem f_one (a : ℤ) : f a (1 : ℤ) = -(a : ℝ) ^ 2 + 2 * a + 2 := by
  unfold f
  push_cast
  ring

/-- (1) a = 2 のとき，整数 n に対する f(n) の最小値は 2 で，そのときの n は 0，1。 -/
theorem part1 :
    IsLeast (Set.range fun n : ℤ ↦ f 2 n) 2 ∧ {n : ℤ | f 2 n = 2} = {0, 1} := by
  -- f(n) = 4(n - 1/2)² + 1 で，軸 x = 1/2 に最も近い整数は 0，1
  have hv : f 2 (0 : ℤ) = 2 := by unfold f; norm_num
  have h := isLeast_of_axis_eq_half (a := 2) (m := 0) (by norm_num) (by norm_num)
  rwa [hv] at h

/-- (2) a > 0 のとき，整数 n に対する f(n) の最小値と，そのときの n は，a = 1 なら 2（n = 0），
a = 2 なら 2（n = 0，1），a ≥ 3 なら -a² + 2a + 2（n = 1）。 -/
theorem part2 (a : ℤ) (ha : 0 < a) :
    (a = 1 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) 2 ∧ {n : ℤ | f a n = 2} = {0}) ∨
    (a = 2 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) 2 ∧ {n : ℤ | f a n = 2} = {0, 1}) ∨
    (3 ≤ a ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-(a : ℝ) ^ 2 + 2 * a + 2) ∧
      {n : ℤ | f a n = -(a : ℝ) ^ 2 + 2 * a + 2} = {1}) := by
  rcases (by omega : a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | h
  · -- a = 1 のとき f(n) = n² + 2
    left
    have hv : f 1 (0 : ℤ) = 2 := by unfold f; norm_num
    have h := isLeast_of_abs_axis_lt (a := 1) (m := 0) (by norm_num) (by norm_num)
    rw [hv] at h
    exact ⟨rfl, h⟩
  · -- a = 2 のときは (1)
    exact Or.inr (Or.inl ⟨rfl, part1⟩)
  · -- a ≥ 3 のとき，軸に最も近い整数は 1
    right; right
    have h' := isLeast_of_abs_axis_lt (by omega) (abs_one_sub_axis_lt_of_three_le h)
    rw [f_one] at h'
    exact ⟨h, h'⟩

/-- (3) a < 0 のとき，整数 n に対する f(n) の最小値と，そのときの n は，a = -1 なら -2（n = 2），
a = -2 なら -6（n = 1，2），a ≤ -3 なら -a² + 2a + 2（n = 1）。 -/
theorem part3 (a : ℤ) (ha : a < 0) :
    (a = -1 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-2) ∧ {n : ℤ | f a n = -2} = {2}) ∨
    (a = -2 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-6) ∧ {n : ℤ | f a n = -6} = {1, 2}) ∨
    (a ≤ -3 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-(a : ℝ) ^ 2 + 2 * a + 2) ∧
      {n : ℤ | f a n = -(a : ℝ) ^ 2 + 2 * a + 2} = {1}) := by
  rcases (by omega : a = -1 ∨ a = -2 ∨ a ≤ -3) with rfl | rfl | h
  · -- a = -1 のとき f(n) = (n - 2)² - 2
    left
    have hv : f (-1) (2 : ℤ) = -2 := by unfold f; norm_num
    have h := isLeast_of_abs_axis_lt (a := -1) (m := 2) (by norm_num) (by norm_num)
    rw [hv] at h
    exact ⟨rfl, h⟩
  · -- a = -2 のとき f(n) = 4(n - 3/2)² - 7
    right; left
    have hv : f (-2) (1 : ℤ) = -6 := by unfold f; norm_num
    have h := isLeast_of_axis_eq_half (a := -2) (m := 1) (by norm_num) (by norm_num)
    rw [hv] at h
    exact ⟨rfl, h⟩
  · -- a ≤ -3 のとき，軸に最も近い整数は 1
    right; right
    have h' := isLeast_of_abs_axis_lt (by omega) (abs_one_sub_axis_lt_of_le_neg_three h)
    rw [f_one] at h'
    exact ⟨h, h'⟩

namespace Alt.Factorization

/-- k = a(n - 1) とおくと，f(n) - f(1) = k(k + 2)。 -/
theorem f_eq_f_one_add (a n : ℤ) :
    f a n = f a (1 : ℤ) + ((a * (n - 1) * (a * (n - 1) + 2) : ℤ) : ℝ) := by
  unfold f
  push_cast
  ring

/-- 整数 n について k(k + 2)（k = a(n - 1)）が c 以上で，c になるのが n ∈ S のときだけなら，
整数 n に対する f(n) の最小値は f(1) + c で，最小値をとる n は S の要素全体。 -/
theorem isLeast_of_le {a c m : ℤ} {S : Set ℤ} (hm : m ∈ S)
    (hle : ∀ n, c ≤ a * (n - 1) * (a * (n - 1) + 2))
    (hS : ∀ n, a * (n - 1) * (a * (n - 1) + 2) = c ↔ n ∈ S) :
    IsLeast (Set.range fun n : ℤ ↦ f a n) (f a (1 : ℤ) + c) ∧
      {n : ℤ | f a n = f a (1 : ℤ) + c} = S := by
  refine ⟨⟨⟨m, ?_⟩, ?_⟩, Set.ext fun n ↦ ?_⟩
  · simp only [f_eq_f_one_add a m, (hS m).2 hm]
  · rintro _ ⟨n, rfl⟩
    have : (c : ℝ) ≤ ((a * (n - 1) * (a * (n - 1) + 2) : ℤ) : ℝ) := by exact_mod_cast hle n
    simp only [f_eq_f_one_add a n]
    linarith
  · change f a n = _ ↔ n ∈ S
    rw [f_eq_f_one_add, add_right_inj, Int.cast_inj]
    exact hS n

/-- k(k + 2) = (k + 1)² - 1 ≥ -1。 -/
theorem neg_one_le_mul_add_two (k : ℤ) : -1 ≤ k * (k + 2) := by
  nlinarith [sq_nonneg (k + 1)]

/-- k(k + 2) = -1 となるのは k = -1 のときだけ。 -/
theorem mul_add_two_eq_neg_one_iff (k : ℤ) : k * (k + 2) = -1 ↔ k = -1 := by
  constructor
  · intro h
    have : (k + 1) ^ 2 = 0 := by linarith [h]
    linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
  · rintro rfl
    norm_num

/-- k(k + 2) = 0 となるのは k = 0，-2 のとき。 -/
theorem mul_add_two_eq_zero_iff (k : ℤ) : k * (k + 2) = 0 ↔ k = 0 ∨ k = -2 := by
  rw [mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- k が偶数なら k ≠ -1 なので k(k + 2) ≥ 0。 -/
theorem mul_add_two_nonneg_of_even {k : ℤ} (hk : Even k) : 0 ≤ k * (k + 2) := by
  obtain ⟨j, rfl⟩ := hk
  rcases le_or_gt 0 j with h | h
  · nlinarith
  · nlinarith

/-- |k| ≥ 3 なら k(k + 2) > 0。 -/
theorem mul_add_two_pos_of_three_le_abs {k : ℤ} (hk : 3 ≤ |k|) : 0 < k * (k + 2) := by
  rcases le_abs'.1 hk with h | h
  · nlinarith
  · nlinarith

/-- |a| ≥ 3，n ≠ 1 なら |a(n - 1)| ≥ 3。 -/
theorem three_le_abs_mul {a n : ℤ} (ha : 3 ≤ |a|) (hn : n ≠ 1) : 3 ≤ |a * (n - 1)| := by
  rw [abs_mul]
  exact ha.trans (le_mul_of_one_le_right (abs_nonneg a) (Int.one_le_abs (sub_ne_zero.2 hn)))

/-- |a| ≥ 3 なら，整数 n に対する f(n) は n = 1 のときだけ最小値 f(1) をとる。 -/
theorem isLeast_of_three_le_abs {a : ℤ} (ha : 3 ≤ |a|) :
    IsLeast (Set.range fun n : ℤ ↦ f a n) (f a (1 : ℤ)) ∧
      {n : ℤ | f a n = f a (1 : ℤ)} = {1} := by
  have h := isLeast_of_le (a := a) (c := 0) (S := {1}) rfl (fun n ↦ ?_) (fun n ↦ ?_)
  · simpa using h
  · rcases eq_or_ne n 1 with rfl | hn
    · simp
    · exact (mul_add_two_pos_of_three_le_abs (three_le_abs_mul ha hn)).le
  · rw [Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hn
      exact (mul_add_two_pos_of_three_le_abs (three_le_abs_mul ha hn)).ne' h
    · rintro rfl
      simp

/-- (1) 別解（因数分解）：a = 2 のとき，整数 n に対する f(n) の最小値は 2 で，そのときの n は
0，1。 -/
theorem part1 :
    IsLeast (Set.range fun n : ℤ ↦ f 2 n) 2 ∧ {n : ℤ | f 2 n = 2} = {0, 1} := by
  -- f(n) = f(1) + k(k + 2)，k = 2(n - 1) は偶数
  have hv : f 2 (1 : ℤ) + (0 : ℤ) = 2 := by unfold f; norm_num
  have h := isLeast_of_le (a := 2) (c := 0) (S := {0, 1}) (m := 0) (by simp)
    (fun n ↦ mul_add_two_nonneg_of_even ⟨n - 1, by ring⟩)
    (fun n ↦ by rw [mul_add_two_eq_zero_iff]; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff]; omega)
  rwa [hv] at h

/-- (2) 別解（因数分解）：a > 0 のとき，整数 n に対する f(n) の最小値と，そのときの n は，
a = 1 なら 2（n = 0），a = 2 なら 2（n = 0，1），a ≥ 3 なら -a² + 2a + 2（n = 1）。 -/
theorem part2 (a : ℤ) (ha : 0 < a) :
    (a = 1 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) 2 ∧ {n : ℤ | f a n = 2} = {0}) ∨
    (a = 2 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) 2 ∧ {n : ℤ | f a n = 2} = {0, 1}) ∨
    (3 ≤ a ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-(a : ℝ) ^ 2 + 2 * a + 2) ∧
      {n : ℤ | f a n = -(a : ℝ) ^ 2 + 2 * a + 2} = {1}) := by
  rcases (by omega : a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | h
  · -- a = 1 のとき k = n - 1 で，k(k + 2) は k = -1 のときだけ最小値 -1
    left
    have hv : f 1 (1 : ℤ) + (-1 : ℤ) = 2 := by unfold f; norm_num
    have h := isLeast_of_le (a := 1) (c := -1) (S := {0}) (m := 0) rfl
      (fun n ↦ neg_one_le_mul_add_two _)
      (fun n ↦ by rw [mul_add_two_eq_neg_one_iff, Set.mem_singleton_iff]; omega)
    rw [hv] at h
    exact ⟨rfl, h⟩
  · exact Or.inr (Or.inl ⟨rfl, part1⟩)
  · -- a ≥ 3 のとき n ≠ 1 なら |k| ≥ 3 で k(k + 2) > 0
    right; right
    have h' := isLeast_of_three_le_abs (a := a) (by rw [abs_of_pos ha]; exact h)
    rw [NyushiMath.Kobe.Y2025.LateScience.Problem02.f_one] at h'
    exact ⟨h, h'⟩

/-- (3) 別解（因数分解）：a < 0 のとき，整数 n に対する f(n) の最小値と，そのときの n は，
a = -1 なら -2（n = 2），a = -2 なら -6（n = 1，2），a ≤ -3 なら -a² + 2a + 2（n = 1）。 -/
theorem part3 (a : ℤ) (ha : a < 0) :
    (a = -1 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-2) ∧ {n : ℤ | f a n = -2} = {2}) ∨
    (a = -2 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-6) ∧ {n : ℤ | f a n = -6} = {1, 2}) ∨
    (a ≤ -3 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-(a : ℝ) ^ 2 + 2 * a + 2) ∧
      {n : ℤ | f a n = -(a : ℝ) ^ 2 + 2 * a + 2} = {1}) := by
  rcases (by omega : a = -1 ∨ a = -2 ∨ a ≤ -3) with rfl | rfl | h
  · -- a = -1 のとき k = -(n - 1) で，k(k + 2) は k = -1 のときだけ最小値 -1
    left
    have hv : f (-1) (1 : ℤ) + (-1 : ℤ) = -2 := by unfold f; norm_num
    have h := isLeast_of_le (a := -1) (c := -1) (S := {2}) (m := 2) rfl
      (fun n ↦ neg_one_le_mul_add_two _)
      (fun n ↦ by rw [mul_add_two_eq_neg_one_iff, Set.mem_singleton_iff]; omega)
    rw [hv] at h
    exact ⟨rfl, h⟩
  · -- a = -2 のとき k = -2(n - 1) は偶数
    right; left
    have hv : f (-2) (1 : ℤ) + (0 : ℤ) = -6 := by unfold f; norm_num
    have h := isLeast_of_le (a := -2) (c := 0) (S := {1, 2}) (m := 1) (by simp)
      (fun n ↦ mul_add_two_nonneg_of_even ⟨1 - n, by ring⟩)
      (fun n ↦ by rw [mul_add_two_eq_zero_iff]; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff]; omega)
    rw [hv] at h
    exact ⟨rfl, h⟩
  · -- a ≤ -3 のとき n ≠ 1 なら |k| ≥ 3 で k(k + 2) > 0
    right; right
    have h' := isLeast_of_three_le_abs (a := a) (by rw [abs_of_neg ha]; omega)
    rw [NyushiMath.Kobe.Y2025.LateScience.Problem02.f_one] at h'
    exact ⟨h, h'⟩

end Alt.Factorization

end NyushiMath.Kobe.Y2025.LateScience.Problem02
