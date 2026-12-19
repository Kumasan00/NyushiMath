module

public import Mathlib
public import NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders.Solution

/-!
# 神戸大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Science/Problem01/README.md)

(1)(2) は文系 第2問 (1)(2) と共通。設定と証明は `NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders` にある。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Science.Problem01

open NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders Polynomial

/-- (1) r(x) が 0 である確率は 1/216。 -/
theorem part1 : prob (fun (a, b, c) ↦ r a b c = 0) = 1 / 216 :=
  Common.DicePolynomialRemainders.part1

/-- (2) r(x) が 0 でなく，かつ，r(x) の次数が 0 である確率は 5/216。 -/
theorem part2 : prob (fun (a, b, c) ↦ r a b c ≠ 0 ∧ (r a b c).natDegree = 0) = 5 / 216 :=
  Common.DicePolynomialRemainders.part2

/-- g(x) = 0 は (2x + c)² = c² - 4 と同値（平方完成。解の公式 x = (-c ± √(c² - 4))/2 の
導出）。 -/
theorem eval_g_eq_zero_iff (c : ℕ) (x : ℝ) :
    (g c).eval x = 0 ↔ (2 * x + c) ^ 2 = (c : ℝ) ^ 2 - 4 := by
  simp only [g, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  constructor
  · intro h
    linear_combination 4 * h
  · intro h
    linear_combination h / 4

/-- n が平方数でない自然数のとき，√n は無理数なので，有理数 y で y² = n となるものはない。 -/
theorem rat_sq_ne_of_not_isSquare {n : ℕ} (hn : ¬IsSquare n) (y : ℚ) : (y : ℝ) ^ 2 ≠ n := by
  intro h
  refine irrational_sqrt_natCast_iff.mpr hn ⟨|y|, ?_⟩
  rw [← h, Real.sqrt_sq_eq_abs, Rat.cast_abs]

/-- m² < n < (m + 1)² ならば n は平方数でない。 -/
theorem not_isSquare_of_lt_of_lt {m n : ℕ} (h1 : m * m < n) (h2 : n < (m + 1) * (m + 1)) :
    ¬IsSquare n := by
  rintro ⟨k, hk⟩
  exact Nat.not_exists_sq h1 h2 ⟨k, hk.symm⟩

/-- c が 1 以上 6 以下のとき，g(x) = 0 が有理数の解をもつのは c = 2 のときに限る：
c = 1 なら解は虚数，c = 3, 4, 5, 6 なら解は (-c ± √(c² - 4))/2 で √5，√12，√21，√32 が無理数，
c = 2 なら解は x = -1。 -/
theorem exists_rat_root_iff {c : ℕ} (hc1 : 1 ≤ c) (hc6 : c ≤ 6) :
    (∃ x : ℚ, (g c).eval (x : ℝ) = 0) ↔ c = 2 := by
  constructor
  · rintro ⟨x, hx⟩
    rw [eval_g_eq_zero_iff] at hx
    -- c² - 4 = n が平方数でなければ，有理数 2x + c の 2 乗が n となって矛盾
    have key : ∀ n : ℕ, ¬IsSquare n → (c : ℝ) ^ 2 - 4 = n → False := fun n hn hcn ↦
      rat_sq_ne_of_not_isSquare hn (2 * x + c) (by push_cast; rw [hx, hcn])
    interval_cases c
    · -- c = 1：(2x + 1)² = -3 < 0 となり，実数解をもたない
      push_cast at hx
      nlinarith [sq_nonneg (2 * (x : ℝ) + 1)]
    · rfl
    · exact (key 5 (not_isSquare_of_lt_of_lt (m := 2) (by norm_num) (by norm_num))
        (by norm_num)).elim
    · exact (key 12 (not_isSquare_of_lt_of_lt (m := 3) (by norm_num) (by norm_num))
        (by norm_num)).elim
    · exact (key 21 (not_isSquare_of_lt_of_lt (m := 4) (by norm_num) (by norm_num))
        (by norm_num)).elim
    · exact (key 32 (not_isSquare_of_lt_of_lt (m := 5) (by norm_num) (by norm_num))
        (by norm_num)).elim
  · rintro rfl
    -- c = 2 のとき x = -1 が解
    exact ⟨-1, by rw [eval_g_eq_zero_iff]; norm_num⟩

/-- 目の組 (a, b, c) が c だけで決まる条件 P(c) を満たす確率は，1 ≤ c ≤ 6 で P(c) が c = 2 と
同値なら 1/6：条件を満たす目の組は (a, b, 2)（a, b は任意）の 6² 通り。 -/
theorem prob_eq_of_iff_eq_two (P : ℕ → Prop) (hP : ∀ c, 1 ≤ c → c ≤ 6 → (P c ↔ c = 2)) :
    prob (fun (_, _, c) ↦ P c) = 1 / 6 := by
  have h : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | P t.2.2} =
      ↑(Finset.Icc 1 6 ×ˢ Finset.Icc 1 6 ×ˢ ({2} : Finset ℕ)) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, outcomes, Finset.coe_product, Finset.coe_Icc, Set.mem_prod,
      Set.mem_Icc, Finset.coe_singleton, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, h⟩
      exact ⟨ha, hb, (hP c hc.1 hc.2).mp h⟩
    · rintro ⟨ha, hb, rfl⟩
      exact ⟨⟨ha, hb, by norm_num, by norm_num⟩, (hP 2 (by norm_num) (by norm_num)).mpr rfl⟩
  rw [prob, h, Set.ncard_coe_finset]
  simp [Finset.card_product]
  norm_num

/-- (3) 方程式 g(x) = 0 が有理数の解をもつ確率は 1/6。 -/
theorem part3 : prob (fun (_, _, c) ↦ ∃ x : ℚ, (g c).eval (x : ℝ) = 0) = 1 / 6 :=
  prob_eq_of_iff_eq_two _ fun _ hc1 hc6 ↦ exists_rat_root_iff hc1 hc6

/-- 1次以下の多項式 px + q の次数が 1 であるのは p ≠ 0 のとき。 -/
theorem natDegree_linear_eq_one_iff (p q : ℝ) : (C p * X + C q).natDegree = 1 ↔ p ≠ 0 := by
  by_cases hp : p = 0
  · subst hp
    simp
  · simp [natDegree_linear hp, hp]

/-- 因数定理：p ≠ 0 のとき，g(x) が px + q で割り切れるのは g(-q/p) = 0 のとき。 -/
theorem linear_dvd_g_iff (c : ℕ) {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    C p * X + C q ∣ g c ↔ (g c).eval (-q / p) = 0 := by
  -- px + q = p(x - (-q/p))
  have h : C p * X + C q = C p * (X - C (-q / p)) := by
    have : p * (-q / p) = -q := by field_simp
    rw [mul_sub, ← C_mul, this, C_neg, sub_neg_eq_add]
  rw [h, (isUnit_C.mpr hp.isUnit).mul_left_dvd, dvd_iff_isRoot, IsRoot.def]

/-- g(x) = x² + 2x + 1 = (x + 1)² なので，c = 2 のとき g(x) = 0 の解は x = -1 だけ。 -/
theorem eval_g_two_eq_zero_iff (x : ℝ) : (g 2).eval x = 0 ↔ x = -1 := by
  rw [eval_g_eq_zero_iff]
  constructor
  · intro h
    have : (2 * x + 2) ^ 2 = 0 := by push_cast at h; linarith
    linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this]
  · rintro rfl
    norm_num

/-- a, b, c が 1 以上 6 以下のとき，r(x) の次数が 1 で g(x) が r(x) で割り切れるのは，
c = 2 かつ a + b = 5 のときに限る：r(x) = px + q（p = 1 - ac + 2c²，q = b - a + 2c）とおくと，
条件は p ≠ 0 かつ有理数 -q/p が g(x) = 0 の解であることで，(3) より c = 2，解は -1 なので
q = p，すなわち a + b = 5。 -/
theorem natDegree_r_eq_one_and_dvd_iff (a b : ℕ) {c : ℕ} (hc1 : 1 ≤ c) (hc6 : c ≤ 6) :
    ((r a b c).natDegree = 1 ∧ r a b c ∣ g c) ↔ c = 2 ∧ a + b = 5 := by
  rw [r_eq, natDegree_linear_eq_one_iff]
  constructor
  · rintro ⟨hp, hdvd⟩
    rw [linear_dvd_g_iff c hp] at hdvd
    -- -q/p は有理数なので，(3) より c = 2
    have hc : c = 2 := (exists_rat_root_iff hc1 hc6).mp
      ⟨-((b : ℚ) - a + 2 * c) / (1 - a * c + 2 * c ^ 2), by push_cast; exact hdvd⟩
    subst hc
    -- 解は -1 なので -q/p = -1，すなわち q = p
    rw [eval_g_two_eq_zero_iff] at hdvd
    have hqp : (b : ℝ) - a + 2 * (2 : ℕ) = 1 - a * (2 : ℕ) + 2 * (2 : ℕ) ^ 2 := by
      field_simp at hdvd
      linarith
    refine ⟨rfl, ?_⟩
    have : (a : ℝ) + b = 5 := by push_cast at hqp; linarith
    exact_mod_cast this
  · rintro ⟨rfl, hab⟩
    have hab' : (b : ℝ) = 5 - a := by
      have : ((a + b : ℕ) : ℝ) = 5 := by rw [hab]; norm_num
      push_cast at this
      linarith
    -- p = 9 - 2a は奇数なので 0 でない
    have hp : 1 - (a : ℝ) * (2 : ℕ) + 2 * (2 : ℕ) ^ 2 ≠ 0 := by
      intro h
      have : ((2 * a : ℕ) : ℝ) = 9 := by push_cast at h ⊢; linarith
      have : 2 * a = 9 := by exact_mod_cast this
      omega
    refine ⟨hp, ?_⟩
    rw [linear_dvd_g_iff 2 hp, eval_g_two_eq_zero_iff]
    -- q = p なので -q/p = -1
    rw [hab']
    field_simp
    push_cast
    ring

/-- (4) r(x) の次数が 1 であり，かつ，g(x) が r(x) で割り切れる確率は 1/54。 -/
theorem part4 : prob (fun (a, b, c) ↦ (r a b c).natDegree = 1 ∧ r a b c ∣ g c) = 1 / 54 := by
  -- 条件を満たす目の組は (1, 4, 2)，(2, 3, 2)，(3, 2, 2)，(4, 1, 2) の 4 通り
  have h : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      (r t.1 t.2.1 t.2.2).natDegree = 1 ∧ r t.1 t.2.1 t.2.2 ∣ g t.2.2} =
      ↑({(1, 4, 2), (2, 3, 2), (3, 2, 2), (4, 1, 2)} : Finset (ℕ × ℕ × ℕ)) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, outcomes, Finset.coe_product, Finset.coe_Icc, Set.mem_prod,
      Set.mem_Icc, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, h⟩
      rw [natDegree_r_eq_one_and_dvd_iff a b hc.1 hc.2] at h
      omega
    · intro h
      refine ⟨by omega, (natDegree_r_eq_one_and_dvd_iff a b (by omega) (by omega)).mpr (by omega)⟩
  rw [prob, h, Set.ncard_coe_finset]
  norm_num

namespace Alt.RationalRoot

/-- x² + cx + 1 = 0 の有理数解は ±1（有理数解の定理）：x = m/d（m, d は互いに素，d > 0）とおくと
m² + cmd + d² = 0 なので d は m² を割り切り d = 1，さらに m(m + c) = -1 より m = ±1。 -/
theorem rat_root_eq_one_or_neg_one (c : ℕ) {x : ℚ} (hx : (g c).eval (x : ℝ) = 0) :
    x = 1 ∨ x = -1 := by
  have hq : x ^ 2 + c * x + 1 = 0 := by
    simp only [g, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hx
    exact_mod_cast hx
  -- 分母を払って m² + cmd + d² = 0
  have hd0 : (x.den : ℚ) ≠ 0 := by positivity
  have hint : x.num ^ 2 + c * x.num * x.den + (x.den : ℤ) ^ 2 = 0 := by
    have : (x.num : ℚ) ^ 2 + c * x.num * x.den + (x.den : ℚ) ^ 2 = 0 := by
      rw [← Rat.num_div_den x] at hq
      field_simp at hq
      linear_combination hq
    exact_mod_cast this
  -- d は m² を割り切り，m と d は互いに素なので d = 1
  have hd1 : x.den = 1 := by
    have hdvd : (x.den : ℤ) ∣ x.num ^ 2 := ⟨-(c * x.num + x.den), by linear_combination hint⟩
    have hdvd' : x.den ∣ x.num.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa [Int.natAbs_pow] using this
    exact (x.reduced.pow_left 2).symm.eq_one_of_dvd hdvd'
  -- x = m は整数で，m(m + c) = -1 より m = ±1
  have hxm : x = x.num := (Rat.den_eq_one_iff x).mp hd1 |>.symm
  have hm : x.num * (x.num + c) = -1 := by
    rw [hd1] at hint
    push_cast at hint
    linear_combination hint
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hm with h | h
  · left
    rw [hxm, h]
    rfl
  · right
    rw [hxm, h]
    rfl

/-- g(x) = 0 が有理数の解をもつのは c = 2 のときに限る：有理数解は ±1 で，g(1) = c + 2 > 0，
g(-1) = 2 - c。 -/
theorem exists_rat_root_iff (c : ℕ) : (∃ x : ℚ, (g c).eval (x : ℝ) = 0) ↔ c = 2 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases rat_root_eq_one_or_neg_one c hx with rfl | rfl
    · -- g(1) = c + 2 > 0
      simp only [g, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hx
      push_cast at hx
      have : (0 : ℝ) ≤ c := c.cast_nonneg
      linarith
    · -- g(-1) = 2 - c = 0
      simp only [g, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hx
      push_cast at hx
      have : (c : ℝ) = 2 := by linarith
      exact_mod_cast this
  · rintro rfl
    exact ⟨-1, by rw [eval_g_two_eq_zero_iff]; norm_num⟩

/-- (3) 別解（有理数解の定理）：方程式 g(x) = 0 が有理数の解をもつ確率は 1/6。 -/
theorem part3 : prob (fun (_, _, c) ↦ ∃ x : ℚ, (g c).eval (x : ℝ) = 0) = 1 / 6 :=
  prob_eq_of_iff_eq_two _ fun c _ _ ↦ exists_rat_root_iff c

end Alt.RationalRoot

end NyushiMath.Kobe.Y2026.Science.Problem01
