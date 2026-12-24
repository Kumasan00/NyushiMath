module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 教育学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Education/Problem02/README.md)

多項式は実数係数の多項式 `ℝ[X]` とし，余りは Mathlib のモニック多項式による割り算の余り `%ₘ`
で表す（x² + x + 1 はモニックなので，これは F = gq + r，deg r < deg g を満たす r。
`f_pow_eq_g_mul_add_r` を参照）。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Education.Problem02

open Polynomial

/-- 多項式 f(x) = x³ + x² + 3x + 1。 -/
noncomputable def f : ℝ[X] := X ^ 3 + X ^ 2 + 3 * X + 1

/-- 割る多項式 x² + x + 1。 -/
noncomputable def g : ℝ[X] := X ^ 2 + X + 1

/-- (f(x))ⁿ を x² + x + 1 で割ったときの余り r_n(x)。 -/
noncomputable def r (n : ℕ) : ℝ[X] := f ^ n %ₘ g

/-- (3) の条件：自然数 n，m（1 以上）について，|r_n(m)| は正の約数の個数が 4 の自然数 N である。 -/
def Cond (n m : ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ m ∧ ∃ N : ℕ, |(r n).eval (m : ℝ)| = N ∧ N.divisors.card = 4

/-- (3) の対象：条件を満たす自然数の組 (n, m) のうち，n + m を最小にするもの全体。 -/
def minimizers : Set (ℕ × ℕ) :=
  {p | Cond p.1 p.2 ∧ ∀ n m, Cond n m → p.1 + p.2 ≤ n + m}

/-- x² + x + 1 は最高次の係数が 1 の多項式（モニック）。 -/
theorem monic_g : g.Monic := by
  unfold g
  monicity!

/-- r_n(x) は (f(x))ⁿ を g(x) = x² + x + 1 で割った余り：商を q(x) とすると fⁿ = gq + r_n で，
r_n の次数は g の次数より小さい。 -/
theorem f_pow_eq_g_mul_add_r (n : ℕ) :
    f ^ n = g * (f ^ n /ₘ g) + r n ∧ (r n).degree < g.degree :=
  ⟨by rw [r, add_comm]; exact (modByMonic_add_div (f ^ n) g).symm,
    degree_modByMonic_lt _ monic_g⟩

/-- f(x) = x(x² + x + 1) + 2x + 1。 -/
theorem f_eq : f = g * X + (2 * X + 1) := by
  unfold f g
  ring

/-- (2x + 1)² = 4(x² + x + 1) - 3。 -/
theorem two_mul_X_add_one_sq : (2 * X + 1 : ℝ[X]) ^ 2 = 4 * g - 3 := by
  unfold g
  ring

/-- f(x)² は，ある多項式 q(x) を用いて (x² + x + 1)q(x) - 3 と書ける。 -/
theorem exists_f_sq_eq : ∃ q : ℝ[X], f ^ 2 = g * q + -3 :=
  ⟨g * X ^ 2 + 2 * X * (2 * X + 1) + 4, by
    rw [f_eq]
    linear_combination two_mul_X_add_one_sq⟩

/-- f(x)^(2l) は，ある多項式 q(x) を用いて (x² + x + 1)q(x) + (-3)^l と書ける。 -/
theorem exists_f_pow_two_mul_eq (l : ℕ) : ∃ q : ℝ[X], f ^ (2 * l) = g * q + (-3) ^ l := by
  obtain ⟨q, hq⟩ := exists_f_sq_eq
  have hdvd : g ∣ (f ^ 2) ^ l - (-3) ^ l :=
    (Dvd.intro q (by rw [hq]; ring)).trans (sub_dvd_pow_sub_pow (f ^ 2) (-3) l)
  obtain ⟨q', hq'⟩ := hdvd
  exact ⟨q', by rw [pow_mul]; linear_combination hq'⟩

/-- x² + x + 1 の次数は 2。 -/
theorem degree_g : g.degree = 2 := by
  unfold g
  compute_degree!

/-- (f(x))ⁿ = (x² + x + 1)q(x) + ax + b と書けるなら，r_n(x) = ax + b。 -/
theorem r_eq_of_f_pow_eq {n : ℕ} {q : ℝ[X]} {a b : ℝ}
    (h : f ^ n = g * q + (C a * X + C b)) : r n = C a * X + C b :=
  (div_modByMonic_unique q _ monic_g
    ⟨by rw [h]; ring, degree_g ▸ degree_linear_lt⟩).2

/-- n = 2l のとき，r_n(x) = (-3)^l。 -/
theorem r_two_mul (l : ℕ) : r (2 * l) = (-3) ^ l := by
  obtain ⟨q, hq⟩ := exists_f_pow_two_mul_eq l
  have h := r_eq_of_f_pow_eq (n := 2 * l) (q := q) (a := 0) (b := (-3) ^ l)
    (by simp [hq, map_ofNat])
  simpa [map_ofNat] using h

/-- n = 2l + 1 のとき，r_n(x) = (-3)^l (2x + 1)。 -/
theorem r_two_mul_add_one (l : ℕ) : r (2 * l + 1) = (-3) ^ l * (2 * X + 1) := by
  obtain ⟨q, hq⟩ := exists_f_pow_two_mul_eq l
  have hR : (-3 : ℝ[X]) ^ l * (2 * X + 1) = C ((-3) ^ l * 2) * X + C ((-3) ^ l) := by
    simp only [map_mul, map_pow, map_neg, map_ofNat]
    ring
  rw [hR]
  refine r_eq_of_f_pow_eq (q := q * f + (-3) ^ l * X) ?_
  rw [← hR, pow_succ, hq]
  linear_combination (-3) ^ l * f_eq

/-- (1) r₁(x) = 2x + 1，r₂(x) = -3，r₃(x) = -6x - 3，r₄(x) = 9。 -/
theorem part1 : r 1 = 2 * X + 1 ∧ r 2 = -3 ∧ r 3 = -6 * X - 3 ∧ r 4 = 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using r_two_mul_add_one 0
  · simpa using r_two_mul 1
  · rw [show 3 = 2 * 1 + 1 from rfl, r_two_mul_add_one]
    ring
  · rw [show 4 = 2 * 2 from rfl, r_two_mul]
    norm_num

/-- (2) r_n(x) は，n が偶数のとき (-3)^(n/2)，n が奇数のとき (-3)^((n-1)/2) (2x + 1)。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (Even n → r n = (-3) ^ (n / 2)) ∧
      (Odd n → r n = (-3) ^ ((n - 1) / 2) * (2 * X + 1)) := by
  constructor
  · rintro ⟨l, rfl⟩
    rw [← two_mul, r_two_mul, Nat.mul_div_cancel_left l two_pos]
  · rintro ⟨l, rfl⟩
    rw [r_two_mul_add_one, Nat.add_sub_cancel, Nat.mul_div_cancel_left l two_pos]

/-- n = 2l が偶数のとき，|r_n(m)| = 3^l なので，条件は 3^l の正の約数が 4 個であること。 -/
theorem cond_two_mul_iff {l m : ℕ} (hl : 1 ≤ l) :
    Cond (2 * l) m ↔ 1 ≤ m ∧ (3 ^ l).divisors.card = 4 := by
  have habs : |(r (2 * l)).eval (m : ℝ)| = ((3 ^ l : ℕ) : ℝ) := by
    simp [r_two_mul, abs_pow]
  simp only [Cond, habs, Nat.cast_inj, exists_eq_left']
  exact and_iff_right (by lia)

/-- n = 2l + 1 が奇数のとき，|r_n(m)| = 3^l (2m + 1) なので，条件は 3^l (2m + 1) の
正の約数が 4 個であること。 -/
theorem cond_two_mul_add_one_iff {l m : ℕ} :
    Cond (2 * l + 1) m ↔ 1 ≤ m ∧ (3 ^ l * (2 * m + 1)).divisors.card = 4 := by
  have hpos : (0 : ℝ) ≤ 2 * m + 1 := by positivity
  have habs : |(r (2 * l + 1)).eval (m : ℝ)| = ((3 ^ l * (2 * m + 1) : ℕ) : ℝ) := by
    simp [r_two_mul_add_one, abs_mul, abs_pow, abs_of_nonneg hpos]
  simp only [Cond, habs, Nat.cast_inj, exists_eq_left']
  exact and_iff_right (by lia)

/-- (n, m) = (3, 2) のとき，|r₃(2)| = 3・5 = 15 の正の約数は 4 個。 -/
theorem cond_three_two : Cond 3 2 :=
  (cond_two_mul_add_one_iff (l := 1)).2 ⟨by norm_num, by decide⟩

/-- n + m ≦ 5 となる (n, m) で条件を満たすのは (3, 2) だけ（10 通りを調べる）。 -/
theorem eq_of_cond_of_add_le {n m : ℕ} (h : Cond n m) (hs : n + m ≤ 5) : n = 3 ∧ m = 2 := by
  have hn := h.1
  have hm := h.2.1
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hc := ((cond_two_mul_iff (by lia)).1 h).2
    have : l ≤ 2 := by lia
    interval_cases l
    · lia
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
  · have hc := (cond_two_mul_add_one_iff.1 h).2
    have : l ≤ 1 := by lia
    interval_cases l
    · have : m ≤ 4 := by lia
      interval_cases m <;> exact absurd hc (by decide)
    · have : m ≤ 2 := by lia
      interval_cases m
      · exact absurd hc (by decide)
      · exact ⟨rfl, rfl⟩

/-- 条件を満たす (n, m) が，(3, 2) を除いて n + m > 5 となるなら，n + m を最小にするのは
(3, 2) だけ。 -/
theorem minimizers_eq_of_forall
    (h : ∀ n m, Cond n m → n + m ≤ 5 → n = 3 ∧ m = 2) : minimizers = {(3, 2)} := by
  ext ⟨n, m⟩
  simp only [minimizers, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hmin⟩
    exact h n m hc (hmin 3 2 cond_three_two)
  · rintro ⟨rfl, rfl⟩
    refine ⟨cond_three_two, fun n m hc ↦ ?_⟩
    by_contra! hlt
    obtain ⟨rfl, rfl⟩ := h n m hc (by lia)
    lia

/-- (3) |r_n(m)| の正の約数の個数が 4 となる自然数 n，m のうち，n + m が最小となるのは
n = 3，m = 2 のときだけ。 -/
theorem part3 : minimizers = {(3, 2)} := by
  exact minimizers_eq_of_forall fun _ _ ↦ eq_of_cond_of_add_le

/-! ### 別解 -/

namespace Alt.CubeRoot

/-- 虚部が 0 でない複素数 ω に対して，aω + b = cω + d（a，b，c，d は実数）なら a = c，b = d。 -/
theorem coeff_eq_of_mul_add_eq {ω : ℂ} (hω : ω.im ≠ 0) {a b c d : ℝ}
    (h : (a : ℂ) * ω + b = c * ω + d) : a = c ∧ b = d := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Complex.add_im, Complex.add_re, Complex.im_ofReal_mul, Complex.re_ofReal_mul,
    Complex.ofReal_im, Complex.ofReal_re, add_zero] at him hre
  have hac : a = c := mul_right_cancel₀ hω him
  exact ⟨hac, by rw [hac] at hre; linarith⟩

/-- x² + x + 1 = 0 の虚数解 ω がある。 -/
theorem exists_root : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 ∧ ω.im ≠ 0 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨((-1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · push_cast
    linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * h3 + (3 / 4 : ℂ) * Complex.I_sq
  · simp

/-- x² + x + 1 = 0 の解 ω を割り算の等式に代入すると，r_n(ω) = f(ω)ⁿ = (2ω + 1)ⁿ。 -/
theorem aeval_r {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    aeval ω (r n) = (2 * ω + 1) ^ n := by
  have h := congrArg (aeval ω) (f_pow_eq_g_mul_add_r n).1
  have hg : aeval ω g = 0 := by simpa [g] using hω
  have hf : aeval ω f = 2 * ω + 1 := by
    simp only [f, map_add, map_mul, map_pow, aeval_X, map_ofNat, map_one]
    linear_combination ω * hω
  rw [map_pow, map_add, map_mul, hg, hf, zero_mul, zero_add] at h
  exact h.symm

/-- x² + x + 1 = 0 の虚数解 ω について (2ω + 1)ⁿ = aω + b（a，b は実数）なら，
r_n(x) = ax + b。 -/
theorem r_eq_of_pow_eq {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (him : ω.im ≠ 0) {n : ℕ} {a b : ℝ}
    (h : (2 * ω + 1) ^ n = a * ω + b) : r n = C a * X + C b := by
  have hdeg : (r n).degree ≤ 1 := by
    have hlt := (f_pow_eq_g_mul_add_r n).2
    rw [degree_g] at hlt
    exact Order.lt_succ_iff.1 hlt
  obtain ⟨c, d, hr⟩ := exists_eq_X_add_C_of_natDegree_le_one (natDegree_le_of_degree_le hdeg)
  have hval := aeval_r hω n
  rw [h, hr] at hval
  simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hval
  obtain ⟨rfl, rfl⟩ := coeff_eq_of_mul_add_eq him hval
  exact hr

/-- (2) 別解（1 の虚数立方根 ω の代入）：r_n(x) は，n が偶数のとき (-3)^(n/2)，n が奇数のとき
(-3)^((n-1)/2) (2x + 1)。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (Even n → r n = (-3) ^ (n / 2)) ∧
      (Odd n → r n = (-3) ^ ((n - 1) / 2) * (2 * X + 1)) := by
  obtain ⟨ω, hω, him⟩ := exists_root
  have hsq : (2 * ω + 1) ^ 2 = -3 := by linear_combination 4 * hω
  constructor
  · rintro ⟨l, rfl⟩
    rw [← two_mul, Nat.mul_div_cancel_left l two_pos]
    have h := r_eq_of_pow_eq hω him (n := 2 * l) (a := 0) (b := (-3) ^ l)
      (by rw [pow_mul, hsq]; push_cast; ring)
    simpa [map_ofNat] using h
  · rintro ⟨l, rfl⟩
    rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left l two_pos]
    rw [r_eq_of_pow_eq hω him (n := 2 * l + 1) (a := (-3) ^ l * 2) (b := (-3) ^ l)
      (by rw [pow_succ, pow_mul, hsq]; push_cast; ring)]
    simp only [map_mul, map_pow, map_neg, map_ofNat]
    ring

end Alt.CubeRoot

namespace Alt.DivisorCount

/-- 3^l の正の約数は l + 1 個。 -/
theorem card_divisors_three_pow (l : ℕ) : (3 ^ l).divisors.card = l + 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_three, Finset.card_map, Finset.card_range]

/-- k ≧ 2 のとき，3^l k の正の約数は，3^l の約数 l + 1 個と 3^l k 自身を含むので，
l + 1 個より多い。 -/
theorem lt_card_divisors_three_pow_mul (l : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    l + 1 < (3 ^ l * k).divisors.card := by
  have hpos : 0 < 3 ^ l := by positivity
  have hne : 3 ^ l * k ≠ 0 := by positivity
  rw [← card_divisors_three_pow l]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
    (Nat.divisors_subset_of_dvd hne (dvd_mul_right _ _))).2
    ⟨3 ^ l * k, Nat.mem_divisors_self _ hne, fun hmem ↦ ?_⟩)
  have := Nat.divisor_le hmem
  nlinarith

/-- n が偶数のとき，条件を満たすなら n = 6。 -/
theorem eq_six_of_cond {l m : ℕ} (hl : 1 ≤ l) (h : Cond (2 * l) m) : 2 * l = 6 := by
  have hc := ((cond_two_mul_iff hl).1 h).2
  rw [card_divisors_three_pow] at hc
  lia

/-- n が奇数のとき，条件を満たすなら n < 7。 -/
theorem lt_seven_of_cond {l m : ℕ} (h : Cond (2 * l + 1) m) : 2 * l + 1 < 7 := by
  obtain ⟨hm, hc⟩ := cond_two_mul_add_one_iff.1 h
  have := lt_card_divisors_three_pow_mul l (k := 2 * m + 1) (by lia)
  lia

/-- n = 1 のとき，2m + 1 の正の約数が 4 個となるなら m ≧ 7。 -/
theorem seven_le_of_cond_one {m : ℕ} (h : Cond 1 m) : 7 ≤ m := by
  obtain ⟨hm, hc⟩ := (cond_two_mul_add_one_iff (l := 0)).1 h
  by_contra! hlt
  interval_cases m <;> exact absurd hc (by decide)

/-- n = 3 のとき，3(2m + 1) の正の約数が 4 個となるなら m ≧ 2。 -/
theorem two_le_of_cond_three {m : ℕ} (h : Cond 3 m) : 2 ≤ m := by
  obtain ⟨hm, hc⟩ := (cond_two_mul_add_one_iff (l := 1)).1 h
  by_contra! hlt
  obtain rfl : m = 1 := by lia
  exact absurd hc (by decide)

/-- (3) 別解（約数の個数による n の絞り込み）：|r_n(m)| の正の約数の個数が 4 となる自然数
n，m のうち，n + m が最小となるのは n = 3，m = 2 のときだけ。 -/
theorem part3 : minimizers = {(3, 2)} := by
  refine minimizers_eq_of_forall fun n m h hs ↦ ?_
  have hn := h.1
  have hm := h.2.1
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' n
  · have := eq_six_of_cond (by lia) h
    lia
  · have := lt_seven_of_cond h
    have hl : l < 3 := by lia
    interval_cases l
    · have := seven_le_of_cond_one h
      lia
    · have := two_le_of_cond_three h
      lia
    · lia

end Alt.DivisorCount

end NyushiMath.Waseda.Y2026.Education.Problem02
