module

public import Mathlib

/-!
# 九州大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Science.Problem04

/-- √3 は無理数である（問題文で用いてよいとされる事実）。 -/
theorem irrational_sqrt_three : Irrational √3 := by
  simpa using Nat.prime_three.irrational_sqrt

/-- √6 は無理数である（問題文で用いてよいとされる事実）。 -/
theorem irrational_sqrt_six : Irrational √6 := by
  simpa using (irrational_sqrt_natCast_iff (n := 6)).2 (by decide +kernel)

/-- √2 √3 = √6。 -/
theorem sqrt_two_mul_sqrt_three : √2 * √3 = √6 := by
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

/-- (√2 + √3)² = 5 + 2√6。 -/
theorem sq_sqrt_two_add_sqrt_three : (√2 + √3) ^ 2 = 5 + 2 * √6 := by
  rw [add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), mul_assoc,
    sqrt_two_mul_sqrt_three]
  ring

/-- (√2 - √3)² = 5 - 2√6。 -/
theorem sq_sqrt_two_sub_sqrt_three : (√2 - √3) ^ 2 = 5 - 2 * √6 := by
  rw [sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), mul_assoc,
    sqrt_two_mul_sqrt_three]
  ring

/-- (√6)² = 6。 -/
theorem sq_sqrt_six : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)

/-- (1) √2 + √3 = √(5 + 2√6) であり，√2 + √3 は無理数である。 -/
theorem part1 : √2 + √3 = √(5 + 2 * √6) ∧ Irrational (√2 + √3) := by
  refine ⟨?_, ?_⟩
  · rw [← sq_sqrt_two_add_sqrt_three, Real.sqrt_sq (by positivity)]
  · -- √2 + √3 = q（有理数）とすると √6 = (q² - 5)/2 が有理数になる。
    rintro ⟨q, hq⟩
    exact irrational_sqrt_six ⟨(q ^ 2 - 5) / 2, by
      push_cast
      rw [hq, sq_sqrt_two_add_sqrt_three]
      ring⟩

/-- x⁴ - 10x² + 1 = {x² - (5 + 2√6)}{x² - (5 - 2√6)}（x² についての 2 次方程式
t² - 10t + 1 = 0 の解は t = 5 ± 2√6）。 -/
theorem quartic_eq_mul (z : ℂ) :
    z ^ 4 - 10 * z ^ 2 + 1 =
      (z ^ 2 - ((5 + 2 * √6 : ℝ) : ℂ)) * (z ^ 2 - ((5 - 2 * √6 : ℝ) : ℂ)) := by
  have h : ((√6 : ℝ) : ℂ) ^ 2 = 6 := by
    rw [← Complex.ofReal_pow, sq_sqrt_six]
    norm_num
  push_cast
  linear_combination 4 * h

/-- (2) 係数がすべて有理数の 4 次方程式 x⁴ - 10x² + 1 = 0 は √2 + √3 を解にもち，その解の全体は
√2 + √3，√2 - √3，-√2 + √3，-√2 - √3 である。 -/
theorem part2 :
    (√2 + √3) ^ 4 - 10 * (√2 + √3) ^ 2 + 1 = 0 ∧
      {z : ℂ | z ^ 4 - 10 * z ^ 2 + 1 = 0} =
        {((√2 + √3 : ℝ) : ℂ), ((√2 - √3 : ℝ) : ℂ), ((-√2 + √3 : ℝ) : ℂ),
          ((-√2 - √3 : ℝ) : ℂ)} := by
  refine ⟨?_, ?_⟩
  · -- x² - 5 = 2√6 の両辺を 2 乗する。
    linear_combination ((√2 + √3) ^ 2 - 5 + 2 * √6) * sq_sqrt_two_add_sqrt_three + 4 * sq_sqrt_six
  · -- x² = 5 + 2√6 = (√2 + √3)² または x² = 5 - 2√6 = (√2 - √3)²。
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [quartic_eq_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero, ← sq_sqrt_two_add_sqrt_three,
      ← sq_sqrt_two_sub_sqrt_three, Complex.ofReal_pow, Complex.ofReal_pow,
      sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg]
    have e1 : ((-√2 + √3 : ℝ) : ℂ) = -((√2 - √3 : ℝ) : ℂ) := by push_cast; ring
    have e2 : ((-√2 - √3 : ℝ) : ℂ) = -((√2 + √3 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2]
    tauto

/-- (√2 + √3)(√3 - √2) = 1。 -/
theorem sqrt_two_add_sqrt_three_mul_sub : (√2 + √3) * (√3 - √2) = 1 := by
  linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num) -
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- a(√2 + √3)² + b(√2 + √3) + c = 0 の両辺に √3 - √2 を掛けて整理すると
(a - c)√2 + (a + c)√3 = -b。 -/
theorem mul_conj_eq {a b c : ℝ} (h : a * (√2 + √3) ^ 2 + b * (√2 + √3) + c = 0) :
    (a - c) * √2 + (a + c) * √3 = -b := by
  linear_combination (√3 - √2) * h - (a * (√2 + √3) + b) * sqrt_two_add_sqrt_three_mul_sub

/-- (a - c)√2 + (a + c)√3 = -b の両辺を 2 乗して整理すると
2(a² - c²)√6 = b² - 5a² - 5c² - 2ac。 -/
theorem sq_mul_conj_eq {a b c : ℝ} (h : (a - c) * √2 + (a + c) * √3 = -b) :
    2 * (a ^ 2 - c ^ 2) * √6 = b ^ 2 - 5 * a ^ 2 - 5 * c ^ 2 - 2 * a * c := by
  rw [← sqrt_two_mul_sqrt_three]
  linear_combination ((a - c) * √2 + (a + c) * √3 - b) * h -
    (a - c) ^ 2 * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num) -
    (a + c) ^ 2 * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

/-- a，b，c が有理数で 2(a² - c²)√6 = b² - 5a² - 5c² - 2ac ならば，√6 が無理数であることから
a² - c² = 0，すなわち a = c または a = -c。 -/
theorem eq_or_eq_neg_of_sq_mul_conj_eq {a b c : ℚ}
    (h : 2 * ((a : ℝ) ^ 2 - (c : ℝ) ^ 2) * √6 =
      (b : ℝ) ^ 2 - 5 * (a : ℝ) ^ 2 - 5 * (c : ℝ) ^ 2 - 2 * a * c) :
    a = c ∨ a = -c := by
  have hac : a ^ 2 - c ^ 2 = 0 := by
    by_contra hne
    have hne' : (a : ℝ) ^ 2 - (c : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hne
    exact irrational_sqrt_six
      ⟨(b ^ 2 - 5 * a ^ 2 - 5 * c ^ 2 - 2 * a * c) / (2 * (a ^ 2 - c ^ 2)), by
        push_cast
        rw [← h]
        field_simp⟩
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 hac)

/-- (3) √2 + √3 を解にもち，係数がすべて有理数の 2 次方程式 ax² + bx + c = 0（a ≠ 0）は存在しない。 -/
theorem part3 :
    ¬∃ a b c : ℚ, a ≠ 0 ∧ (a : ℝ) * (√2 + √3) ^ 2 + b * (√2 + √3) + c = 0 := by
  rintro ⟨a, b, c, ha, h⟩
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have h1 := mul_conj_eq h
  rcases eq_or_eq_neg_of_sq_mul_conj_eq (sq_mul_conj_eq h1) with hac | hac
  · -- a = c のとき 2a√3 = -b より √3 = -b/(2a) が有理数になる。
    subst hac
    exact irrational_sqrt_three ⟨-b / (2 * a), by
      push_cast
      field_simp
      linear_combination -h1⟩
  · -- a = -c のとき 2a√2 = -b より √2 = -b/(2a) が有理数になる。
    obtain rfl : c = -a := by rw [hac, neg_neg]
    push_cast at h1
    exact irrational_sqrt_two ⟨-b / (2 * a), by
      push_cast
      field_simp
      linear_combination -h1⟩

namespace Alt

/-- 有理数 q で q² = 8 となるものはない（√2 が無理数であることから）。 -/
theorem sq_ne_eight (q : ℚ) : q ^ 2 ≠ 8 := by
  intro h
  have h' : ((q : ℝ) / 2) ^ 2 = 2 := by
    have := congrArg (fun x : ℚ ↦ (x : ℝ)) h
    push_cast at this
    linear_combination this / 4
  exact irrational_sqrt_two ⟨|q / 2|, by
    push_cast
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (abs_nonneg _), sq_abs, h']⟩

/-- 有理数 q で q² = 12 となるものはない（√3 が無理数であることから）。 -/
theorem sq_ne_twelve (q : ℚ) : q ^ 2 ≠ 12 := by
  intro h
  have h' : ((q : ℝ) / 2) ^ 2 = 3 := by
    have := congrArg (fun x : ℚ ↦ (x : ℝ)) h
    push_cast at this
    linear_combination this / 4
  exact irrational_sqrt_three ⟨|q / 2|, by
    push_cast
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (abs_nonneg _), sq_abs, h']⟩

/-- 有理数 q で q² = 24 となるものはない（√6 が無理数であることから）。 -/
theorem sq_ne_twentyFour (q : ℚ) : q ^ 2 ≠ 24 := by
  intro h
  have h' : ((q : ℝ) / 2) ^ 2 = 6 := by
    have := congrArg (fun x : ℚ ↦ (x : ℝ)) h
    push_cast at this
    linear_combination this / 4
  exact irrational_sqrt_six ⟨|q / 2|, by
    push_cast
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (abs_nonneg _), sq_abs, h']⟩

/-- a ≠ 0 で割ると，√2 + √3 は有理数 B，C を係数とする x² + Bx + C = 0 の解である
（B = b/a，C = c/a）。 -/
theorem exists_monic {a b c : ℚ} (ha : a ≠ 0)
    (h : (a : ℝ) * (√2 + √3) ^ 2 + b * (√2 + √3) + c = 0) :
    ∃ B C : ℚ, (√2 + √3) ^ 2 + (B : ℝ) * (√2 + √3) + C = 0 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  refine ⟨b / a, c / a, ?_⟩
  push_cast
  field_simp
  linear_combination h

end Alt

namespace Alt.Division

/-- α = √2 + √3 が α² + Bα + C = 0 を満たすとき，α² = -Bα - C を α⁴ - 10α² + 1 = 0 に
代入して次数を下げると B(B² - 2C - 10)α = -B²C + C² + 10C + 1。 -/
theorem mul_eq_of_monic {B C : ℝ} (h : (√2 + √3) ^ 2 + B * (√2 + √3) + C = 0) :
    B * (B ^ 2 - 2 * C - 10) * (√2 + √3) = -B ^ 2 * C + C ^ 2 + 10 * C + 1 := by
  linear_combination ((√2 + √3) ^ 2 - B * (√2 + √3) + (B ^ 2 - C - 10)) * h - part2.1

/-- (3) 別解（4 次式の次数下げ）：√2 + √3 を解にもち，係数がすべて有理数の 2 次方程式
ax² + bx + c = 0（a ≠ 0）は存在しない。 -/
theorem part3 :
    ¬∃ a b c : ℚ, a ≠ 0 ∧ (a : ℝ) * (√2 + √3) ^ 2 + b * (√2 + √3) + c = 0 := by
  rintro ⟨a, b, c, ha, h⟩
  obtain ⟨B, C, hF⟩ := Alt.exists_monic ha h
  have hr := mul_eq_of_monic hF
  by_cases hu : B * (B ^ 2 - 2 * C - 10) = 0
  · rcases mul_eq_zero.1 hu with hB | hB
    · -- B = 0 のとき C² + 10C + 1 = 0 より (C + 5)² = 24。
      subst hB
      have : (C + 5) ^ 2 = 24 := by
        have : (0 : ℝ) = C ^ 2 + 10 * C + 1 := by simpa using hr
        exact_mod_cast (by linear_combination -this : ((C : ℝ) + 5) ^ 2 = 24)
      exact Alt.sq_ne_twentyFour _ this
    · -- B² = 2C + 10 のとき C² = 1 より C = ±1，B² = 12 または 8。
      have hB' : B ^ 2 = 2 * C + 10 := by linear_combination hB
      have hC : C ^ 2 = 1 := by
        have hr' : (0 : ℝ) = -(B : ℝ) ^ 2 * C + C ^ 2 + 10 * C + 1 := by
          rw [← hr]
          have : (B : ℝ) * ((B : ℝ) ^ 2 - 2 * C - 10) = 0 := by exact_mod_cast hu
          rw [this, zero_mul]
        have : (0 : ℚ) = -B ^ 2 * C + C ^ 2 + 10 * C + 1 := by exact_mod_cast hr'
        linear_combination this - C * hB'
      have : (C - 1) * (C + 1) = 0 := by linear_combination hC
      rcases mul_eq_zero.1 this with hC1 | hC1
      · exact Alt.sq_ne_twelve B (by linear_combination hB' + 2 * hC1)
      · exact Alt.sq_ne_eight B (by linear_combination hB' + 2 * hC1)
  · -- B(B² - 2C - 10) ≠ 0 のとき √2 + √3 が有理数になる。
    have hu' : (B : ℝ) * ((B : ℝ) ^ 2 - 2 * C - 10) ≠ 0 := by exact_mod_cast hu
    exact part1.2 ⟨(-B ^ 2 * C + C ^ 2 + 10 * C + 1) / (B * (B ^ 2 - 2 * C - 10)), by
      push_cast
      rw [← hr, mul_div_cancel_left₀ _ hu']⟩

end Alt.Division

namespace Alt.Vieta

/-- x⁴ - 10x² + 1 を x² + Bx + C で割ると，商は x² - Bx + (B² - C - 10)，
余りは -B(B² - 2C - 10)x + (C² - B²C + 10C + 1)。 -/
theorem quartic_eq_mul_add (B C x : ℝ) :
    x ^ 4 - 10 * x ^ 2 + 1 =
      (x ^ 2 + B * x + C) * (x ^ 2 - B * x + (B ^ 2 - C - 10)) +
        (-(B * (B ^ 2 - 2 * C - 10)) * x + (C ^ 2 - B ^ 2 * C + 10 * C + 1)) := by
  ring

/-- √2 + √3 が x² + Bx + C = 0（B，C は有理数）の解ならば，(1) より √2 + √3 は無理数なので
余りの係数はともに 0，すなわち x⁴ - 10x² + 1 は x² + Bx + C で割り切れる。 -/
theorem remainder_eq_zero {B C : ℚ} (h : (√2 + √3) ^ 2 + (B : ℝ) * (√2 + √3) + C = 0) :
    B * (B ^ 2 - 2 * C - 10) = 0 ∧ C ^ 2 - B ^ 2 * C + 10 * C + 1 = 0 := by
  have hr := quartic_eq_mul_add B C (√2 + √3)
  rw [part2.1, h, zero_mul, zero_add] at hr
  have hu : B * (B ^ 2 - 2 * C - 10) = 0 := by
    by_contra hu
    have hu' : (B : ℝ) * ((B : ℝ) ^ 2 - 2 * C - 10) ≠ 0 := by exact_mod_cast hu
    exact part1.2 ⟨(C ^ 2 - B ^ 2 * C + 10 * C + 1) / (B * (B ^ 2 - 2 * C - 10)), by
      push_cast
      rw [div_eq_iff hu']
      linear_combination -hr⟩
  refine ⟨hu, ?_⟩
  have hu' : (B : ℝ) * ((B : ℝ) ^ 2 - 2 * C - 10) = 0 := by exact_mod_cast hu
  rw [hu', neg_zero, zero_mul, zero_add] at hr
  exact_mod_cast hr.symm

/-- x² + Bx + C = 0 のもう 1 つの解 β = -B - (√2 + √3) は，x⁴ - 10x² + 1 = 0 の解である。 -/
theorem other_root {B C : ℚ} (h : (√2 + √3) ^ 2 + (B : ℝ) * (√2 + √3) + C = 0) :
    (-B - (√2 + √3)) ^ 4 - 10 * (-B - (√2 + √3)) ^ 2 + 1 = 0 := by
  obtain ⟨hu, hv⟩ := remainder_eq_zero h
  have hu' : (B : ℝ) * ((B : ℝ) ^ 2 - 2 * C - 10) = 0 := by exact_mod_cast hu
  have hv' : (C : ℝ) ^ 2 - (B : ℝ) ^ 2 * C + 10 * C + 1 = 0 := by exact_mod_cast hv
  have hF : (-B - (√2 + √3)) ^ 2 + (B : ℝ) * (-B - (√2 + √3)) + C = 0 := by
    linear_combination h
  rw [quartic_eq_mul_add B C, hF, hu', hv']
  ring

/-- (3) 別解（解と係数の関係）：√2 + √3 を解にもち，係数がすべて有理数の 2 次方程式
ax² + bx + c = 0（a ≠ 0）は存在しない。 -/
theorem part3 :
    ¬∃ a b c : ℚ, a ≠ 0 ∧ (a : ℝ) * (√2 + √3) ^ 2 + b * (√2 + √3) + c = 0 := by
  rintro ⟨a, b, c, ha, h⟩
  obtain ⟨B, C, hF⟩ := Alt.exists_monic ha h
  -- もう 1 つの解 β は (2) の 4 つの解のどれか。
  have hm : (((-B - (√2 + √3) : ℝ)) : ℂ) ∈ {z : ℂ | z ^ 4 - 10 * z ^ 2 + 1 = 0} := by
    simp only [Set.mem_ofPred_eq]
    exact_mod_cast other_root hF
  rw [part2.2] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_inj] at hm
  -- 解と係数の関係より α + β = -B，αβ = C は有理数。
  rcases hm with hβ | hβ | hβ | hβ
  · -- β = α のとき α = -B/2 が有理数になる。
    exact part1.2 ⟨-B / 2, by push_cast; linear_combination hβ / 2⟩
  · -- β = √2 - √3 のとき α + β = 2√2 より √2 = -B/2 が有理数になる。
    exact irrational_sqrt_two ⟨-B / 2, by push_cast; linear_combination hβ / 2⟩
  · -- β = -√2 + √3 のとき α + β = 2√3 より √3 = -B/2 が有理数になる。
    exact irrational_sqrt_three ⟨-B / 2, by push_cast; linear_combination hβ / 2⟩
  · -- β = -α のとき αβ = -(5 + 2√6) = C より √6 = -(C + 5)/2 が有理数になる。
    have hB : (B : ℝ) = 0 := by linear_combination -hβ
    exact irrational_sqrt_six ⟨-(C + 5) / 2, by
      push_cast
      rw [hB, zero_mul, add_zero, sq_sqrt_two_add_sqrt_three] at hF
      linear_combination -hF / 2⟩

end Alt.Vieta

namespace Alt.Square

/-- a(√2 + √3)² + b(√2 + √3) + c = 0 に (√2 + √3)² = 5 + 2√6 を代入し，√2 + √3 の項を
孤立させると b(√2 + √3) = -u - 2a√6（u = 5a + c）。 -/
theorem mul_eq_of_root {a b c : ℝ} (h : a * (√2 + √3) ^ 2 + b * (√2 + √3) + c = 0) :
    b * (√2 + √3) = -(5 * a + c) - 2 * a * √6 := by
  rw [sq_sqrt_two_add_sqrt_three] at h
  linear_combination h

/-- b(√2 + √3) = -u - 2a√6 の両辺を 2 乗して整理すると
(5b² - u² - 24a²) + (2b² - 4au)√6 = 0。 -/
theorem sq_mul_eq {a b u : ℝ} (h : b * (√2 + √3) = -u - 2 * a * √6) :
    (5 * b ^ 2 - u ^ 2 - 24 * a ^ 2) + (2 * b ^ 2 - 4 * a * u) * √6 = 0 := by
  linear_combination (b * (√2 + √3) - u - 2 * a * √6) * h -
    b ^ 2 * sq_sqrt_two_add_sqrt_three + 4 * a ^ 2 * sq_sqrt_six

/-- p，q が有理数で p + q√6 = 0 ならば p = q = 0（√6 が無理数であることから）。 -/
theorem eq_zero_of_add_mul_sqrt_six {p q : ℚ} (h : (p : ℝ) + q * √6 = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    exact irrational_sqrt_six ⟨-p / q, by
      push_cast
      field_simp
      linear_combination -h⟩
  subst hq
  refine ⟨?_, rfl⟩
  exact_mod_cast (by simpa using h : (p : ℝ) = 0)

/-- 2b² = 4au，5b² = u² + 24a² ならば (u - 4a)(u - 6a) = 0 より b² = 8a² または b² = 12a²。 -/
theorem sq_eq_or_sq_eq {a b u : ℚ} (h1 : 2 * b ^ 2 - 4 * a * u = 0)
    (h2 : 5 * b ^ 2 - u ^ 2 - 24 * a ^ 2 = 0) : b ^ 2 = 8 * a ^ 2 ∨ b ^ 2 = 12 * a ^ 2 := by
  have : (u - 4 * a) * (u - 6 * a) = 0 := by linear_combination 5 / 2 * h1 - h2
  rcases mul_eq_zero.1 this with hu | hu
  · left
    linear_combination h1 / 2 + 2 * a * hu
  · right
    linear_combination h1 / 2 + 2 * a * hu

/-- (3) 別解（2 乗して √6 の係数を比較）：√2 + √3 を解にもち，係数がすべて有理数の 2 次方程式
ax² + bx + c = 0（a ≠ 0）は存在しない。 -/
theorem part3 :
    ¬∃ a b c : ℚ, a ≠ 0 ∧ (a : ℝ) * (√2 + √3) ^ 2 + b * (√2 + √3) + c = 0 := by
  rintro ⟨a, b, c, ha, h⟩
  have h1 := sq_mul_eq (mul_eq_of_root h)
  obtain ⟨hp, hq⟩ := eq_zero_of_add_mul_sqrt_six
    (p := 5 * b ^ 2 - (5 * a + c) ^ 2 - 24 * a ^ 2) (q := 2 * b ^ 2 - 4 * a * (5 * a + c))
    (by push_cast; exact h1)
  -- (b/a)² = 8 または (b/a)² = 12 となる有理数 b/a があることになる。
  rcases sq_eq_or_sq_eq hq hp with hb | hb
  · exact Alt.sq_ne_eight (b / a) (by rw [div_pow, hb]; field_simp)
  · exact Alt.sq_ne_twelve (b / a) (by rw [div_pow, hb]; field_simp)

end Alt.Square

end NyushiMath.Kyushu.Y2026.Science.Problem04
