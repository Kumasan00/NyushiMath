module

public import Mathlib

/-!
# 電気通信大学 2026年度入試 後期 情報理工学域 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/LateInfoEng/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.LateInfoEng.Problem04

open Real Filter Topology

/-- 関数 f_n(x)：n = 1 のとき 1，n ≥ 2 のとき (x - x²)^(n-1)/(n-1)!（n ≥ 1 でだけ使う）。 -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ :=
  if n = 1 then 1 else (x - x ^ 2) ^ (n - 1) / ((n - 1).factorial : ℝ)

/-- 定積分 I_n = ∫₀¹ f_n(x) sin x dx。 -/
noncomputable def I (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, f n x * sin x

/-- n ≥ 1 のとき f_n(x) = (x - x²)^(n-1)/(n-1)!（n = 1 のときも成り立つ）。 -/
theorem f_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    f n x = (x - x ^ 2) ^ (n - 1) / ((n - 1).factorial : ℝ) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp [f]
  · exact ite_eq_right hn.ne'

/-- n ≥ 1 のとき f_n は連続。 -/
theorem continuous_f {n : ℕ} (hn : 1 ≤ n) : Continuous (f n) := by
  rw [funext (f_eq hn)]
  fun_prop

/-- n ≥ 1 のとき f_{n+1}(x) = (x - x²)/n・f_n(x)。 -/
theorem f_succ {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : f (n + 1) x = (x - x ^ 2) / n * f n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [f_eq (by omega), f_eq hn, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.factorial_succ,
    div_mul_div_comm, pow_succ']
  push_cast
  rfl

/-- n ≥ 1 のとき f_{n+1}(0) = f_{n+1}(1) = 0。 -/
theorem f_succ_zero_one {n : ℕ} (hn : 1 ≤ n) : f (n + 1) 0 = 0 ∧ f (n + 1) 1 = 0 := by
  constructor <;> rw [f_succ hn] <;> ring

/-- n ≥ 1 のとき f_{n+1}'(x) = (1 - 2x) f_n(x)。 -/
theorem hasDerivAt_f_succ {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (f (n + 1)) ((1 - 2 * x) * f n x) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [funext (f_eq (n := m + 1 + 1) (by omega)), f_eq hn]
  have h := ((((hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)).pow (m + 1)).div_const
    ((m + 1).factorial : ℝ))
  refine h.congr_deriv ?_
  have h₁ : (m.factorial : ℝ) ≠ 0 := by positivity
  have h₂ : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [Pi.sub_apply, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- 部分積分により，n ≥ 1 のとき I_{n+1} = ∫₀¹ (1 - 2x) f_n(x) cos x dx。 -/
theorem I_succ {n : ℕ} (hn : 1 ≤ n) :
    I (n + 1) = ∫ x in (0 : ℝ)..1, (1 - 2 * x) * f n x * cos x := by
  have hc := continuous_f hn
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := f (n + 1)) (v := fun x ↦ -cos x) (v' := sin)
    (fun x _ ↦ hasDerivAt_f_succ hn x) (fun x _ ↦ (hasDerivAt_cos x).neg.congr_deriv (neg_neg _))
    (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_sin.intervalIntegrable _ _)
  rw [I, h, (f_succ_zero_one hn).1, (f_succ_zero_one hn).2]
  simp only [mul_neg, intervalIntegral.integral_neg]
  ring

/-- (i) I₁ = 1 - cos 1，I₂ = 2 - 2cos 1 - sin 1。 -/
theorem part1 : I 1 = 1 - cos 1 ∧ I 2 = 2 - 2 * cos 1 - sin 1 := by
  have h₁ : I 1 = 1 - cos 1 := by simp [I, f]
  refine ⟨h₁, ?_⟩
  -- I₂ = ∫₀¹ (1 - 2x) cos x dx = [(1 - 2x) sin x]₀¹ + 2∫₀¹ sin x dx
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun x : ℝ ↦ 1 - 2 * x) (u' := fun _ ↦ -2) (v := sin) (v' := cos)
    (fun x _ ↦ by simpa using ((hasDerivAt_id' x).const_mul 2).const_sub 1)
    (fun x _ ↦ hasDerivAt_sin x)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_cos.intervalIntegrable _ _)
  rw [I_succ le_rfl]
  simp only [f, ite_true, mul_one]
  rw [h, intervalIntegral.integral_const_mul, integral_sin, sin_zero, cos_zero]
  ring

/-- n ≥ 1 のとき I_n > 0（0 < x < 1 で f_n(x) > 0，sin x > 0）。 -/
theorem I_pos {n : ℕ} (hn : 1 ≤ n) : 0 < I n := by
  have hc := continuous_f hn
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x hx ↦ ?_) one_pos
  have hx' : 0 < x - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [f_eq hn]
  exact mul_pos (by positivity) (sin_pos_of_pos_of_le_one hx.1 hx.2.le)

/-- 0 ≤ x - x² ≤ 1/4，0 ≤ sin x ≤ 1 により，I_{n+1} ≤ (1/4)ⁿ/n!。 -/
theorem I_succ_le (n : ℕ) : I (n + 1) ≤ (1 / 4) ^ n / n.factorial := by
  have hc := continuous_f (Nat.le_add_left 1 n)
  have h := intervalIntegral.integral_mono_on (a := 0) (b := 1) (μ := MeasureTheory.volume)
    (f := fun x ↦ f (n + 1) x * sin x) (g := fun _ ↦ (1 / 4 : ℝ) ^ n / n.factorial) zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const (fun x hx ↦ by
      have h₀ : 0 ≤ x - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h₁ : x - x ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      rw [f_eq (Nat.le_add_left 1 n), Nat.add_sub_cancel]
      calc (x - x ^ 2) ^ n / (n.factorial : ℝ) * sin x
          ≤ (x - x ^ 2) ^ n / (n.factorial : ℝ) :=
            mul_le_of_le_one_right (by positivity) (sin_le_one x)
        _ ≤ (1 / 4) ^ n / n.factorial := by gcongr)
  simpa [I] using h

/-- (ii) lim_{n→∞} I_n = 0。 -/
theorem part2 : Tendsto I atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact squeeze_zero (fun n ↦ (I_pos (Nat.le_add_left 1 n)).le) I_succ_le
    (FloorSemiring.tendsto_pow_div_factorial_atTop (1 / 4 : ℝ))

/-- n ≥ 1 のとき f_{n+2}'(x) = (1 - 2x) f_{n+1}(x) の導関数は -(4n + 2) f_{n+1}(x) + f_n(x)。 -/
theorem hasDerivAt_deriv_f {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun x ↦ (1 - 2 * x) * f (n + 1) x) (-(4 * n + 2) * f (n + 1) x + f n x) x := by
  have h := (((hasDerivAt_id' x).const_mul 2).const_sub 1).mul (hasDerivAt_f_succ hn x)
  refine h.congr_deriv ?_
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [f_succ hn]
  field_simp
  ring

/-- n ≥ 1 のとき f_{n+2}''(x) = -(4n + 2) f_{n+1}(x) + f_n(x)。 -/
theorem deriv_two_f {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    deriv^[2] (f (n + 2)) x = -(4 * n + 2) * f (n + 1) x + f n x := by
  have h : deriv (f (n + 2)) = fun x ↦ (1 - 2 * x) * f (n + 1) x :=
    funext fun x ↦ (hasDerivAt_f_succ (Nat.le_add_left 1 n) x).deriv
  rw [Function.iterate_succ_apply, Function.iterate_one, h, (hasDerivAt_deriv_f hn x).deriv]

/-- n ≥ 1 のとき，すべての x で c f_{n+1}(x) = d f_n(x) ならば c = d = 0
（c ≠ 0 なら x - x² が 0 < x < 1 で定数になる。x = 1/2，1/3 で比べる）。 -/
theorem eq_zero_of_mul_f_eq {n : ℕ} (hn : 1 ≤ n) {c d : ℝ}
    (h : ∀ x, c * f (n + 1) x = d * f n x) : c = 0 ∧ d = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have key (x : ℝ) (hx : 0 < x - x ^ 2) : c * (x - x ^ 2) = d * n := by
    have hf : f n x ≠ 0 := by
      rw [f_eq hn]
      positivity
    have := h x
    rw [f_succ hn, ← mul_assoc] at this
    have := mul_right_cancel₀ hf this
    rwa [← mul_div_assoc, div_eq_iff hn'] at this
  have h₁ := key (1 / 2) (by norm_num)
  have h₂ := key (1 / 3) (by norm_num)
  have hc : c = 0 := by linarith
  rw [hc, zero_mul] at h₁
  exact ⟨hc, (mul_eq_zero.1 h₁.symm).resolve_right hn'⟩

/-- (iii) 整数 a_n，b が，すべての n ≥ 1 で f_{n+2}'' = a_n f_{n+1} + b f_n を満たすのは，
a_n = -4n - 2（n ≥ 1），b = 1 のときに限る。 -/
theorem part3 (a : ℕ → ℤ) (b : ℤ) :
    (∀ n, 1 ≤ n → ∀ x, deriv^[2] (f (n + 2)) x = a n * f (n + 1) x + b * f n x) ↔
      (∀ n, 1 ≤ n → a n = -4 * (n : ℤ) - 2) ∧ b = 1 := by
  constructor
  · intro h
    have key (n : ℕ) (hn : 1 ≤ n) := eq_zero_of_mul_f_eq hn (c := a n + (4 * n + 2)) (d := 1 - b)
      fun x ↦ by linear_combination deriv_two_f hn x - h n hn x
    refine ⟨fun n hn ↦ ?_, ?_⟩
    · have : (a n : ℝ) = -4 * n - 2 := by linear_combination (key n hn).1
      exact_mod_cast this
    · have : (b : ℝ) = 1 := by linear_combination -(key 1 le_rfl).2
      exact_mod_cast this
  · rintro ⟨ha, rfl⟩ n hn x
    rw [deriv_two_f hn, ha n hn]
    push_cast
    ring

/-- (iv) I_{n+2} = (4n + 2) I_{n+1} - I_n（n ≥ 1）。 -/
theorem part4 (n : ℕ) (hn : 1 ≤ n) : I (n + 2) = (4 * n + 2) * I (n + 1) - I n := by
  have hc := continuous_f hn
  have hc' := continuous_f (Nat.le_add_left 1 n)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun x ↦ (1 - 2 * x) * f (n + 1) x) (v := sin) (v' := cos)
    (fun x _ ↦ hasDerivAt_deriv_f hn x) (fun x _ ↦ hasDerivAt_sin x)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_cos.intervalIntegrable _ _)
  rw [I_succ (Nat.le_add_left 1 n), h, (f_succ_zero_one hn).1, (f_succ_zero_one hn).2]
  simp only [add_mul, mul_assoc]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
  simp only [I]
  ring

/-- sin 1 > 0。 -/
theorem sin_one_pos : 0 < sin 1 := sin_pos_of_pos_of_le_one one_pos le_rfl

/-- 半角の公式により (1 - cos 1)/sin 1 = tan(1/2)。 -/
theorem one_sub_cos_div_sin : (1 - cos 1) / sin 1 = tan (1 / 2) := by
  have hs : sin (1 / 2) ≠ 0 := (sin_pos_of_pos_of_le_one (by norm_num) (by norm_num)).ne'
  have hc : cos (1 / 2) ≠ 0 := (cos_pos_of_le_one (by norm_num [abs_of_pos])).ne'
  have h₁ : sin 1 = 2 * sin (1 / 2) * cos (1 / 2) := by rw [← sin_two_mul]; norm_num
  have h₂ : 1 - cos 1 = 2 * sin (1 / 2) ^ 2 := by
    rw [show (1 : ℝ) = 2 * (1 / 2) by norm_num, cos_two_mul, cos_sq']
    norm_num
    ring
  rw [h₁, h₂, tan_eq_sin_div_cos]
  field_simp

/-- (v) 各 n ≥ 1 に対し，I_n / sin 1 = p_n + q_n tan(1/2) を満たす整数 p_n，q_n が存在する。 -/
theorem part5 (n : ℕ) (hn : 1 ≤ n) : ∃ p q : ℤ, I n / sin 1 = p + q * tan (1 / 2) := by
  have hs := sin_one_pos.ne'
  -- n，n + 1 のときの組で帰納法を回す
  suffices h : (∃ p q : ℤ, I n / sin 1 = p + q * tan (1 / 2)) ∧
      ∃ p q : ℤ, I (n + 1) / sin 1 = p + q * tan (1 / 2) from h.1
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨⟨0, 1, ?_⟩, -1, 2, ?_⟩
    · rw [part1.1, one_sub_cos_div_sin]
      simp
    · rw [part1.2, ← one_sub_cos_div_sin]
      push_cast
      field_simp
      ring
  | succ k hk ih =>
    obtain ⟨⟨p, q, h⟩, p', q', h'⟩ := ih
    refine ⟨⟨p', q', h'⟩, (4 * k + 2) * p' - p, (4 * k + 2) * q' - q, ?_⟩
    rw [part4 k hk, sub_div, mul_div_assoc, h, h']
    push_cast
    ring

/-- (vi) tan(1/2) は無理数である。 -/
theorem part6 : Irrational (tan (1 / 2)) := by
  rintro ⟨r, hr⟩
  have hs := sin_one_pos
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  -- r の分母を β とすると，β I_n / sin 1 は正の整数なので 1 以上
  have hM (n : ℕ) (hn : 1 ≤ n) : 1 ≤ r.den * (I n / sin 1) := by
    obtain ⟨p, q, h⟩ := part5 n hn
    have hpos : 0 < r.den * (I n / sin 1) := mul_pos hd (div_pos (I_pos hn) hs)
    have hM : r.den * (I n / sin 1) = ((r.den * p + q * r.num : ℤ) : ℝ) := by
      rw [h, ← hr, Rat.cast_def]
      push_cast
      field_simp
    rw [hM] at hpos ⊢
    exact_mod_cast hpos
  -- 一方 (ii) より β I_n / sin 1 → 0
  have hlim : Tendsto (fun n ↦ r.den * (I n / sin 1)) atTop (𝓝 0) := by
    simpa using (part2.div_const (sin 1)).const_mul (r.den : ℝ)
  exact absurd (ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hM⟩)) (by norm_num)

end NyushiMath.UEC.Y2026.LateInfoEng.Problem04
