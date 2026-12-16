module

public import Mathlib

/-!
# 九州大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.LateScience.Problem02

open Filter Topology Real Set

/-- x ≥ 0 で f' ≥ 0，f(0) = 0 なら，f は x ≥ 0 で単調増加なので x ≥ 0 で f(x) ≥ 0。 -/
theorem nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hd : ∀ x, 0 < x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hf y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
        rw [interior_Ici] at hy
        rw [(hf y).deriv]
        exact hd y hy
  simpa [h0] using hmono self_mem_Ici hx hx

/-- (1) の F''(x) = x - sin x の導関数は F'''(x) = 1 - cos x。 -/
theorem hasDerivAt_sub_sin (x : ℝ) : HasDerivAt (fun x ↦ x - sin x) (1 - cos x) x :=
  (hasDerivAt_id' x).sub (hasDerivAt_sin x)

/-- x - sin x の導関数 1 - cos x は 0 以上なので，x - sin x は単調増加。 -/
theorem monotone_sub_sin : Monotone fun x : ℝ ↦ x - sin x :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_sub_sin x).differentiableAt) fun x ↦ by
    rw [(hasDerivAt_sub_sin x).deriv]
    linarith [cos_le_one x]

/-- x ≥ 0 のとき F''(x) = x - sin x ≥ 0（F''(0) = 0 と単調性から）。 -/
theorem sub_sin_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - sin x := by
  simpa using monotone_sub_sin hx

/-- (1) の F'(x) = cos x - 1 + x²/2 の導関数は F''(x) = x - sin x。 -/
theorem hasDerivAt_F' (x : ℝ) :
    HasDerivAt (fun x ↦ cos x - 1 + x ^ 2 / 2) (x - sin x) x := by
  have h := (((hasDerivAt_cos x).sub_const 1).add ((hasDerivAt_pow 2 x).div_const 2))
  convert h using 1
  push_cast
  ring

/-- x ≥ 0 のとき F'(x) = cos x - 1 + x²/2 ≥ 0（F'' ≥ 0，F'(0) = 0 から）。 -/
theorem F'_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cos x - 1 + x ^ 2 / 2 :=
  nonneg_of_hasDerivAt hasDerivAt_F' (by simp) (fun _ hy ↦ sub_sin_nonneg hy.le) hx

/-- (1) の F(x) = sin x - x + x³/6 の導関数は F'(x) = cos x - 1 + x²/2。 -/
theorem hasDerivAt_F (x : ℝ) :
    HasDerivAt (fun x ↦ sin x - x + x ^ 3 / 6) (cos x - 1 + x ^ 2 / 2) x := by
  have h := (((hasDerivAt_sin x).sub (hasDerivAt_id' x)).add ((hasDerivAt_pow 3 x).div_const 6))
  convert h using 1
  push_cast
  ring

/-- (1) x ≥ 0 のとき sin x ≥ x - x³/6。 -/
theorem part1 (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt hasDerivAt_F (by simp) (fun _ hy ↦ F'_nonneg hy.le) hx
  linarith

/-- a_n は 0 < x < π/2 における方程式 sin x = 1/n の解（n = 1 では解がないので，n ≥ 2 で定める）。 -/
def IsA (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → a n ∈ Ioo 0 (π / 2) ∧ Real.sin (a n) = 1 / n

/-- 条件を満たす数列 a_n が存在する。 -/
theorem exists_isA : ∃ a, IsA a := by
  refine ⟨fun n ↦ arcsin (1 / n), fun n hn ↦ ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < 1 / n := by positivity
  have h1 : (1 : ℝ) / n < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact ⟨⟨arcsin_pos.2 h0, arcsin_lt_pi_div_two.2 h1⟩, sin_arcsin (by linarith) h1.le⟩

/-- 問題文が証明なしで用いてよいとする事実：a_n → 0。 -/
theorem tendsto_a {a : ℕ → ℝ} (ha : IsA a) : Tendsto a atTop (𝓝 0) := by
  -- 0 < x ≤ π/2 で sin x ≥ (2/π) x より，0 < a_n ≤ (π/2)(1/n)
  have hg : Tendsto (fun n : ℕ ↦ π / 2 * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (π / 2)
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (ha n hn).1.1.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨⟨h0, h1⟩, hs⟩ := ha n hn
    have h := mul_le_sin h0.le h1.le
    rw [hs] at h
    calc a n = π / 2 * (2 / π * a n) := by field_simp
      _ ≤ π / 2 * (1 / n) := by gcongr

/-- n ≥ 2 のとき，a_n - a_n³/6 ≤ sin a_n = 1/n ≤ a_n を a_n > 0 で割って
1 - a_n²/6 ≤ 1/(n a_n) ≤ 1。 -/
theorem bounds_inv_mul_a {a : ℕ → ℝ} (ha : IsA a) {n : ℕ} (hn : 2 ≤ n) :
    1 - a n ^ 2 / 6 ≤ 1 / (n * a n) ∧ 1 / (n * a n) ≤ 1 := by
  obtain ⟨⟨h0, _⟩, hs⟩ := ha n hn
  have hn' : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hl : a n - a n ^ 3 / 6 ≤ 1 / n := hs ▸ part1 (a n) h0.le
  have hu : 1 / (n : ℝ) ≤ a n := by linarith [hs ▸ sub_sin_nonneg h0.le]
  have hna : 0 < n * a n := mul_pos hn' h0
  rw [le_div_iff₀ hn'] at hl
  rw [div_le_iff₀ hn', mul_comm] at hu
  constructor
  · rw [le_div_iff₀ hna]
    nlinarith
  · rw [div_le_one hna]
    exact hu

/-- はさみうちの原理より 1/(n a_n) → 1（a_n → 0 を用いる）。 -/
theorem tendsto_inv_mul_a {a : ℕ → ℝ} (ha : IsA a) :
    Tendsto (fun n : ℕ ↦ 1 / (n * a n)) atTop (𝓝 1) := by
  have hl : Tendsto (fun n ↦ 1 - a n ^ 2 / 6) atTop (𝓝 1) := by
    simpa using ((tendsto_a ha).pow 2).div_const 6 |>.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (bounds_inv_mul_a ha hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (bounds_inv_mul_a ha hn).2

/-- (2) n a_n → 1。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsA a) : Tendsto (fun n : ℕ ↦ n * a n) atTop (𝓝 1) := by
  -- 1/(n a_n) → 1 ≠ 0 なので，逆数をとって n a_n → 1
  have h := (tendsto_inv_mul_a ha).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hna : n * a n ≠ 0 := (mul_pos hn' (ha n hn).1.1).ne'
  field_simp

/-- (3) の G'(x) = 1 - x²/2 + x⁴/24 - cos x の導関数は G''(x) = -x + x³/6 + sin x。 -/
theorem hasDerivAt_G' (x : ℝ) :
    HasDerivAt (fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) (sin x - x + x ^ 3 / 6) x := by
  have h := ((((hasDerivAt_pow 2 x).div_const 2).const_sub 1).add
    ((hasDerivAt_pow 4 x).div_const 24)).sub (hasDerivAt_cos x)
  convert h using 1
  push_cast
  ring

/-- x ≥ 0 のとき G'(x) ≥ 0（G''(x) = sin x - x + x³/6 ≥ 0 は (1)，G'(0) = 0 から）。 -/
theorem G'_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x :=
  nonneg_of_hasDerivAt hasDerivAt_G' (by simp)
    (fun y hy ↦ by linarith [part1 y hy.le]) hx

/-- (3) の G(x) = x - x³/6 + x⁵/120 - sin x の導関数は G'(x) = 1 - x²/2 + x⁴/24 - cos x。 -/
theorem hasDerivAt_G (x : ℝ) :
    HasDerivAt (fun x ↦ x - x ^ 3 / 6 + x ^ 5 / 120 - sin x)
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) x := by
  have h := (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
    ((hasDerivAt_pow 5 x).div_const 120)).sub (hasDerivAt_sin x)
  convert h using 1
  push_cast
  ring

/-- (3) x ≥ 0 のとき sin x ≤ x - x³/6 + x⁵/120。 -/
theorem part3 (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt hasDerivAt_G (by simp) (fun _ hy ↦ G'_nonneg hy.le) hx
  linarith

/-- b_n は x > 0 における方程式 x - sin x = 1/n の解（n は自然数）。 -/
def IsB (b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < b n ∧ b n - Real.sin (b n) = 1 / n

/-- 条件を満たす数列 b_n が存在する。 -/
theorem exists_isB : ∃ b, IsB b := by
  -- x - sin x は連続で，x = 0 で 0，x = 2 で 2 - sin 2 ≥ 1 なので中間値の定理を使う
  have h : ∀ n : ℕ, ∃ x : ℝ, 1 ≤ n → 0 < x ∧ x - sin x = 1 / n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun h ↦ absurd h (by norm_num)⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hmem : (1 : ℝ) / n ∈ Icc ((fun x : ℝ ↦ x - sin x) 0) ((fun x : ℝ ↦ x - sin x) 2) := by
      refine ⟨?_, ?_⟩
      · change (0 : ℝ) - sin 0 ≤ 1 / n
        rw [sin_zero, sub_zero]
        positivity
      change (1 : ℝ) / n ≤ 2 - sin 2
      have : (1 : ℝ) / n ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
      linarith [sin_le_one 2]
    obtain ⟨x, ⟨hx0, _⟩, hx⟩ :=
      intermediate_value_Icc (a := 0) (b := 2) (f := fun x : ℝ ↦ x - sin x) (by norm_num)
        (by fun_prop) hmem
    refine ⟨x, fun _ ↦ ⟨lt_of_le_of_ne hx0 ?_, hx⟩⟩
    rintro rfl
    have : (0 : ℝ) < 1 / n := by positivity
    change (0 : ℝ) - sin 0 = 1 / n at hx
    rw [sin_zero, sub_zero] at hx
    linarith
  choose b hb using h
  exact ⟨b, hb⟩

/-- 問題文が証明なしで用いてよいとする事実：b_n → 0。 -/
theorem tendsto_b {b : ℕ → ℝ} (hb : IsB b) : Tendsto b atTop (𝓝 0) := by
  -- ε > 0 に対し ε - sin ε > 0 で，1/n < ε - sin ε なら x - sin x の単調性から b_n < ε
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 (sin_lt hε))
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨h0, hs⟩ := hb n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_pos h0]
  by_contra hge
  have h1 : ε - sin ε ≤ b n - sin (b n) := monotone_sub_sin (not_lt.1 hge)
  have h2 : (1 : ℝ) / n ≤ 1 / ((N : ℝ) + 1) := by
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    gcongr
  linarith

/-- (1)(3) より，x ≥ 0 のとき x³/6 - x⁵/120 ≤ x - sin x ≤ x³/6。 -/
theorem bounds_sub_sin {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 / 6 - x ^ 5 / 120 ≤ x - sin x ∧ x - sin x ≤ x ^ 3 / 6 :=
  ⟨by linarith [part3 x hx], by linarith [part1 x hx]⟩

/-- n ≥ 1 のとき，b_n³/6 - b_n⁵/120 ≤ b_n - sin b_n = 1/n ≤ b_n³/6 を b_n³ > 0 で割って
1/6 - b_n²/120 ≤ 1/(n b_n³) ≤ 1/6。 -/
theorem bounds_inv_mul_b_cube {b : ℕ → ℝ} (hb : IsB b) {n : ℕ} (hn : 1 ≤ n) :
    1 / 6 - b n ^ 2 / 120 ≤ 1 / (n * b n ^ 3) ∧ 1 / (n * b n ^ 3) ≤ 1 / 6 := by
  obtain ⟨h0, hs⟩ := hb n hn
  obtain ⟨hl, hu⟩ := bounds_sub_sin h0.le
  rw [hs] at hl hu
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb3 : 0 < b n ^ 3 := pow_pos h0 3
  have hnb : 0 < n * b n ^ 3 := mul_pos hn' hb3
  rw [le_div_iff₀ hn'] at hl
  rw [div_le_iff₀ hn'] at hu
  constructor
  · rw [le_div_iff₀ hnb]
    nlinarith
  · rw [div_le_iff₀ hnb]
    nlinarith

/-- はさみうちの原理より 1/(n b_n³) → 1/6（b_n → 0 を用いる）。 -/
theorem tendsto_inv_mul_b_cube {b : ℕ → ℝ} (hb : IsB b) :
    Tendsto (fun n : ℕ ↦ 1 / (n * b n ^ 3)) atTop (𝓝 (1 / 6)) := by
  have hl : Tendsto (fun n ↦ 1 / 6 - b n ^ 2 / 120) atTop (𝓝 (1 / 6)) := by
    convert (((tendsto_b hb).pow 2).div_const 120).const_sub (1 / 6 : ℝ) using 2
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (bounds_inv_mul_b_cube hb hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (bounds_inv_mul_b_cube hb hn).2

/-- (4) n b_n³ → 6。 -/
theorem part4 {b : ℕ → ℝ} (hb : IsB b) : Tendsto (fun n : ℕ ↦ n * b n ^ 3) atTop (𝓝 6) := by
  -- 1/(n b_n³) → 1/6 ≠ 0 なので，逆数をとって n b_n³ → 6
  have h := (tendsto_inv_mul_b_cube hb).inv₀ (by norm_num)
  rw [show ((1 : ℝ) / 6)⁻¹ = 6 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnb : n * b n ^ 3 ≠ 0 := (mul_pos hn' (pow_pos (hb n hn).1 3)).ne'
  field_simp

namespace Alt.SinLimit

/-- sin x / x → 1（x → 0）と a_n → 0，a_n > 0 より sin a_n / a_n → 1。 -/
theorem tendsto_sin_a_div_a {a : ℕ → ℝ} (ha : IsA a) :
    Tendsto (fun n : ℕ ↦ sin (a n) / a n) atTop (𝓝 1) := by
  refine tendsto_sin_div_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_a ha, ?_⟩)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (ha n hn).1.1.ne'

/-- (2) 別解（三角関数の基本極限）：n a_n → 1。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsA a) : Tendsto (fun n : ℕ ↦ n * a n) atTop (𝓝 1) := by
  -- n a_n = a_n / sin a_n = (sin a_n / a_n)⁻¹
  have h := (tendsto_sin_a_div_a ha).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨⟨h0, _⟩, hs⟩ := ha n hn
  have hn' : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hs]
  field_simp

end Alt.SinLimit

namespace Alt.LHopital

/-- sin x / (6x) → 1/6（x → +0）：三角関数の基本極限から。 -/
theorem tendsto_sin_div_six_mul :
    Tendsto (fun x : ℝ ↦ sin x / (6 * x)) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have h := (tendsto_sin_div_nhdsNE_zero.mono_left
    (nhdsWithin_mono 0 fun (x : ℝ) (hx : x ∈ Ioi 0) ↦ (mem_Ioi.1 hx).ne')).div_const 6
  convert h using 2 with x
  ring

/-- ロピタルの定理より (1 - cos x)/(3x²) → 1/6（x → +0）。 -/
theorem tendsto_one_sub_cos_div :
    Tendsto (fun x : ℝ ↦ (1 - cos x) / (3 * x ^ 2)) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := sin) (g' := fun x ↦ 6 * x) ?_ ?_ ?_ ?_ ?_
    tendsto_sin_div_six_mul
  · exact Eventually.of_forall fun x ↦ by simpa using (hasDerivAt_cos x).const_sub 1
  · refine Eventually.of_forall fun x ↦ ?_
    convert (hasDerivAt_pow 2 x).const_mul 3 using 1
    push_cast
    ring
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    positivity
  · have h : Tendsto (fun x : ℝ ↦ 1 - cos x) (𝓝 0) (𝓝 (1 - cos 0)) :=
      (continuous_const.sub continuous_cos).tendsto 0
    rw [cos_zero, sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h : Tendsto (fun x : ℝ ↦ 3 * x ^ 2) (𝓝 0) (𝓝 (3 * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto 0
    rw [show (3 : ℝ) * 0 ^ 2 = 0 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds

/-- ロピタルの定理より (x - sin x)/x³ → 1/6（x → +0）。 -/
theorem tendsto_sub_sin_div_cube :
    Tendsto (fun x : ℝ ↦ (x - sin x) / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun x ↦ 1 - cos x) (g' := fun x ↦ 3 * x ^ 2)
    ?_ ?_ ?_ ?_ ?_ tendsto_one_sub_cos_div
  · exact Eventually.of_forall hasDerivAt_sub_sin
  · refine Eventually.of_forall fun x ↦ ?_
    convert hasDerivAt_pow 3 x using 1
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    positivity
  · have h : Tendsto (fun x : ℝ ↦ x - sin x) (𝓝 0) (𝓝 (0 - sin 0)) :=
      (continuous_id.sub continuous_sin).tendsto 0
    rw [sin_zero, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h : Tendsto (fun x : ℝ ↦ x ^ 3) (𝓝 0) (𝓝 (0 ^ 3)) := (continuous_pow 3).tendsto 0
    rw [show (0 : ℝ) ^ 3 = 0 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds

/-- (x - sin x)/x³ → 1/6（x → +0）と b_n → 0，b_n > 0 より 1/(n b_n³) = (b_n - sin b_n)/b_n³ → 1/6。 -/
theorem tendsto_inv_mul_b_cube {b : ℕ → ℝ} (hb : IsB b) :
    Tendsto (fun n : ℕ ↦ 1 / (n * b n ^ 3)) atTop (𝓝 (1 / 6)) := by
  have h := tendsto_sub_sin_div_cube.comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_b hb, ?_⟩)
  · refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨_, hs⟩ := hb n hn
    simp only [Function.comp_apply, hs]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hb n hn).1

/-- (4) 別解（ロピタルの定理）：n b_n³ → 6。 -/
theorem part4 {b : ℕ → ℝ} (hb : IsB b) : Tendsto (fun n : ℕ ↦ n * b n ^ 3) atTop (𝓝 6) := by
  have h := (tendsto_inv_mul_b_cube hb).inv₀ (by norm_num)
  rw [show ((1 : ℝ) / 6)⁻¹ = 6 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnb : n * b n ^ 3 ≠ 0 := (mul_pos hn' (pow_pos (hb n hn).1 3)).ne'
  field_simp

end Alt.LHopital

end NyushiMath.Kyushu.Y2026.LateScience.Problem02
