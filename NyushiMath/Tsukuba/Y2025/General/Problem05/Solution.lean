module

public import Mathlib

/-!
# 筑波大学 2025年度入試 文理共通 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem05

open Real Set Filter Topology

/-- 関数 f(x) = sin(log x)/x（x > 1 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := sin (log x) / x

/-- 商の微分：x > 0 で f'(x) = (cos(log x) - sin(log x))/x²。 -/
theorem hasDerivAt_f {x : ℝ} (hx : 0 < x) :
    HasDerivAt f ((cos (log x) - sin (log x)) / x ^ 2) x := by
  have h := ((hasDerivAt_log hx.ne').sin).div (hasDerivAt_id x) hx.ne'
  convert h using 1
  · rfl
  · simp only [id]
    field_simp

/-- x > 0 の近くで f' は (cos(log y) - sin(log y))/y² に等しい。 -/
theorem deriv_f_eventuallyEq {x : ℝ} (hx : 0 < x) :
    deriv f =ᶠ[𝓝 x] fun y ↦ (cos (log y) - sin (log y)) / y ^ 2 := by
  filter_upwards [Ioi_mem_nhds hx] with y hy using (hasDerivAt_f hy).deriv

/-- 商の微分：x > 0 で f''(x) = (sin(log x) - 3cos(log x))/x³。 -/
theorem hasDerivAt_deriv_f {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv f) ((sin (log x) - 3 * cos (log x)) / x ^ 3) x := by
  have h := (((hasDerivAt_log hx.ne').cos).sub ((hasDerivAt_log hx.ne').sin)).div
    (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx.ne')
  refine (h.congr_of_eventuallyEq (deriv_f_eventuallyEq hx)).congr_deriv ?_
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- (1) x > 1 で f'(x) = (cos(log x) - sin(log x))/x²，f''(x) = (sin(log x) - 3cos(log x))/x³。 -/
theorem part1 (x : ℝ) (hx : 1 < x) :
    deriv f x = (cos (log x) - sin (log x)) / x ^ 2 ∧
      deriv (deriv f) x = (sin (log x) - 3 * cos (log x)) / x ^ 3 := by
  have hx0 : 0 < x := one_pos.trans hx
  exact ⟨(hasDerivAt_f hx0).deriv, (hasDerivAt_deriv_f hx0).deriv⟩

/-- 三角関数の合成：cos θ - sin θ = √2 cos(θ + π/4)。 -/
theorem cos_sub_sin (θ : ℝ) : cos θ - sin θ = √2 * cos (θ + π / 4) := by
  rw [cos_add, cos_pi_div_four, sin_pi_div_four]
  have h : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  linear_combination (-(cos θ - sin θ) / 2) * h

/-- x > 0 で f'(x) = √2 cos(log x + π/4)/x²。 -/
theorem deriv_f_eq {x : ℝ} (hx : 0 < x) :
    deriv f x = √2 * cos (log x + π / 4) / x ^ 2 := by
  rw [(hasDerivAt_f hx).deriv, cos_sub_sin]

/-- cos の周期性：cos(2(n - 1)π + s) = cos s。 -/
theorem cos_two_mul_pi_add (n : ℕ) (s : ℝ) : cos (2 * ((n : ℝ) - 1) * π + s) = cos s := by
  have : 2 * ((n : ℝ) - 1) * π + s = s + (((n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [this, cos_add_int_mul_two_pi]

/-- sin の周期性：sin(2(n - 1)π + s) = sin s。 -/
theorem sin_two_mul_pi_add (n : ℕ) (s : ℝ) : sin (2 * ((n : ℝ) - 1) * π + s) = sin s := by
  have : 2 * ((n : ℝ) - 1) * π + s = s + (((n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [this, sin_add_int_mul_two_pi]

/-- e^{2(n-1)π} < x < e^{2(n-1)π+π/4} のとき，2(n-1)π < log x < 2(n-1)π + π/4 より
f'(x) > 0。 -/
theorem deriv_f_pos_left (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (exp (2 * ((n : ℝ) - 1) * π)) (exp (2 * ((n : ℝ) - 1) * π + π / 4))) :
    0 < deriv f x := by
  have hx0 : 0 < x := (exp_pos _).trans hx.1
  have h1 : 2 * ((n : ℝ) - 1) * π < log x := (lt_log_iff_exp_lt hx0).2 hx.1
  have h2 : log x < 2 * ((n : ℝ) - 1) * π + π / 4 := (log_lt_iff_lt_exp hx0).2 hx.2
  have e : log x + π / 4 = 2 * ((n : ℝ) - 1) * π + (log x - 2 * ((n : ℝ) - 1) * π + π / 4) := by
    ring
  rw [deriv_f_eq hx0, e, cos_two_mul_pi_add]
  have hc : 0 < cos (log x - 2 * ((n : ℝ) - 1) * π + π / 4) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  exact div_pos (mul_pos (by positivity) hc) (by positivity)

/-- e^{2(n-1)π+π/4} < x < e^{2(n-1)π+5π/4} のとき，π/2 < log x - 2(n-1)π + π/4 < 3π/2 より
f'(x) < 0。 -/
theorem deriv_f_neg_mid (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (exp (2 * ((n : ℝ) - 1) * π + π / 4))
      (exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4))) :
    deriv f x < 0 := by
  have hx0 : 0 < x := (exp_pos _).trans hx.1
  have h1 : 2 * ((n : ℝ) - 1) * π + π / 4 < log x := (lt_log_iff_exp_lt hx0).2 hx.1
  have h2 : log x < 2 * ((n : ℝ) - 1) * π + 5 * π / 4 := (log_lt_iff_lt_exp hx0).2 hx.2
  have e : log x + π / 4 = 2 * ((n : ℝ) - 1) * π + (log x - 2 * ((n : ℝ) - 1) * π + π / 4) := by
    ring
  rw [deriv_f_eq hx0, e, cos_two_mul_pi_add]
  have hc : cos (log x - 2 * ((n : ℝ) - 1) * π + π / 4) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hc) (by positivity)

/-- e^{2(n-1)π+5π/4} < x < e^{2nπ} のとき，3π/2 < log x - 2(n-1)π + π/4 < 9π/4 より
f'(x) > 0。 -/
theorem deriv_f_pos_right (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4)) (exp (2 * n * π))) :
    0 < deriv f x := by
  have hx0 : 0 < x := (exp_pos _).trans hx.1
  have h1 : 2 * ((n : ℝ) - 1) * π + 5 * π / 4 < log x := (lt_log_iff_exp_lt hx0).2 hx.1
  have h2 : log x < 2 * n * π := (log_lt_iff_lt_exp hx0).2 hx.2
  have e : log x + π / 4 = 2 * ((n : ℝ) - 1) * π + (log x - 2 * ((n : ℝ) - 1) * π + π / 4) := by
    ring
  rw [deriv_f_eq hx0, e, cos_two_mul_pi_add, ← cos_sub_two_pi]
  have hc : 0 < cos (log x - 2 * ((n : ℝ) - 1) * π + π / 4 - 2 * π) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩
  exact div_pos (mul_pos (by positivity) hc) (by positivity)

/-- f は x > 0 で連続。 -/
theorem continuousOn_f {s : Set ℝ} (hs : s ⊆ Ioi 0) : ContinuousOn f s :=
  fun _ hx ↦ (hasDerivAt_f (hs hx)).continuousAt.continuousWithinAt

/-- f は x > 0 で微分可能。 -/
theorem differentiableOn_f {s : Set ℝ} (hs : s ⊆ Ioi 0) : DifferentiableOn ℝ f s :=
  fun _ hx ↦ (hasDerivAt_f (hs hx)).differentiableAt.differentiableWithinAt

/-- e^{2(n-1)π} < e^{2(n-1)π+π/4} < e^{2(n-1)π+5π/4} < e^{2nπ}。 -/
theorem exp_lt_exp_lt_exp_lt_exp (n : ℕ) :
    exp (2 * ((n : ℝ) - 1) * π) < exp (2 * ((n : ℝ) - 1) * π + π / 4) ∧
      exp (2 * ((n : ℝ) - 1) * π + π / 4) < exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4) ∧
      exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4) < exp (2 * n * π) := by
  refine ⟨exp_lt_exp.2 ?_, exp_lt_exp.2 ?_, exp_lt_exp.2 ?_⟩ <;> linarith [pi_pos]

/-- 増減表より，f は x = e^{2(n-1)π+π/4} で極大値をとる。 -/
theorem isLocalMax_f (n : ℕ) : IsLocalMax f (exp (2 * ((n : ℝ) - 1) * π + π / 4)) := by
  obtain ⟨h1, h2, -⟩ := exp_lt_exp_lt_exp_lt_exp n
  refine isLocalMax_of_deriv_Ioo h1 h2 (hasDerivAt_f (exp_pos _)).continuousAt
    (differentiableOn_f fun x hx ↦ (exp_pos _).trans hx.1)
    (differentiableOn_f fun x hx ↦ (exp_pos _).trans hx.1)
    (fun x hx ↦ (deriv_f_pos_left n hx).le) (fun x hx ↦ (deriv_f_neg_mid n hx).le)

/-- 増減表より，f は x = e^{2(n-1)π+5π/4} で極小値をとる。 -/
theorem isLocalMin_f (n : ℕ) : IsLocalMin f (exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4)) := by
  obtain ⟨-, h2, h3⟩ := exp_lt_exp_lt_exp_lt_exp n
  refine isLocalMin_of_deriv_Ioo h2 h3 (hasDerivAt_f (exp_pos _)).continuousAt
    (differentiableOn_f fun x hx ↦ (exp_pos _).trans hx.1)
    (differentiableOn_f fun x hx ↦ (exp_pos _).trans hx.1)
    (fun x hx ↦ (deriv_f_neg_mid n hx).le) (fun x hx ↦ (deriv_f_pos_right n hx).le)

/-- 増減表より，f は e^{2(n-1)π} ≤ x ≤ e^{2(n-1)π+π/4} で増加。 -/
theorem strictMonoOn_f_left (n : ℕ) :
    StrictMonoOn f
      (Icc (exp (2 * ((n : ℝ) - 1) * π)) (exp (2 * ((n : ℝ) - 1) * π + π / 4))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuousOn_f fun x hx ↦ (exp_pos _).trans_le hx.1) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_f_pos_left n hx

/-- 増減表より，f は e^{2(n-1)π+π/4} ≤ x ≤ e^{2(n-1)π+5π/4} で減少。 -/
theorem strictAntiOn_f_mid (n : ℕ) :
    StrictAntiOn f
      (Icc (exp (2 * ((n : ℝ) - 1) * π + π / 4)) (exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4))) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuousOn_f fun x hx ↦ (exp_pos _).trans_le hx.1) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_f_neg_mid n hx

/-- p ≤ x ≤ q で狭義減少なら，x = q で極大値をとらない（q の左側で f(x) > f(q)）。 -/
theorem not_isLocalMax_of_strictAntiOn {p q : ℝ} (hpq : p < q)
    (h : StrictAntiOn f (Icc p q)) : ¬IsLocalMax f q := by
  intro hmax
  obtain ⟨y, hy, hyI⟩ :=
    ((hmax.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hpq)).exists
  exact (h ⟨hyI.1.le, hyI.2.le⟩ ⟨hpq.le, le_rfl⟩ hyI.2).not_ge hy

/-- p ≤ x ≤ q で狭義増加なら，x = q で極小値をとらない（q の左側で f(x) < f(q)）。 -/
theorem not_isLocalMin_of_strictMonoOn {p q : ℝ} (hpq : p < q)
    (h : StrictMonoOn f (Icc p q)) : ¬IsLocalMin f q := by
  intro hmin
  obtain ⟨y, hy, hyI⟩ :=
    ((hmin.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hpq)).exists
  exact (h ⟨hyI.1.le, hyI.2.le⟩ ⟨hpq.le, le_rfl⟩ hyI.2).not_ge hy

/-- 増減表より，e^{2(n-1)π} < x < e^{2nπ} で f'(x) = 0 となるのは
x = e^{2(n-1)π+π/4}，e^{2(n-1)π+5π/4} のときだけ。 -/
theorem eq_of_deriv_f_eq_zero (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (exp (2 * ((n : ℝ) - 1) * π)) (exp (2 * n * π))) (h : deriv f x = 0) :
    x = exp (2 * ((n : ℝ) - 1) * π + π / 4) ∨ x = exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4) := by
  rcases lt_trichotomy x (exp (2 * ((n : ℝ) - 1) * π + π / 4)) with h1 | h1 | h1
  · exact absurd h (deriv_f_pos_left n ⟨hx.1, h1⟩).ne'
  · exact Or.inl h1
  rcases lt_trichotomy x (exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4)) with h2 | h2 | h2
  · exact absurd h (deriv_f_neg_mid n ⟨h1, h2⟩).ne
  · exact Or.inr h2
  · exact absurd h (deriv_f_pos_right n ⟨h2, hx.2⟩).ne'

/-- (2) の極大値をとる x：f が x で極大値をとり，e^{2(n-1)π} < x < e^{2nπ}。 -/
def IsMaxPoint (n : ℕ) (x : ℝ) : Prop :=
  IsLocalMax f x ∧ x ∈ Ioo (exp (2 * ((n : ℝ) - 1) * π)) (exp (2 * n * π))

/-- (2) の極小値をとる x：f が x で極小値をとり，e^{2(n-1)π} < x < e^{2nπ}。 -/
def IsMinPoint (n : ℕ) (x : ℝ) : Prop :=
  IsLocalMin f x ∧ x ∈ Ioo (exp (2 * ((n : ℝ) - 1) * π)) (exp (2 * n * π))

/-- (2) の極大値をとる x は x = e^{2(n-1)π+π/4} だけ。 -/
theorem isMaxPoint_iff (n : ℕ) (x : ℝ) :
    IsMaxPoint n x ↔ x = exp (2 * ((n : ℝ) - 1) * π + π / 4) := by
  obtain ⟨h1, h2, h3⟩ := exp_lt_exp_lt_exp_lt_exp n
  constructor
  · rintro ⟨hmax, hx⟩
    rcases eq_of_deriv_f_eq_zero n hx hmax.deriv_eq_zero with rfl | rfl
    · rfl
    · exact absurd hmax (not_isLocalMax_of_strictAntiOn h2 (strictAntiOn_f_mid n))
  · rintro rfl
    exact ⟨isLocalMax_f n, h1, h2.trans h3⟩

/-- (2) の極小値をとる x は x = e^{2(n-1)π+5π/4} だけ。 -/
theorem isMinPoint_iff (n : ℕ) (x : ℝ) :
    IsMinPoint n x ↔ x = exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4) := by
  obtain ⟨h1, h2, h3⟩ := exp_lt_exp_lt_exp_lt_exp n
  constructor
  · rintro ⟨hmin, hx⟩
    rcases eq_of_deriv_f_eq_zero n hx hmin.deriv_eq_zero with rfl | rfl
    · exact absurd hmin (not_isLocalMin_of_strictMonoOn h1 (strictMonoOn_f_left n))
    · rfl
  · rintro rfl
    exact ⟨isLocalMin_f n, h1.trans h2, h3⟩

/-- (2) 正の整数 n に対し，f が極大値をとる x で e^{2(n-1)π} < x < e^{2nπ} となるものは
ただ1つ存在し，極小値をとる x で e^{2(n-1)π} < x < e^{2nπ} となるものもただ1つ存在する。 -/
theorem part2 (n : ℕ) (_hn : 1 ≤ n) : (∃! x, IsMaxPoint n x) ∧ ∃! x, IsMinPoint n x := by
  exact ⟨⟨_, (isMaxPoint_iff n _).2 rfl, fun _ h ↦ (isMaxPoint_iff n _).1 h⟩,
      ⟨_, (isMinPoint_iff n _).2 rfl, fun _ h ↦ (isMinPoint_iff n _).1 h⟩⟩

/-- (3) の αₙ，βₙ（n = 1, 2, 3, …）はとれる。 -/
theorem exists_alpha_beta :
    ∃ α β : ℕ → ℝ, (∀ n, 1 ≤ n → IsMaxPoint n (α n)) ∧ ∀ n, 1 ≤ n → IsMinPoint n (β n) := by
  exact ⟨fun n ↦ exp (2 * ((n : ℝ) - 1) * π + π / 4),
    fun n ↦ exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4),
    fun n _ ↦ (isMaxPoint_iff n _).2 rfl, fun n _ ↦ (isMinPoint_iff n _).2 rfl⟩

/-- f''(e^{2(n-1)π+π/4}) = -√2 e^{21π/4} (e^{-6π})ⁿ。 -/
theorem deriv_deriv_f_alpha (n : ℕ) :
    deriv (deriv f) (exp (2 * ((n : ℝ) - 1) * π + π / 4)) =
      -√2 * exp (21 * π / 4) * exp (-(6 * π)) ^ n := by
  rw [(hasDerivAt_deriv_f (exp_pos _)).deriv, log_exp, sin_two_mul_pi_add, cos_two_mul_pi_add,
    sin_pi_div_four, cos_pi_div_four]
  have key : exp (21 * π / 4) * exp (-(6 * π)) ^ n *
      exp (2 * ((n : ℝ) - 1) * π + π / 4) ^ 3 = 1 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add, exp_eq_one_iff]
    push_cast
    ring
  have h3 : exp (2 * ((n : ℝ) - 1) * π + π / 4) ^ 3 ≠ 0 := by positivity
  rw [div_eq_iff h3]
  linear_combination √2 * key

/-- f''(e^{2(n-1)π+5π/4}) = √2 e^{9π/4} (e^{-6π})ⁿ。 -/
theorem deriv_deriv_f_beta (n : ℕ) :
    deriv (deriv f) (exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4)) =
      √2 * exp (9 * π / 4) * exp (-(6 * π)) ^ n := by
  have e : 5 * π / 4 = π / 4 + π := by ring
  rw [(hasDerivAt_deriv_f (exp_pos _)).deriv, log_exp, sin_two_mul_pi_add, cos_two_mul_pi_add,
    e, sin_add_pi, cos_add_pi, sin_pi_div_four, cos_pi_div_four]
  have key : exp (9 * π / 4) * exp (-(6 * π)) ^ n *
      exp (2 * ((n : ℝ) - 1) * π + (π / 4 + π)) ^ 3 = 1 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add, exp_eq_one_iff]
    push_cast
    ring
  have h3 : exp (2 * ((n : ℝ) - 1) * π + (π / 4 + π)) ^ 3 ≠ 0 := by positivity
  rw [div_eq_iff h3]
  linear_combination (-√2) * key

/-- 無限等比級数：0 ≤ r < 1 のとき ∑_{n=1}^∞ c rⁿ = c · r/(1 - r)。 -/
theorem tendsto_sum_Icc_geometric (c r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, c * r ^ n) atTop (𝓝 (c * (r / (1 - r)))) := by
  have hs : HasSum (fun k : ℕ ↦ c * r ^ (k + 1)) (c * (r / (1 - r))) := by
    convert (hasSum_geometric_of_lt_one h0 h1).mul_left (c * r) using 1
    · ext k
      ring
    · ring
  convert hs.tendsto_sum_nat using 2 with N
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- (3) S = ∑_{n=1}^∞ f''(αₙ)，T = ∑_{n=1}^∞ f''(βₙ) はともに収束して 0 でなく，
(1/π){log|S| - log|T|} = 3。 -/
theorem part3 (α β : ℕ → ℝ) (hα : ∀ n, 1 ≤ n → IsMaxPoint n (α n))
    (hβ : ∀ n, 1 ≤ n → IsMinPoint n (β n)) :
    ∃ S T : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, deriv (deriv f) (α n)) atTop (𝓝 S) ∧
      Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, deriv (deriv f) (β n)) atTop (𝓝 T) ∧
      S ≠ 0 ∧ T ≠ 0 ∧ 1 / π * (log |S| - log |T|) = 3 := by
  -- 公比 e^{-6π} の無限等比級数 σ = ∑_{n=1}^∞ (e^{-6π})ⁿ > 0
  have hr0 : 0 < exp (-(6 * π)) := exp_pos _
  have hr1 : exp (-(6 * π)) < 1 := exp_lt_one_iff.2 (by linarith [pi_pos])
  have hσ : 0 < exp (-(6 * π)) / (1 - exp (-(6 * π))) := div_pos hr0 (by linarith)
  set σ := exp (-(6 * π)) / (1 - exp (-(6 * π)))
  have hS : -√2 * exp (21 * π / 4) * σ < 0 := by
    have : 0 < √2 * exp (21 * π / 4) * σ := by positivity
    linarith
  have hT : 0 < √2 * exp (9 * π / 4) * σ := by positivity
  refine ⟨-√2 * exp (21 * π / 4) * σ, √2 * exp (9 * π / 4) * σ, ?_, ?_, hS.ne, hT.ne', ?_⟩
  · have := tendsto_sum_Icc_geometric (-√2 * exp (21 * π / 4)) _ hr0.le hr1
    refine this.congr fun N ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    rw [(isMaxPoint_iff n _).1 (hα n (Finset.mem_Icc.1 hn).1), deriv_deriv_f_alpha]
  · have := tendsto_sum_Icc_geometric (√2 * exp (9 * π / 4)) _ hr0.le hr1
    refine this.congr fun N ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    rw [(isMinPoint_iff n _).1 (hβ n (Finset.mem_Icc.1 hn).1), deriv_deriv_f_beta]
  · -- log|S| - log|T| = log(|S|/|T|) = log e^{3π} = 3π
    rw [← log_div (abs_pos.2 hS.ne).ne' (abs_pos.2 hT.ne').ne', abs_of_neg hS, abs_of_pos hT]
    have : -(-√2 * exp (21 * π / 4) * σ) / (√2 * exp (9 * π / 4) * σ) = exp (3 * π) := by
      have h : exp (3 * π) * exp (9 * π / 4) = exp (21 * π / 4) := by
        rw [← exp_add]
        ring_nf
      rw [div_eq_iff hT.ne']
      linear_combination (-(√2 * σ)) * h
    rw [this, log_exp]
    field_simp

namespace Alt.Ratio

/-- f''(e^{θ+π}) = -e^{-3π} f''(e^θ)：sin，cos は π ずらすと符号が変わり，分母は e^{3π} 倍になる。 -/
theorem deriv_deriv_f_exp_add_pi (θ : ℝ) :
    deriv (deriv f) (exp (θ + π)) = -exp (-(3 * π)) * deriv (deriv f) (exp θ) := by
  rw [(hasDerivAt_deriv_f (exp_pos _)).deriv, (hasDerivAt_deriv_f (exp_pos _)).deriv, log_exp,
    log_exp, sin_add_pi, cos_add_pi, ← exp_natCast_mul, ← exp_natCast_mul]
  have h : exp (3 * π) * exp ((3 : ℕ) * θ) = exp ((3 : ℕ) * (θ + π)) := by
    rw [← exp_add]
    push_cast
    ring_nf
  have h' : exp (-(3 * π)) * exp (3 * π) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [← h]
  field_simp
  linear_combination (sin θ - 3 * cos θ) * h'

/-- αₙ = e^{2(n-1)π+π/4}，βₙ = e^{2(n-1)π+5π/4} より f''(αₙ) = -e^{3π} f''(βₙ)。 -/
theorem deriv_deriv_f_alpha_eq (n : ℕ) :
    deriv (deriv f) (exp (2 * ((n : ℝ) - 1) * π + π / 4)) =
      -exp (3 * π) * deriv (deriv f) (exp (2 * ((n : ℝ) - 1) * π + 5 * π / 4)) := by
  have e : 2 * ((n : ℝ) - 1) * π + 5 * π / 4 = 2 * ((n : ℝ) - 1) * π + π / 4 + π := by ring
  rw [e, deriv_deriv_f_exp_add_pi, ← mul_assoc, neg_mul_neg, ← exp_add]
  ring_nf
  rw [exp_zero, one_mul]

/-- (3) 別解（比をとる）：f''(αₙ) = -e^{3π} f''(βₙ) より S = -e^{3π} T となり，
(1/π){log|S| - log|T|} = 3。 -/
theorem part3 (α β : ℕ → ℝ) (hα : ∀ n, 1 ≤ n → IsMaxPoint n (α n))
    (hβ : ∀ n, 1 ≤ n → IsMinPoint n (β n)) :
    ∃ S T : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, deriv (deriv f) (α n)) atTop (𝓝 S) ∧
      Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, deriv (deriv f) (β n)) atTop (𝓝 T) ∧
      S ≠ 0 ∧ T ≠ 0 ∧ 1 / π * (log |S| - log |T|) = 3 := by
  -- T = ∑_{n=1}^∞ f''(βₙ) は無限等比級数で，T > 0
  have hr0 : 0 < exp (-(6 * π)) := exp_pos _
  have hr1 : exp (-(6 * π)) < 1 := exp_lt_one_iff.2 (by linarith [pi_pos])
  set T := √2 * exp (9 * π / 4) * (exp (-(6 * π)) / (1 - exp (-(6 * π))))
  have hT : 0 < T := by
    have : 0 < 1 - exp (-(6 * π)) := by linarith
    positivity
  have hTt : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, deriv (deriv f) (β n)) atTop (𝓝 T) := by
    have := tendsto_sum_Icc_geometric (√2 * exp (9 * π / 4)) _ hr0.le hr1
    refine this.congr fun N ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    rw [(isMinPoint_iff n _).1 (hβ n (Finset.mem_Icc.1 hn).1), deriv_deriv_f_beta]
  -- S = -e^{3π} T
  have hSt : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, deriv (deriv f) (α n)) atTop
      (𝓝 (-exp (3 * π) * T)) := by
    refine (hTt.const_mul (-exp (3 * π))).congr fun N ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [(isMaxPoint_iff n _).1 (hα n (Finset.mem_Icc.1 hn).1),
      (isMinPoint_iff n _).1 (hβ n (Finset.mem_Icc.1 hn).1), deriv_deriv_f_alpha_eq]
  have hS : -exp (3 * π) * T < 0 := by
    have : 0 < exp (3 * π) * T := by positivity
    linarith
  refine ⟨_, _, hSt, hTt, hS.ne, hT.ne', ?_⟩
  -- log|S| = log(e^{3π}|T|) = 3π + log|T|
  rw [abs_of_neg hS, abs_of_pos hT, neg_mul, neg_neg, log_mul (exp_pos _).ne' hT.ne', log_exp]
  field_simp
  ring

end Alt.Ratio

end NyushiMath.Tsukuba.Y2025.General.Problem05
