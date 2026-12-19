module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateScience.Problem04

open Real Filter Topology

/-- 数列 {aₙ}，{bₙ} の条件：(i) a₀ = 2cos θ，b₀ = 2sin θ，(ii) a_{n+1} = √(aₙ + 2)，
(iii) a_{n+1} b_{n+1} = bₙ（(ii)，(iii) は添字を 1 ずらして n ≥ 0 で書く）。 -/
def IsSeq (θ : ℝ) (a b : ℕ → ℝ) : Prop :=
  (a 0 = 2 * cos θ ∧ b 0 = 2 * sin θ) ∧
    (∀ n, a (n + 1) = √(a n + 2)) ∧
    ∀ n, a (n + 1) * b (n + 1) = b n

/-- 0 < θ < π/2 のとき，θ/2ⁿ は 0 < θ/2ⁿ < π/2 を満たす。 -/
theorem div_pow_mem {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) (n : ℕ) :
    0 < θ / 2 ^ n ∧ θ / 2 ^ n < π / 2 := by
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨by positivity, ?_⟩
  calc θ / 2 ^ n ≤ θ := div_le_self hθ₀.le h2
    _ < π / 2 := hθ₁

/-- 半角の公式：-π < x < π のとき √(2cos x + 2) = 2cos(x/2)。 -/
theorem sqrt_two_mul_cos_add_two {x : ℝ} (hx₀ : -π < x) (hx₁ : x < π) :
    √(2 * cos x + 2) = 2 * cos (x / 2) := by
  have hc : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h : 2 * cos x + 2 = (2 * cos (x / 2)) ^ 2 := by
    have h' : cos x = 2 * cos (x / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
    rw [h']
    ring
  rw [h, sqrt_sq (by positivity)]

/-- 2倍角の公式：cos(x/2) ≠ 0 のとき 2sin x / (2cos(x/2)) = 2sin(x/2)。 -/
theorem two_mul_sin_div_two_mul_cos_half {x : ℝ} (hc : cos (x / 2) ≠ 0) :
    2 * sin x / (2 * cos (x / 2)) = 2 * sin (x / 2) := by
  have h : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← sin_two_mul]; ring_nf
  rw [div_eq_iff (by positivity), h]
  ring

/-- n = 0, 1, 2, … に対して aₙ = 2cos(θ/2ⁿ)，bₙ = 2sin(θ/2ⁿ)（数学的帰納法）。 -/
theorem a_b_eq {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {a b : ℕ → ℝ} (h : IsSeq θ a b) :
    ∀ n, a n = 2 * cos (θ / 2 ^ n) ∧ b n = 2 * sin (θ / 2 ^ n) := by
  obtain ⟨⟨ha0, hb0⟩, ha, hb⟩ := h
  intro n
  induction n with
  | zero => simpa using ⟨ha0, hb0⟩
  | succ k ih =>
    obtain ⟨hx₀, hx₁⟩ := div_pow_mem hθ₀ hθ₁ k
    have hhalf : θ / 2 ^ (k + 1) = θ / 2 ^ k / 2 := by rw [pow_succ, div_div]
    have hak : a (k + 1) = 2 * cos (θ / 2 ^ (k + 1)) := by
      rw [ha, ih.1, hhalf, sqrt_two_mul_cos_add_two (by linarith) (by linarith)]
    refine ⟨hak, ?_⟩
    have hc : cos (θ / 2 ^ k / 2) ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hne : a (k + 1) ≠ 0 := by
      rw [hak, hhalf]; exact mul_ne_zero two_ne_zero hc
    rw [eq_div_of_mul_eq hne ((mul_comm _ _).trans (hb k)), ih.2, hak, hhalf,
      two_mul_sin_div_two_mul_cos_half hc]

/-- 0 < θ < π/2 のとき，条件 (i)，(ii)，(iii) を満たす数列 {aₙ}，{bₙ} が存在する。 -/
theorem exists_isSeq {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) : ∃ a b, IsSeq θ a b := by
  refine ⟨fun n ↦ 2 * cos (θ / 2 ^ n), fun n ↦ 2 * sin (θ / 2 ^ n), ⟨by simp, by simp⟩,
    fun n ↦ ?_, fun n ↦ ?_⟩
  all_goals
    obtain ⟨hx₀, hx₁⟩ := div_pow_mem hθ₀ hθ₁ n
    have hhalf : θ / 2 ^ (n + 1) = θ / 2 ^ n / 2 := by rw [pow_succ, div_div]
    have hc : cos (θ / 2 ^ n / 2) ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    simp only [hhalf]
  · rw [sqrt_two_mul_cos_add_two (by linarith) (by linarith)]
  · rw [← two_mul_sin_div_two_mul_cos_half hc]
    exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hc)

/-- (1) a₁ = 2cos(θ/2)，b₁ = 2sin(θ/2)，a₂ = 2cos(θ/4)，b₂ = 2sin(θ/4)。 -/
theorem part1 {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {a b : ℕ → ℝ} (h : IsSeq θ a b) :
    a 1 = 2 * cos (θ / 2) ∧ b 1 = 2 * sin (θ / 2) ∧
      a 2 = 2 * cos (θ / 4) ∧ b 2 = 2 * sin (θ / 4) := by
  obtain ⟨ha1, hb1⟩ := a_b_eq hθ₀ hθ₁ h 1
  obtain ⟨ha2, hb2⟩ := a_b_eq hθ₀ hθ₁ h 2
  norm_num at ha1 hb1 ha2 hb2
  exact ⟨ha1, hb1, ha2, hb2⟩

/-- (2) n = 1, 2, … に対して aₙ = 2cos(θ/2ⁿ)，bₙ = 2sin(θ/2ⁿ)。 -/
theorem part2 {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {a b : ℕ → ℝ} (h : IsSeq θ a b)
    {n : ℕ} (_hn : 1 ≤ n) :
    a n = 2 * cos (θ / 2 ^ n) ∧ b n = 2 * sin (θ / 2 ^ n) := by
  exact a_b_eq hθ₀ hθ₁ h n

/-- 2倍角の公式をくり返し使って，2ⁿ sin(θ/2ⁿ) · cos(θ/2) cos(θ/4) ⋯ cos(θ/2ⁿ) = sin θ。 -/
theorem two_pow_mul_sin_mul_prod_cos (θ : ℝ) (n : ℕ) :
    2 ^ n * sin (θ / 2 ^ n) * ∏ i ∈ Finset.Icc 1 n, cos (θ / 2 ^ i) = sin θ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih]
    have h : sin (θ / 2 ^ k) = 2 * sin (θ / 2 ^ (k + 1)) * cos (θ / 2 ^ (k + 1)) := by
      rw [← sin_two_mul]; congr 1; rw [pow_succ]; field_simp
    rw [h, pow_succ]
    ring

/-- θ ≠ 0 のとき，(θ/2ⁿ)/sin(θ/2ⁿ) の逆数 sin(θ/2ⁿ)/(θ/2ⁿ) は n → ∞ で 1 に収束する。 -/
theorem tendsto_sin_div_pow {θ : ℝ} (hθ : θ ≠ 0) :
    Tendsto (fun n : ℕ ↦ sin (θ / 2 ^ n) / (θ / 2 ^ n)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ θ / 2 ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul θ |>.congr fun n ↦ by rw [one_div_pow, mul_one_div]
  have h0' : Tendsto (fun n : ℕ ↦ θ / 2 ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun n ↦ by
      simpa using div_ne_zero hθ (pow_ne_zero n two_ne_zero)⟩
  exact tendsto_sin_div_nhdsNE_zero.comp h0'

/-- (3) a₁a₂⋯aₙ/2ⁿ は n → ∞ で sin θ/θ に収束する。 -/
theorem part3 {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {a b : ℕ → ℝ} (h : IsSeq θ a b) :
    Tendsto (fun n ↦ (∏ i ∈ Finset.Icc 1 n, a i) / 2 ^ n) atTop (𝓝 (sin θ / θ)) := by
  have heq : ∀ n : ℕ, (∏ i ∈ Finset.Icc 1 n, a i) / 2 ^ n =
      (sin θ / θ) / (sin (θ / 2 ^ n) / (θ / 2 ^ n)) := by
    intro n
    obtain ⟨hx₀, hx₁⟩ := div_pow_mem hθ₀ hθ₁ n
    have hs : sin (θ / 2 ^ n) ≠ 0 := (sin_pos_of_pos_of_lt_pi hx₀ (by linarith)).ne'
    have hp : (∏ i ∈ Finset.Icc 1 n, a i) / 2 ^ n =
        ∏ i ∈ Finset.Icc 1 n, cos (θ / 2 ^ i) := by
      rw [Finset.prod_congr rfl fun i _ ↦ (a_b_eq hθ₀ hθ₁ h i).1, Finset.prod_mul_distrib,
        Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, mul_div_cancel_left₀ _ (by positivity)]
    have hθ : θ ≠ 0 := hθ₀.ne'
    rw [hp, ← two_pow_mul_sin_mul_prod_cos θ n]
    field_simp
  simp_rw [heq]
  have hl := (tendsto_const_nhds (x := sin θ / θ)).div (tendsto_sin_div_pow hθ₀.ne') one_ne_zero
  rw [div_one] at hl
  exact hl

namespace Alt.Telescoping

/-- 条件 (iii) aₙbₙ = b_{n-1} を n = 1, …, n で掛け合わせて，a₁a₂⋯aₙ · bₙ = b₀。 -/
theorem prod_mul_b {θ : ℝ} {a b : ℕ → ℝ} (h : IsSeq θ a b) (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, a i) * b n = b 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), mul_assoc, h.2.2 k, ih]

/-- (3) 別解（条件 (iii) の積）：a₁a₂⋯aₙ/2ⁿ は n → ∞ で sin θ/θ に収束する。 -/
theorem part3 {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {a b : ℕ → ℝ} (h : IsSeq θ a b) :
    Tendsto (fun n ↦ (∏ i ∈ Finset.Icc 1 n, a i) / 2 ^ n) atTop (𝓝 (sin θ / θ)) := by
  have heq : ∀ n : ℕ, (∏ i ∈ Finset.Icc 1 n, a i) / 2 ^ n =
      (sin θ / θ) / (sin (θ / 2 ^ n) / (θ / 2 ^ n)) := by
    intro n
    obtain ⟨hx₀, hx₁⟩ := div_pow_mem hθ₀ hθ₁ n
    have hs : sin (θ / 2 ^ n) ≠ 0 := (sin_pos_of_pos_of_lt_pi hx₀ (by linarith)).ne'
    have hθ : θ ≠ 0 := hθ₀.ne'
    have hb : b n ≠ 0 := by
      rw [(a_b_eq hθ₀ hθ₁ h n).2]; exact mul_ne_zero two_ne_zero hs
    rw [eq_div_of_mul_eq hb (prod_mul_b h n), (a_b_eq hθ₀ hθ₁ h n).2, h.1.2]
    field_simp
  simp_rw [heq]
  have hl := (tendsto_const_nhds (x := sin θ / θ)).div (tendsto_sin_div_pow hθ₀.ne') one_ne_zero
  rw [div_one] at hl
  exact hl

end Alt.Telescoping

end NyushiMath.YNU.Y2026.LateScience.Problem04
