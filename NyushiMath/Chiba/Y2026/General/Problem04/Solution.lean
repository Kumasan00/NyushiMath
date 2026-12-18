module

public import Mathlib
import NyushiMath.Lib.Trigonometric

/-!
# 千葉大学 2026年度入試 文理共通 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem04

open Real

/-! ### (1) -/

/-- 24ⁿ = 2³ⁿ · 3ⁿ。 -/
theorem pow_eq (n : ℕ) : 24 ^ n = 2 ^ (3 * n) * 3 ^ n := by
  rw [pow_mul, ← mul_pow]
  norm_num

/-- 24ⁿ = 2³ⁿ · 3ⁿ の正の約数は (3n + 1)(n + 1) 個。 -/
theorem card_divisors_pow (n : ℕ) : (24 ^ n).divisors.card = (3 * n + 1) * (n + 1) := by
  rw [pow_eq, Nat.Coprime.card_divisors_mul (Nat.Coprime.pow _ _ (by norm_num)),
    Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow Nat.prime_three,
    Finset.card_map, Finset.card_map, Finset.card_range, Finset.card_range]

/-- 24ⁿ⁺¹ = 24 · 24ⁿ の正の約数のうち 24 の倍数であるものは，24ⁿ の正の約数 N を用いて
24N と表されるもの。 -/
theorem filter_dvd_eq (n : ℕ) :
    (24 ^ (n + 1)).divisors.filter (fun d ↦ 24 ∣ d) =
      (24 ^ n).divisors.image (fun N ↦ 24 * N) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, N, rfl⟩
    rw [pow_succ'] at hd
    exact ⟨N, ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd, by positivity⟩, rfl⟩
  · rintro ⟨N, ⟨hN, -⟩, rfl⟩
    refine ⟨⟨?_, by positivity⟩, dvd_mul_right _ _⟩
    rw [pow_succ']
    exact mul_dvd_mul_left 24 hN

/-- 24ⁿ⁺¹ の正の約数のうち 24 の倍数であるものは，24ⁿ の正の約数と同じ (3n + 1)(n + 1) 個。 -/
theorem card_filter_dvd (n : ℕ) :
    ((24 ^ (n + 1)).divisors.filter (fun d ↦ 24 ∣ d)).card = (3 * n + 1) * (n + 1) := by
  rw [filter_dvd_eq, Finset.card_image_of_injective _ (mul_right_injective₀ (by norm_num)),
    card_divisors_pow]

/-- (1) n が正の整数のとき，24ⁿ の正の約数のうち 24 の倍数でないものは 6n + 1 個。 -/
theorem part1 (n : ℕ) (hn : 0 < n) :
    ((24 ^ n).divisors.filter (fun d ↦ ¬ 24 ∣ d)).card = 6 * n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- 約数全体の個数から 24 の倍数の個数を引く
  have h := Finset.card_filter_add_card_filter_not (s := (24 ^ (m + 1)).divisors)
    (fun d ↦ 24 ∣ d)
  rw [card_filter_dvd, card_divisors_pow] at h
  linarith

/-! ### (2) -/

/-- 関数 f(x) = 2 sin x + cos x。 -/
noncomputable def f (x : ℝ) : ℝ := 2 * sin x + cos x

/-- 三角関数の合成：cos α = 2/√5，sin α = 1/√5，0 < α < π/4 となる α があり，
f(x) = √5 sin(x + α)。 -/
theorem exists_alpha :
    ∃ α, 0 < α ∧ α < π / 4 ∧ cos α = 2 / √5 ∧ sin α = 1 / √5 ∧
      ∀ x, f x = √5 * sin (x + α) := by
  obtain ⟨α, h₁, h₂, hc, hs, hf⟩ := NyushiMath.exists_sin_add 2 1 (Or.inl two_ne_zero)
  have h5 : √((2 : ℝ) ^ 2 + 1 ^ 2) = √5 := by norm_num
  rw [h5] at hc hs hf
  have hc0 : 0 < cos α := by rw [hc]; positivity
  have hs0 : 0 < sin α := by rw [hs]; positivity
  -- sin α > 0，cos α > 0 より 0 < α < π/2
  have hα0 : 0 < α := by
    by_contra h
    push Not at h
    exact absurd (sin_nonpos_of_nonpos_of_neg_pi_le h h₁.le) (not_le.2 hs0)
  have hα2 : α < π / 2 := by
    by_contra h
    push Not at h
    exact absurd (cos_nonpos_of_pi_div_two_le_of_le h (by linarith)) (not_le.2 hc0)
  -- tan α = 1/2 < 1 = tan(π/4) より α < π/4
  have htan : tan α = 1 / 2 := by
    rw [tan_eq_sin_div_cos, hs, hc]
    field_simp
  refine ⟨α, hα0, ?_, hc, hs, fun x ↦ ?_⟩
  · by_contra h
    push Not at h
    have := strictMonoOn_tan.monotoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith, hα2⟩ h
    rw [tan_pi_div_four, htan] at this
    norm_num at this
  · rw [← hf, f, one_mul]

/-- 0 < α < π/4，0 ≤ x ≤ π/2 のとき sin α ≤ sin(x + α)（α ≤ x + α ≤ π/2 + α < π - α）。 -/
theorem sin_le_sin_add {α x : ℝ} (hα₁ : 0 < α) (hα₂ : α < π / 4)
    (hx : x ∈ Set.Icc 0 (π / 2)) : sin α ≤ sin (x + α) := by
  rcases le_total (x + α) (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith [hx.1])
  · rw [← sin_pi_sub (x + α)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hx.2])

/-- (2) 0 ≤ x ≤ π/2 における f の最小値は 1，最大値は √5。 -/
theorem part2 :
    IsLeast (f '' Set.Icc 0 (π / 2)) 1 ∧ IsGreatest (f '' Set.Icc 0 (π / 2)) √5 := by
  obtain ⟨α, hα₁, hα₂, -, hs, hf⟩ := exists_alpha
  have h5 : 0 < √5 := by positivity
  constructor
  · -- x = 0 で最小値 √5 sin α = 1
    refine ⟨⟨0, ⟨le_rfl, by positivity⟩, by simp [f]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hf]
    calc (1 : ℝ) = √5 * sin α := by rw [hs]; field_simp
      _ ≤ √5 * sin (x + α) := mul_le_mul_of_nonneg_left (sin_le_sin_add hα₁ hα₂ hx) h5.le
  · -- x = π/2 - α で最大値 √5
    refine ⟨⟨π / 2 - α, ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · rw [hf, sub_add_cancel, sin_pi_div_two, mul_one]
    · rintro _ ⟨x, -, rfl⟩
      rw [hf]
      nlinarith [sin_le_one (x + α)]

/-! ### (3) -/

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- ℓ₁：2つの平面 x - y = 0，z - 1 = 0 の交線。 -/
def ℓ₁ : Set Space := {p | p 0 - p 1 = 0} ∩ {p | p 2 - 1 = 0}

/-- ℓ₂：2つの平面 x - 2y = 0，x - 2z + 2 = 0 の交線。 -/
def ℓ₂ : Set Space := {p | p 0 - 2 * p 1 = 0} ∩ {p | p 0 - 2 * p 2 + 2 = 0}

/-- 方向ベクトルが u, v の2直線のなす角（0 以上 π/2 以下）：u, v のなす角 θ（0 ≤ θ ≤ π）を，
π/2 を超えるときは π - θ に折り返したもの。 -/
noncomputable def lineAngle (u v : Space) : ℝ :=
  min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v)

/-- ℓ₁ は2点以上を含む（(3) のなす角の主張が空虚に真にならないことの確認）。 -/
theorem ℓ₁_nontrivial : ℓ₁.Nontrivial := by
  refine ⟨!₂[0, 0, 1], by simp [ℓ₁], !₂[1, 1, 1], by simp [ℓ₁], fun h ↦ ?_⟩
  have := congrArg (· 0) h
  simp at this

/-- ℓ₂ は2点以上を含む（(3) のなす角の主張が空虚に真にならないことの確認）。 -/
theorem ℓ₂_nontrivial : ℓ₂.Nontrivial := by
  refine ⟨!₂[0, 0, 1], by simp [ℓ₂], !₂[2, 1, 2], by simp [ℓ₂]; norm_num, fun h ↦ ?_⟩
  have := congrArg (· 0) h
  simp at this

/-- ℓ₁ と ℓ₂ の交点は (0, 0, 1)（4つの平面の方程式を連立して解く）。 -/
theorem inter_eq : ℓ₁ ∩ ℓ₂ = {!₂[0, 0, 1]} := by
  ext p
  simp only [ℓ₁, ℓ₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    simp

/-- ℓ₁ 上の点は (t, t, 1) と表される。 -/
theorem exists_eq_of_mem_ℓ₁ {p : Space} (hp : p ∈ ℓ₁) : ∃ t : ℝ, p = !₂[t, t, 1] := by
  obtain ⟨h₁, h₂⟩ := hp
  simp only [Set.mem_ofPred_eq] at h₁ h₂
  refine ⟨p 0, ?_⟩
  ext i
  fin_cases i <;> simp <;> linarith

/-- ℓ₂ 上の点は (2s, s, s + 1) と表される。 -/
theorem exists_eq_of_mem_ℓ₂ {p : Space} (hp : p ∈ ℓ₂) : ∃ s : ℝ, p = !₂[2 * s, s, s + 1] := by
  obtain ⟨h₁, h₂⟩ := hp
  simp only [Set.mem_ofPred_eq] at h₁ h₂
  refine ⟨p 1, ?_⟩
  ext i
  fin_cases i <;> simp <;> linarith

/-- ℓ₁ 上の異なる2点 A, B について，AB→ は方向ベクトル (1, 1, 0) の 0 でない定数倍。 -/
theorem exists_smul_of_mem_ℓ₁ {A B : Space} (hA : A ∈ ℓ₁) (hB : B ∈ ℓ₁) (hAB : A ≠ B) :
    ∃ k : ℝ, k ≠ 0 ∧ B - A = k • !₂[1, 1, 0] := by
  obtain ⟨a, rfl⟩ := exists_eq_of_mem_ℓ₁ hA
  obtain ⟨b, rfl⟩ := exists_eq_of_mem_ℓ₁ hB
  refine ⟨b - a, fun h ↦ hAB ?_, ?_⟩
  · rw [sub_eq_zero.1 h]
  · ext i
    fin_cases i <;> simp

/-- ℓ₂ 上の異なる2点 C, D について，CD→ は方向ベクトル (2, 1, 1) の 0 でない定数倍。 -/
theorem exists_smul_of_mem_ℓ₂ {C D : Space} (hC : C ∈ ℓ₂) (hD : D ∈ ℓ₂) (hCD : C ≠ D) :
    ∃ l : ℝ, l ≠ 0 ∧ D - C = l • !₂[2, 1, 1] := by
  obtain ⟨c, rfl⟩ := exists_eq_of_mem_ℓ₂ hC
  obtain ⟨d, rfl⟩ := exists_eq_of_mem_ℓ₂ hD
  refine ⟨d - c, fun h ↦ hCD ?_, ?_⟩
  · rw [sub_eq_zero.1 h]
  · ext i
    fin_cases i <;> simp
    ring

/-- 方向ベクトル (1, 1, 0)，(2, 1, 1) のなす角は π/6（cos θ = 3/(√2 · √6) = √3/2）。 -/
theorem angle_dir : InnerProductGeometry.angle (!₂[1, 1, 0] : Space) !₂[2, 1, 1] = π / 6 := by
  have hi : inner ℝ (!₂[1, 1, 0] : Space) !₂[2, 1, 1] = 3 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  have h₁ : ‖(!₂[1, 1, 0] : Space)‖ = √2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
    norm_num
  have h₂ : ‖(!₂[2, 1, 1] : Space)‖ = √6 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
    norm_num
  apply injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨by positivity, by linarith [pi_pos]⟩
  rw [InnerProductGeometry.cos_angle, hi, h₁, h₂, cos_pi_div_six, ← sqrt_mul (by norm_num),
    show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num, sqrt_mul (by positivity),
    sqrt_sq (by norm_num)]
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  field_simp
  linarith

/-- 2直線のなす角は方向ベクトルのとり方（0 でない定数倍）によらない。 -/
theorem lineAngle_smul_smul (u v : Space) {k l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0) :
    lineAngle (k • u) (l • v) = lineAngle u v := by
  unfold lineAngle
  rcases lt_or_gt_of_ne hk with hk | hk <;> rcases lt_or_gt_of_ne hl with hl | hl
  · rw [InnerProductGeometry.angle_smul_left_of_neg _ _ hk,
      InnerProductGeometry.angle_smul_right_of_neg _ _ hl, InnerProductGeometry.angle_neg_neg]
  · rw [InnerProductGeometry.angle_smul_left_of_neg _ _ hk,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hl, InnerProductGeometry.angle_neg_left,
      sub_sub_cancel, min_comm]
  · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hk,
      InnerProductGeometry.angle_smul_right_of_neg _ _ hl, InnerProductGeometry.angle_neg_right,
      sub_sub_cancel, min_comm]
  · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hk,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hl]

/-- (3) ℓ₁ と ℓ₂ の交点は (0, 0, 1) で，なす角 θ は π/6（ℓ₁ 上の異なる2点 A, B と ℓ₂ 上の
異なる2点 C, D をどうとっても，方向ベクトル AB→，CD→ の定める角が π/6）。 -/
theorem part3 :
    ℓ₁ ∩ ℓ₂ = {!₂[0, 0, 1]} ∧
      ∀ A ∈ ℓ₁, ∀ B ∈ ℓ₁, A ≠ B → ∀ C ∈ ℓ₂, ∀ D ∈ ℓ₂, C ≠ D →
        lineAngle (B - A) (D - C) = π / 6 := by
  refine ⟨inter_eq, fun A hA B hB hAB C hC D hD hCD ↦ ?_⟩
  obtain ⟨k, hk, h₁⟩ := exists_smul_of_mem_ℓ₁ hA hB hAB
  obtain ⟨l, hl, h₂⟩ := exists_smul_of_mem_ℓ₂ hC hD hCD
  -- 方向ベクトル (1, 1, 0)，(2, 1, 1) のなす角 π/6 は π/2 以下なので，2直線のなす角に等しい
  rw [h₁, h₂, lineAngle_smul_smul _ _ hk hl, lineAngle, angle_dir]
  exact min_eq_left (by linarith [pi_pos])

/-! ### 別解 -/

namespace Alt.InclusionExclusion

/-- 別解（包除原理）：24ⁿ = 2³ⁿ · 3ⁿ の正の約数は，0 ≤ a ≤ 3n，0 ≤ b ≤ n を用いて 2ᵃ · 3ᵇ と
表されるもの。 -/
theorem divisors_eq (n : ℕ) :
    (24 ^ n).divisors =
      (Finset.range (3 * n + 1) ×ˢ Finset.range (n + 1)).image
        (fun p ↦ 2 ^ p.1 * 3 ^ p.2) := by
  ext d
  rw [pow_eq, Nat.divisors_mul, Finset.mem_mul]
  simp only [Nat.mem_divisors_prime_pow Nat.prime_two, Nat.mem_divisors_prime_pow Nat.prime_three,
    Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, b, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ⟨a, by omega, rfl⟩, _, ⟨b, by omega, rfl⟩, rfl⟩

/-- 別解（包除原理）：素因数分解の一意性より，2ᵃ · 3ᵇ = 2ᶜ · 3ᵈ ならば (a, b) = (c, d)。 -/
theorem injective_pow_mul_pow : Function.Injective (fun p : ℕ × ℕ ↦ 2 ^ p.1 * 3 ^ p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only at h
  have h2 : a = c := by
    simpa [Nat.factorization_mul, Nat.prime_two, Nat.prime_three] using
      congrArg (fun m ↦ m.factorization 2) h
  have h3 : b = d := by
    simpa [Nat.factorization_mul, Nat.prime_two, Nat.prime_three] using
      congrArg (fun m ↦ m.factorization 3) h
  rw [h2, h3]

/-- 別解（包除原理）：2ᵃ · 3ᵇ が 24 = 2³ · 3 の倍数であるのは a ≥ 3 かつ b ≥ 1 のとき。 -/
theorem dvd_iff (a b : ℕ) : 24 ∣ 2 ^ a * 3 ^ b ↔ 3 ≤ a ∧ 1 ≤ b := by
  constructor
  · intro h
    have h8 : 2 ^ 3 ∣ 2 ^ a :=
      (Nat.Coprime.dvd_mul_right (Nat.Coprime.pow _ _ (by norm_num))).1
        (Dvd.dvd.trans (by norm_num) h)
    have h3 : 3 ∣ 3 ^ b :=
      (Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_right _ (by norm_num))).1
        (Dvd.dvd.trans (by norm_num) h)
    refine ⟨(Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h8, ?_⟩
    by_contra hb
    obtain rfl : b = 0 := by omega
    norm_num at h3
  · rintro ⟨ha, hb⟩
    have h : 2 ^ 3 * 3 ∣ 2 ^ a * 3 ^ b :=
      mul_dvd_mul (pow_dvd_pow 2 ha) (dvd_pow_self 3 (by omega))
    exact h

/-- 別解（包除原理）：0 ≤ a ≤ 3n，0 ≤ b ≤ n のうち a < 3 または b < 1 を満たす (a, b) は，
a < 3 のものが 3(n + 1) 個，b < 1 のものが 3n + 1 個，両方を満たすものが 3 個だから，
3(n + 1) + (3n + 1) - 3 = 6n + 1 個。 -/
theorem card_filter (n : ℕ) (hn : 0 < n) :
    ((Finset.range (3 * n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun p ↦ p.1 < 3 ∨ p.2 < 1)).card = 6 * n + 1 := by
  have hU : (Finset.range (3 * n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun p ↦ p.1 < 3 ∨ p.2 < 1) =
      Finset.range 3 ×ˢ Finset.range (n + 1) ∪ Finset.range (3 * n + 1) ×ˢ Finset.range 1 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union]
    omega
  have hI : Finset.range 3 ×ˢ Finset.range (n + 1) ∩ Finset.range (3 * n + 1) ×ˢ Finset.range 1 =
      Finset.range 3 ×ˢ Finset.range 1 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_range]
    omega
  have h := Finset.card_union_add_card_inter (Finset.range 3 ×ˢ Finset.range (n + 1))
    (Finset.range (3 * n + 1) ×ˢ Finset.range 1)
  rw [hI] at h
  simp only [Finset.card_product, Finset.card_range] at h
  rw [hU]
  omega

/-- (1) 別解（包除原理）：n が正の整数のとき，24ⁿ の正の約数のうち 24 の倍数でないものは
6n + 1 個。 -/
theorem part1 (n : ℕ) (hn : 0 < n) :
    ((24 ^ n).divisors.filter (fun d ↦ ¬ 24 ∣ d)).card = 6 * n + 1 := by
  rw [divisors_eq, Finset.filter_image, Finset.card_image_of_injective _ injective_pow_mul_pow,
    ← card_filter n hn]
  congr 1
  apply Finset.filter_congr
  rintro ⟨a, b⟩ -
  simp only [dvd_iff]
  omega

end Alt.InclusionExclusion

namespace Alt.Derivative

/-- 別解（微分）：f'(x) = 2 cos x - sin x。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (2 * cos x - sin x) x := by
  have h := ((hasDerivAt_sin x).const_mul 2).add (hasDerivAt_cos x)
  rw [← sub_eq_add_neg] at h
  exact h

/-- 別解（微分）：tan x₀ = 2 となる x₀（0 < x₀ < π/2）で f(x₀) = √5。 -/
theorem f_arctan_two : f (arctan 2) = √5 := by
  have h5 : √(1 + (2 : ℝ) ^ 2) = √5 := by norm_num
  have h := sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rw [f, sin_arctan, cos_arctan, h5]
  field_simp
  linarith

/-- 別解（微分）：0 ≤ x ≤ x₀ のとき tan x ≤ 2 だから f'(x) = 2 cos x - sin x ≥ 0。 -/
theorem deriv_nonneg {x : ℝ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ arctan 2) : 0 ≤ 2 * cos x - sin x := by
  have hlt := arctan_lt_pi_div_two 2
  have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have htan : tan x ≤ 2 := by
    have := strictMonoOn_tan.monotoneOn ⟨by linarith [pi_pos], by linarith⟩
      ⟨neg_pi_div_two_lt_arctan 2, hlt⟩ hx₂
    rwa [tan_arctan] at this
  rw [← tan_mul_cos hcos.ne']
  nlinarith

/-- 別解（微分）：x₀ ≤ x < π/2 のとき tan x ≥ 2 だから f'(x) = 2 cos x - sin x ≤ 0。 -/
theorem deriv_nonpos {x : ℝ} (hx₁ : arctan 2 ≤ x) (hx₂ : x < π / 2) :
    2 * cos x - sin x ≤ 0 := by
  have hgt := neg_pi_div_two_lt_arctan 2
  have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx₂⟩
  have htan : 2 ≤ tan x := by
    have := strictMonoOn_tan.monotoneOn ⟨hgt, arctan_lt_pi_div_two 2⟩
      ⟨by linarith, hx₂⟩ hx₁
    rwa [tan_arctan] at this
  rw [← tan_mul_cos hcos.ne']
  nlinarith

/-- 別解（微分）：f は 0 ≤ x ≤ x₀ で増加。 -/
theorem monotoneOn_f : MonotoneOn f (Set.Icc 0 (arctan 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ ↦ (hasDerivAt_f x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_f x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
  rw [interior_Icc] at hx
  rw [(hasDerivAt_f x).deriv]
  exact deriv_nonneg hx.1.le hx.2.le

/-- 別解（微分）：f は x₀ ≤ x ≤ π/2 で減少。 -/
theorem antitoneOn_f : AntitoneOn f (Set.Icc (arctan 2) (π / 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ ↦ (hasDerivAt_f x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_f x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
  rw [interior_Icc] at hx
  rw [(hasDerivAt_f x).deriv]
  exact deriv_nonpos hx.1.le hx.2

/-- (2) 別解（微分）：0 ≤ x ≤ π/2 における f の最小値は 1，最大値は √5。 -/
theorem part2 :
    IsLeast (f '' Set.Icc 0 (π / 2)) 1 ∧ IsGreatest (f '' Set.Icc 0 (π / 2)) √5 := by
  have h₀ : 0 ≤ arctan 2 := arctan_nonneg.2 (by norm_num)
  have h₁ : arctan 2 ≤ π / 2 := (arctan_lt_pi_div_two 2).le
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f (π / 2) = 2 := by simp [f]
  constructor
  · -- 増減表より，最小値は f(0) = 1 と f(π/2) = 2 の小さいほう
    refine ⟨⟨0, ⟨le_rfl, by positivity⟩, hf0⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x (arctan 2) with h | h
    · rw [← hf0]
      exact monotoneOn_f ⟨le_rfl, h₀⟩ ⟨hx.1, h⟩ hx.1
    · have := antitoneOn_f ⟨h, hx.2⟩ ⟨h₁, le_rfl⟩ hx.2
      linarith
  · -- 増減表より，最大値は極大値 f(x₀) = √5
    refine ⟨⟨arctan 2, ⟨h₀, h₁⟩, f_arctan_two⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← f_arctan_two]
    rcases le_total x (arctan 2) with h | h
    · exact monotoneOn_f ⟨hx.1, h⟩ ⟨h₀, le_rfl⟩ h
    · exact antitoneOn_f ⟨le_rfl, h₁⟩ ⟨h, hx.2⟩ h

end Alt.Derivative

namespace Alt.CauchySchwarz

/-- 別解（コーシー・シュワルツの不等式）：(2 sin x + cos x)² ≤ (2² + 1²)(sin²x + cos²x) = 5
だから f(x) ≤ √5。 -/
theorem f_le (x : ℝ) : f x ≤ √5 := by
  refine (le_abs_self _).trans (abs_le_sqrt ?_)
  unfold f
  nlinarith [sq_nonneg (sin x - 2 * cos x), sin_sq_add_cos_sq x]

/-- 別解（コーシー・シュワルツの不等式）：0 ≤ x ≤ π/2 のとき 0 ≤ sin x ≤ 1，0 ≤ cos x ≤ 1 だから
f(x) ≥ sin x + cos x ≥ sin²x + cos²x = 1。 -/
theorem one_le_f {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) : 1 ≤ f x := by
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩
  unfold f
  nlinarith [sin_sq_add_cos_sq x, sin_le_one x, cos_le_one x]

/-- (2) 別解（コーシー・シュワルツの不等式）：0 ≤ x ≤ π/2 における f の最小値は 1，
最大値は √5。 -/
theorem part2 :
    IsLeast (f '' Set.Icc 0 (π / 2)) 1 ∧ IsGreatest (f '' Set.Icc 0 (π / 2)) √5 := by
  constructor
  · -- 等号は x = 0 で成り立つ
    refine ⟨⟨0, ⟨le_rfl, by positivity⟩, by simp [f]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact one_le_f hx
  · -- 等号は sin x : cos x = 2 : 1，すなわち tan x = 2 となる x で成り立つ
    refine ⟨⟨arctan 2, ⟨arctan_nonneg.2 (by norm_num), (arctan_lt_pi_div_two 2).le⟩,
      Alt.Derivative.f_arctan_two⟩, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact f_le x

end Alt.CauchySchwarz

end NyushiMath.Chiba.Y2026.General.Problem04
