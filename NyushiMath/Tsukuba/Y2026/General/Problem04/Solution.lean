module

public import Mathlib

/-!
# 筑波大学 2026年度入試 文理共通 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem04

open Complex

/-- 円 C：複素数平面の原点 O を中心とする半径 1 の円。 -/
def C : Set ℂ := {z | ‖z‖ = 1}

/-- (2) の式 |1/w + 1/w² + 1/w³|（w は C 上を動く）。 -/
noncomputable def f (w : ℂ) : ℝ := ‖1 / w + 1 / w ^ 2 + 1 / w ^ 3‖

/-- (2) の対象：w が C 上を動くとき |1/w + 1/w² + 1/w³| の最大値を与える w 全体。 -/
def fMaximizers : Set ℂ := {w | w ∈ C ∧ IsGreatest (f '' C) (f w)}

/-- (2) の対象：w が C 上を動くとき |1/w + 1/w² + 1/w³| の最小値を与える w 全体。 -/
def fMinimizers : Set ℂ := {w | w ∈ C ∧ IsLeast (f '' C) (f w)}

/-- (3) の式 |1 + 1/z⁵ + 1/z¹⁰|（z は C 上を動く）。 -/
noncomputable def g (z : ℂ) : ℝ := ‖1 + 1 / z ^ 5 + 1 / z ^ 10‖

/-- (3) の対象：z が C 上を動くとき |1 + 1/z⁵ + 1/z¹⁰| を最小にする z 全体。 -/
def gMinimizers : Set ℂ := {z | z ∈ C ∧ IsLeast (g '' C) (g z)}

/-- C 上の点 z は，実数 θ を用いて z = cos θ + i sin θ と表される。 -/
theorem exists_eq_cos_add_I_mul_sin {z : ℂ} (h : z ∈ C) :
    ∃ θ : ℝ, z = Real.cos θ + I * Real.sin θ := by
  refine ⟨arg z, ?_⟩
  have h1 : ‖z‖ = 1 := h
  conv_lhs => rw [← norm_mul_cos_add_sin_mul_I z]
  rw [h1, ofReal_cos, ofReal_sin]
  push_cast
  ring

/-- z = cos θ + i sin θ ならば z は C 上にある。 -/
theorem mem_C_of_eq {z : ℂ} {θ : ℝ} (hz : z = Real.cos θ + I * Real.sin θ) : z ∈ C := by
  change ‖z‖ = 1
  rw [hz, ofReal_cos, ofReal_sin, mul_comm I, ← exp_mul_I]
  exact norm_exp_ofReal_mul_I θ

open ComplexConjugate in
/-- z が C 上にあるとき，|z|² = z z̄ = 1 より 1/z = z̄。 -/
theorem one_div_eq_conj {z : ℂ} (h : z ∈ C) : 1 / z = conj z := by
  have h1 : ‖z‖ = 1 := h
  have hz : z ≠ 0 := by rintro rfl; simp at h1
  have : z * conj z = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, h1]; simp
  field_simp
  exact this.symm

open ComplexConjugate in
/-- (1) の式①：C 上の点 z₁，z₂，z₃ に対し，|1/z₁ + 1/z₂ + 1/z₃|² = (1/z₁ + 1/z₂ + 1/z₃)(z₁ + z₂ + z₃)
= 3 + z₁/z₂ + z₂/z₁ + z₂/z₃ + z₃/z₂ + z₃/z₁ + z₁/z₃。 -/
theorem sq_norm_eq {z₁ z₂ z₃ : ℂ} (h₁ : z₁ ∈ C) (h₂ : z₂ ∈ C) (h₃ : z₃ ∈ C) :
    ((‖1 / z₁ + 1 / z₂ + 1 / z₃‖ ^ 2 : ℝ) : ℂ) =
      3 + (z₁ / z₂ + z₂ / z₁) + (z₂ / z₃ + z₃ / z₂) + (z₃ / z₁ + z₁ / z₃) := by
  have hz : ∀ {z : ℂ}, z ∈ C → z ≠ 0 := by
    intro z h; rintro rfl; simp [C] at h
  rw [← normSq_eq_norm_sq, ← mul_conj, map_add, map_add, one_div_eq_conj h₁, one_div_eq_conj h₂,
    one_div_eq_conj h₃, conj_conj, conj_conj, conj_conj, ← one_div_eq_conj h₁,
    ← one_div_eq_conj h₂, ← one_div_eq_conj h₃]
  field_simp [hz h₁, hz h₂, hz h₃]
  ring

open ComplexConjugate in
/-- z_i = cos θ_i + i sin θ_i，z_j = cos θ_j + i sin θ_j ならば
z_i/z_j + z_j/z_i = 2 cos(θ_i - θ_j)。 -/
theorem div_add_div_eq_two_cos {zi zj : ℂ} {θi θj : ℝ}
    (hzi : zi = Real.cos θi + I * Real.sin θi) (hzj : zj = Real.cos θj + I * Real.sin θj) :
    zi / zj + zj / zi = 2 * Real.cos (θi - θj) := by
  rw [div_eq_mul_one_div zi, div_eq_mul_one_div zj, one_div_eq_conj (mem_C_of_eq hzi),
    one_div_eq_conj (mem_C_of_eq hzj), hzi, hzj, Real.cos_sub]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- (1) C 上の点 z₁，z₂，z₃ を z_n = cos θ_n + i sin θ_n とおくと，
|1/z₁ + 1/z₂ + 1/z₃|² = 3 + 2{cos(θ₁ - θ₂) + cos(θ₂ - θ₃) + cos(θ₃ - θ₁)}。 -/
theorem part1 (z₁ z₂ z₃ : ℂ) (h₁ : z₁ ∈ C) (h₂ : z₂ ∈ C) (h₃ : z₃ ∈ C) (θ₁ θ₂ θ₃ : ℝ)
    (hz₁ : z₁ = Real.cos θ₁ + I * Real.sin θ₁) (hz₂ : z₂ = Real.cos θ₂ + I * Real.sin θ₂)
    (hz₃ : z₃ = Real.cos θ₃ + I * Real.sin θ₃) :
    ‖1 / z₁ + 1 / z₂ + 1 / z₃‖ ^ 2 =
      3 + 2 * (Real.cos (θ₁ - θ₂) + Real.cos (θ₂ - θ₃) + Real.cos (θ₃ - θ₁)) := by
  have key := sq_norm_eq h₁ h₂ h₃
  rw [div_add_div_eq_two_cos hz₁ hz₂, div_add_div_eq_two_cos hz₂ hz₃,
    div_add_div_eq_two_cos hz₃ hz₁] at key
  have : ((‖1 / z₁ + 1 / z₂ + 1 / z₃‖ ^ 2 : ℝ) : ℂ) =
      ((3 + 2 * (Real.cos (θ₁ - θ₂) + Real.cos (θ₂ - θ₃) + Real.cos (θ₃ - θ₁)) : ℝ) : ℂ) := by
    rw [key]; push_cast; ring
  exact_mod_cast this

/-- ド・モアブルの定理：z = cos θ + i sin θ ならば zⁿ = cos nθ + i sin nθ。 -/
theorem pow_eq_cos_add_I_mul_sin {z : ℂ} {θ : ℝ} (hz : z = Real.cos θ + I * Real.sin θ)
    (n : ℕ) : z ^ n = Real.cos (n * θ) + I * Real.sin (n * θ) := by
  have := cos_add_sin_mul_I_pow n (θ : ℂ)
  rw [hz]
  push_cast
  rw [mul_comm I, mul_comm I, this]

/-- x ≥ 0，x² = y² ならば x = |y|。 -/
theorem eq_abs_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 = y ^ 2) : x = |y| := by
  rw [← abs_of_nonneg hx]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h

/-- w = cos θ + i sin θ のとき，(1) で θ₁ = θ，θ₂ = 2θ，θ₃ = 3θ とすると
|1/w + 1/w² + 1/w³|² = (2cos θ + 1)²，よって |1/w + 1/w² + 1/w³| = |2cos θ + 1|。 -/
theorem f_eq_abs {w : ℂ} {θ : ℝ} (hw : w = Real.cos θ + I * Real.sin θ) :
    f w = |2 * Real.cos θ + 1| := by
  have h₂ := pow_eq_cos_add_I_mul_sin hw 2
  have h₃ := pow_eq_cos_add_I_mul_sin hw 3
  have := part1 w (w ^ 2) (w ^ 3) (mem_C_of_eq hw) (mem_C_of_eq h₂) (mem_C_of_eq h₃) θ (2 * θ)
    (3 * θ) hw (by exact_mod_cast h₂) (by exact_mod_cast h₃)
  refine eq_abs_of_sq_eq (norm_nonneg _) ?_
  rw [f, this, show θ - 2 * θ = -θ by ring, show 2 * θ - 3 * θ = -θ by ring,
    show 3 * θ - θ = 2 * θ by ring, Real.cos_neg, Real.cos_two_mul]
  ring

/-- -1 ≤ cos θ ≤ 1 より，w が C 上にあるとき |1/w + 1/w² + 1/w³| ≤ 3。 -/
theorem f_le_three {w : ℂ} (hw : w ∈ C) : f w ≤ 3 := by
  obtain ⟨θ, hθ⟩ := exists_eq_cos_add_I_mul_sin hw
  rw [f_eq_abs hθ, abs_le]
  constructor <;> linarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]

/-- w = 1（θ = 0）のとき |1/w + 1/w² + 1/w³| = 3。 -/
theorem f_one : f 1 = 3 := by
  rw [f_eq_abs (θ := 0) (by simp)]
  norm_num

/-- |1/w + 1/w² + 1/w³| = 3 となるのは cos θ = 1 のときで，このとき w = 1。 -/
theorem eq_one_of_f_eq_three {w : ℂ} (hw : w ∈ C) (h : f w = 3) : w = 1 := by
  obtain ⟨θ, hθ⟩ := exists_eq_cos_add_I_mul_sin hw
  rw [f_eq_abs hθ] at h
  have hc : Real.cos θ = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).1 h with h | h
    · linarith
    · linarith [Real.neg_one_le_cos θ]
  have hs : Real.sin θ = 0 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [hc] at this
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).1 (by linarith)
  rw [hθ, hc, hs]
  simp

open scoped Real

/-- cos(2π/3) = -1/2。 -/
theorem cos_two_pi_div_three : Real.cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

/-- sin(2π/3) = √3/2。 -/
theorem sin_two_pi_div_three : Real.sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- |1/w + 1/w² + 1/w³| = 0 となるのは cos θ = -1/2 のときで，このとき w = (-1 ± √3 i)/2。 -/
theorem eq_of_f_eq_zero {w : ℂ} (hw : w ∈ C) (h : f w = 0) :
    w = (-1 + √3 * I) / 2 ∨ w = (-1 - √3 * I) / 2 := by
  obtain ⟨θ, hθ⟩ := exists_eq_cos_add_I_mul_sin hw
  rw [f_eq_abs hθ, abs_eq_zero] at h
  have hc : Real.cos θ = -1 / 2 := by linarith
  have hs : Real.sin θ ^ 2 = (√3 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with hs | hs
  · left
    rw [hθ, hc, hs]
    push_cast
    ring
  · right
    rw [hθ, hc, hs]
    push_cast
    ring

/-- w = (-1 + √3 i)/2 = cos(2π/3) + i sin(2π/3) は C 上にあり，|1/w + 1/w² + 1/w³| = 0。 -/
theorem f_eq_zero_plus : (-1 + √3 * I) / 2 ∈ C ∧ f ((-1 + √3 * I) / 2) = 0 := by
  have h : (-1 + √3 * I) / 2 = Real.cos (2 * π / 3) + I * Real.sin (2 * π / 3) := by
    rw [cos_two_pi_div_three, sin_two_pi_div_three]
    push_cast
    ring
  refine ⟨mem_C_of_eq h, ?_⟩
  rw [f_eq_abs h, cos_two_pi_div_three]
  norm_num

/-- w = (-1 - √3 i)/2 = cos(-2π/3) + i sin(-2π/3) は C 上にあり，|1/w + 1/w² + 1/w³| = 0。 -/
theorem f_eq_zero_minus : (-1 - √3 * I) / 2 ∈ C ∧ f ((-1 - √3 * I) / 2) = 0 := by
  have h : (-1 - √3 * I) / 2 = Real.cos (-(2 * π / 3)) + I * Real.sin (-(2 * π / 3)) := by
    rw [Real.cos_neg, Real.sin_neg, cos_two_pi_div_three, sin_two_pi_div_three]
    push_cast
    ring
  refine ⟨mem_C_of_eq h, ?_⟩
  rw [f_eq_abs h, Real.cos_neg, cos_two_pi_div_three]
  norm_num

/-- w が C 上を動くとき，|1/w + 1/w² + 1/w³| の最大値は 3。 -/
theorem isGreatest_f : IsGreatest (f '' C) 3 :=
  ⟨⟨1, by simp [C], f_one⟩, by rintro _ ⟨w, hw, rfl⟩; exact f_le_three hw⟩

/-- w が C 上を動くとき，|1/w + 1/w² + 1/w³| の最小値は 0。 -/
theorem isLeast_f : IsLeast (f '' C) 0 :=
  ⟨⟨_, f_eq_zero_plus.1, f_eq_zero_plus.2⟩, by rintro _ ⟨w, -, rfl⟩; exact norm_nonneg _⟩

/-- (2) w が C 上を動くとき，|1/w + 1/w² + 1/w³| の最大値は 3 で，それを与える w は 1。
最小値は 0 で，それを与える w は (-1 ± √3 i)/2。 -/
theorem part2 :
    IsGreatest (f '' C) 3 ∧ fMaximizers = {1} ∧
      IsLeast (f '' C) 0 ∧ fMinimizers = {(-1 + √3 * I) / 2, (-1 - √3 * I) / 2} := by
  refine ⟨isGreatest_f, ?_, isLeast_f, ?_⟩
  · ext w
    constructor
    · rintro ⟨hw, hg⟩
      exact eq_one_of_f_eq_three hw (hg.unique isGreatest_f)
    · rintro rfl
      exact ⟨by simp [C], f_one ▸ isGreatest_f⟩
  · ext w
    constructor
    · rintro ⟨hw, hl⟩
      exact eq_of_f_eq_zero hw (hl.unique isLeast_f)
    · rintro (rfl | rfl)
      · exact ⟨f_eq_zero_plus.1, f_eq_zero_plus.2 ▸ isLeast_f⟩
      · exact ⟨f_eq_zero_minus.1, f_eq_zero_minus.2 ▸ isLeast_f⟩

/-- z = cos α + i sin α のとき，(1) で θ₁ = 0，θ₂ = 5α，θ₃ = 10α とすると
|1 + 1/z⁵ + 1/z¹⁰|² = (2cos 5α + 1)²，よって |1 + 1/z⁵ + 1/z¹⁰| = |2cos 5α + 1|。 -/
theorem g_eq_abs {z : ℂ} {α : ℝ} (hz : z = Real.cos α + I * Real.sin α) :
    g z = |2 * Real.cos (5 * α) + 1| := by
  have h₀ : (1 : ℂ) = Real.cos 0 + I * Real.sin 0 := by simp
  have h₅ := pow_eq_cos_add_I_mul_sin hz 5
  have h₁₀ := pow_eq_cos_add_I_mul_sin hz 10
  have := part1 1 (z ^ 5) (z ^ 10) (mem_C_of_eq h₀) (mem_C_of_eq h₅) (mem_C_of_eq h₁₀) 0
    (5 * α) (10 * α) h₀ (by exact_mod_cast h₅) (by exact_mod_cast h₁₀)
  refine eq_abs_of_sq_eq (norm_nonneg _) ?_
  rw [div_one] at this
  rw [g, this, show (0 : ℝ) - 5 * α = -(5 * α) by ring,
    show 5 * α - 10 * α = -(5 * α) by ring, show 10 * α - 0 = 2 * (5 * α) by ring, Real.cos_neg,
    Real.cos_two_mul]
  ring

/-- z が C 上を動くとき，|1 + 1/z⁵ + 1/z¹⁰| の最小値は 0（z = cos(2π/15) + i sin(2π/15) でとる）。 -/
theorem isLeast_g : IsLeast (g '' C) 0 := by
  refine ⟨⟨Real.cos (2 * π / 15) + I * Real.sin (2 * π / 15), mem_C_of_eq rfl, ?_⟩,
    by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _⟩
  rw [g_eq_abs rfl, show 5 * (2 * π / 15) = 2 * π / 3 by ring, cos_two_pi_div_three]
  norm_num

/-- z が C 上を動くとき，|1 + 1/z⁵ + 1/z¹⁰| は最小値をもつ。 -/
theorem exists_isLeast_g : ∃ m, IsLeast (g '' C) m := by
  exact ⟨0, isLeast_g⟩

/-- |1 + 1/z⁵ + 1/z¹⁰| を最小にする z は，C 上で |1 + 1/z⁵ + 1/z¹⁰| = 0 となる z。 -/
theorem gMinimizers_eq : gMinimizers = {z | z ∈ C ∧ g z = 0} := by
  ext z
  constructor
  · rintro ⟨hz, hl⟩
    exact ⟨hz, hl.unique isLeast_g⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, h ▸ isLeast_g⟩

/-- C 上の点 z は，0 ≤ α < 2π を満たす α を用いて z = cos α + i sin α と表される。 -/
theorem exists_mem_Ico_eq {z : ℂ} (h : z ∈ C) :
    ∃ α ∈ Set.Ico 0 (2 * π), z = Real.cos α + I * Real.sin α := by
  obtain ⟨θ, hθ⟩ := exists_eq_cos_add_I_mul_sin h
  refine ⟨toIcoMod Real.two_pi_pos 0 θ, ?_, ?_⟩
  · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ
  · have : toIcoMod Real.two_pi_pos 0 θ =
        θ + ((-toIcoDiv Real.two_pi_pos 0 θ : ℤ) : ℝ) * (2 * π) := by
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      ring
    rw [hθ, this, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- 0 ≤ α < 2π のとき，cos 5α = -1/2 となるのは，整数 k = 0, 1, 2, 3, 4 を用いて
5α = 2kπ + 2π/3 または 5α = 2kπ + 4π/3 と書けるとき。 -/
theorem cos_five_mul_eq_iff {α : ℝ} (hα : α ∈ Set.Ico 0 (2 * π)) :
    Real.cos (5 * α) = -1 / 2 ↔
      (∃ k : ℤ, k ∈ Set.Icc 0 4 ∧ α = (2 * k * π + 2 * π / 3) / 5) ∨
        ∃ k : ℤ, k ∈ Set.Icc 0 4 ∧ α = (2 * k * π + 4 * π / 3) / 5 := by
  obtain ⟨h0, h1⟩ := hα
  have hπ := Real.pi_pos
  rw [← cos_two_pi_div_three, eq_comm, Real.cos_eq_cos_iff]
  constructor
  · rintro ⟨k, hk | hk⟩
    · left
      refine ⟨k, ⟨?_, ?_⟩, by linarith⟩
      · have : (-1 : ℝ) < k := by nlinarith
        have : (-1 : ℤ) < k := by exact_mod_cast this
        omega
      · have : (k : ℝ) < 5 := by nlinarith
        have : k < (5 : ℤ) := by exact_mod_cast this
        omega
    · right
      refine ⟨k - 1, ⟨?_, ?_⟩, by push_cast; linarith⟩
      · have : (0 : ℝ) < k := by nlinarith
        have : (0 : ℤ) < k := by exact_mod_cast this
        omega
      · have : (k : ℝ) < 6 := by nlinarith
        have : k < (6 : ℤ) := by exact_mod_cast this
        omega
  · rintro (⟨k, -, rfl⟩ | ⟨k, -, rfl⟩)
    · exact ⟨k, Or.inl (by ring)⟩
    · exact ⟨k + 1, Or.inr (by push_cast; ring)⟩

/-- 0 ≤ α < 2π で cos 5α = -1/2 を満たす α は 5 + 5 = 10 個。 -/
theorem encard_angles :
    {α : ℝ | α ∈ Set.Ico 0 (2 * π) ∧ Real.cos (5 * α) = -1 / 2}.encard = 10 := by
  have hπ := Real.pi_pos
  have hS : {α : ℝ | α ∈ Set.Ico 0 (2 * π) ∧ Real.cos (5 * α) = -1 / 2} =
      (fun k : ℤ ↦ (2 * k * π + 2 * π / 3) / 5) '' Set.Icc 0 4 ∪
        (fun k : ℤ ↦ (2 * k * π + 4 * π / 3) / 5) '' Set.Icc 0 4 := by
    ext α
    constructor
    · rintro ⟨hα, h⟩
      rcases (cos_five_mul_eq_iff hα).1 h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr ⟨k, hk, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      all_goals
        have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk.1
        have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk.2
      · have hα : (2 * k * π + 2 * π / 3) / 5 ∈ Set.Ico 0 (2 * π) :=
          ⟨by positivity, by nlinarith⟩
        exact ⟨hα, (cos_five_mul_eq_iff hα).2 (Or.inl ⟨k, hk, rfl⟩)⟩
      · have hα : (2 * k * π + 4 * π / 3) / 5 ∈ Set.Ico 0 (2 * π) :=
          ⟨by positivity, by nlinarith⟩
        exact ⟨hα, (cos_five_mul_eq_iff hα).2 (Or.inr ⟨k, hk, rfl⟩)⟩
  have hinj : ∀ c : ℝ, Set.InjOn (fun k : ℤ ↦ (2 * k * π + c) / 5) (Set.Icc 0 4) := by
    intro c k _ m _ h
    have : ((k : ℝ) - m) * (2 * π) = 0 := by simp only at h; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exact absurd h (by positivity)
  have hdisj : Disjoint ((fun k : ℤ ↦ (2 * k * π + 2 * π / 3) / 5) '' Set.Icc 0 4)
      ((fun k : ℤ ↦ (2 * k * π + 4 * π / 3) / 5) '' Set.Icc 0 4) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, -, rfl⟩ ⟨m, -, h⟩
    have : ((6 * m - 6 * k + 2 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
    rcases mul_eq_zero.1 this with h | h
    · have : 6 * m - 6 * k + 2 = 0 := by exact_mod_cast h
      omega
    · exact absurd h hπ.ne'
  have h5 : (Set.Icc (0 : ℤ) 4).encard = 5 := by
    rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard]
    rfl
  rw [hS, Set.encard_union_eq hdisj, (hinj _).encard_image, (hinj _).encard_image, h5]
  rfl

/-- 0 ≤ α < 2π の範囲で，α と z = cos α + i sin α は一対一に対応する。 -/
theorem injOn_cos_add_I_mul_sin :
    Set.InjOn (fun α : ℝ ↦ (Real.cos α : ℂ) + I * Real.sin α) (Set.Ico 0 (2 * π)) := by
  intro a ha b hb h
  have he : ∀ x : ℝ, (Real.cos x : ℂ) + I * Real.sin x = exp (x * I) := by
    intro x
    rw [exp_mul_I, ofReal_cos, ofReal_sin]
    ring
  simp only [he] at h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have hab : a = b + n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  have hπ := Real.pi_pos
  have h1 : (n : ℝ) < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have h2 : (-1 : ℝ) < n := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have : n = 0 := by
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  rw [hab, this]
  simp

/-- (3) z が C 上を動くとき，|1 + 1/z⁵ + 1/z¹⁰| を最小にする z の個数は 10。 -/
theorem part3 : gMinimizers.encard = 10 := by
  have hS : gMinimizers = (fun α : ℝ ↦ (Real.cos α : ℂ) + I * Real.sin α) ''
      {α : ℝ | α ∈ Set.Ico 0 (2 * π) ∧ Real.cos (5 * α) = -1 / 2} := by
    rw [gMinimizers_eq]
    ext z
    constructor
    · rintro ⟨hz, h⟩
      obtain ⟨α, hα, rfl⟩ := exists_mem_Ico_eq hz
      rw [g_eq_abs rfl, abs_eq_zero] at h
      exact ⟨α, ⟨hα, by linarith⟩, rfl⟩
    · rintro ⟨α, ⟨-, h⟩, rfl⟩
      refine ⟨mem_C_of_eq rfl, ?_⟩
      rw [g_eq_abs rfl, h]
      norm_num
  rw [hS, (injOn_cos_add_I_mul_sin.mono (Set.sep_subset _ _)).encard_image, encard_angles]

namespace Alt.ReIm

/-- (1) 別解（実部と虚部）：C 上の点 z₁，z₂，z₃ を z_n = cos θ_n + i sin θ_n とおくと，
|1/z₁ + 1/z₂ + 1/z₃|² = 3 + 2{cos(θ₁ - θ₂) + cos(θ₂ - θ₃) + cos(θ₃ - θ₁)}。 -/
theorem part1 (z₁ z₂ z₃ : ℂ) (h₁ : z₁ ∈ C) (h₂ : z₂ ∈ C) (h₃ : z₃ ∈ C) (θ₁ θ₂ θ₃ : ℝ)
    (hz₁ : z₁ = Real.cos θ₁ + I * Real.sin θ₁) (hz₂ : z₂ = Real.cos θ₂ + I * Real.sin θ₂)
    (hz₃ : z₃ = Real.cos θ₃ + I * Real.sin θ₃) :
    ‖1 / z₁ + 1 / z₂ + 1 / z₃‖ ^ 2 =
      3 + 2 * (Real.cos (θ₁ - θ₂) + Real.cos (θ₂ - θ₃) + Real.cos (θ₃ - θ₁)) := by
  -- 1/z_n = z̄_n = cos θ_n - i sin θ_n より，実部と虚部に分ける
  have e : 1 / z₁ + 1 / z₂ + 1 / z₃ =
      ((Real.cos θ₁ + Real.cos θ₂ + Real.cos θ₃ : ℝ) : ℂ) +
        ((-(Real.sin θ₁ + Real.sin θ₂ + Real.sin θ₃) : ℝ) : ℂ) * I := by
    rw [one_div_eq_conj h₁, one_div_eq_conj h₂, one_div_eq_conj h₃, hz₁, hz₂, hz₃]
    simp only [map_add, map_mul, conj_ofReal, conj_I]
    push_cast
    ring
  rw [e, Complex.sq_norm, normSq_add_mul_I, Real.cos_sub, Real.cos_sub, Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq θ₁ + Real.sin_sq_add_cos_sq θ₂ +
    Real.sin_sq_add_cos_sq θ₃

end Alt.ReIm

namespace Alt.Conj

open ComplexConjugate in
/-- w が C 上にあるとき，1/w + 1/w² + 1/w³ = (1/w²)(w + 1 + w̄) と |1/w²| = 1 より
|1/w + 1/w² + 1/w³| = |w + w̄ + 1| = |2 Re w + 1|。 -/
theorem f_eq_abs_re {w : ℂ} (hw : w ∈ C) : f w = |2 * w.re + 1| := by
  have h1 : ‖w‖ = 1 := hw
  have hz : w ≠ 0 := by rintro rfl; simp at h1
  have e : 1 / w + 1 / w ^ 2 + 1 / w ^ 3 = 1 / w ^ 2 * (w + 1 + conj w) := by
    rw [← one_div_eq_conj hw]
    field_simp
  have e' : w + 1 + conj w = ((2 * w.re + 1 : ℝ) : ℂ) := by
    rw [add_right_comm, add_conj]
    push_cast
    ring
  rw [f, e, e', norm_mul, norm_div, norm_pow, h1, norm_real, Real.norm_eq_abs]
  simp

/-- w が C 上にあるとき，-1 ≤ Re w ≤ 1。 -/
theorem abs_re_le_one {w : ℂ} (hw : w ∈ C) : |w.re| ≤ 1 := by
  have h1 : ‖w‖ = 1 := hw
  exact h1 ▸ abs_re_le_norm w

/-- w が C 上にあるとき，(Re w)² + (Im w)² = 1。 -/
theorem re_sq_add_im_sq {w : ℂ} (hw : w ∈ C) : w.re ^ 2 + w.im ^ 2 = 1 := by
  have h1 : ‖w‖ = 1 := hw
  have := Complex.sq_norm w
  rw [h1, normSq_apply] at this
  linarith

/-- |1/w + 1/w² + 1/w³| = 3 となるのは Re w = 1 のときで，このとき Im w = 0，すなわち w = 1。 -/
theorem eq_one_of_f_eq_three_re {w : ℂ} (hw : w ∈ C) (h : f w = 3) : w = 1 := by
  rw [f_eq_abs_re hw] at h
  have hb := abs_le.1 (abs_re_le_one hw)
  have hr : w.re = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).1 h with h | h <;> linarith
  have hi : w.im = 0 := by
    have := re_sq_add_im_sq hw
    rw [hr] at this
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).1 (by linarith)
  exact Complex.ext (by simp [hr]) (by simp [hi])

/-- |1/w + 1/w² + 1/w³| = 0 となるのは Re w = -1/2 のときで，このとき Im w = ±√3/2。 -/
theorem eq_of_f_eq_zero_re {w : ℂ} (hw : w ∈ C) (h : f w = 0) :
    w = (-1 + √3 * I) / 2 ∨ w = (-1 - √3 * I) / 2 := by
  rw [f_eq_abs_re hw, abs_eq_zero] at h
  have hr : w.re = -1 / 2 := by linarith
  have hi : w.im ^ 2 = (√3 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    have := re_sq_add_im_sq hw
    rw [hr] at this
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hi with hi | hi
  · left
    apply Complex.ext <;> simp [hr, hi]
  · right
    apply Complex.ext <;> simp [hr, hi, neg_div]

/-- 実部 -1/2，虚部 ±√3/2 の点 w は，(-1/2)² + (√3/2)² = 1 より C 上にあり，
|1/w + 1/w² + 1/w³| = |2·(-1/2) + 1| = 0。 -/
theorem f_eq_zero_of_re {w : ℂ} (hr : w.re = -1 / 2) (hi : w.im ^ 2 = 3 / 4) :
    w ∈ C ∧ f w = 0 := by
  have hw : w ∈ C := by
    change ‖w‖ = 1
    have h2 : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, normSq_apply, hr]
      linear_combination hi
    have := norm_nonneg w
    nlinarith
  refine ⟨hw, ?_⟩
  rw [f_eq_abs_re hw, hr]
  norm_num

/-- (2) 別解（共役複素数）：w が C 上を動くとき，|1/w + 1/w² + 1/w³| の最大値は 3 で，
それを与える w は 1。最小値は 0 で，それを与える w は (-1 ± √3 i)/2。 -/
theorem part2 :
    IsGreatest (f '' C) 3 ∧ fMaximizers = {1} ∧
      IsLeast (f '' C) 0 ∧ fMinimizers = {(-1 + √3 * I) / 2, (-1 - √3 * I) / 2} := by
  have h3 : (√3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp : (-1 + √3 * I) / 2 ∈ C ∧ f ((-1 + √3 * I) / 2) = 0 :=
    f_eq_zero_of_re (by simp) (by simpa using h3)
  have hm : (-1 - √3 * I) / 2 ∈ C ∧ f ((-1 - √3 * I) / 2) = 0 :=
    f_eq_zero_of_re (by simp) (by simpa [neg_div] using h3)
  have h1 : (1 : ℂ) ∈ C := by simp [C]
  have hf1 : f 1 = 3 := by
    rw [f_eq_abs_re h1]
    norm_num
  have hG : IsGreatest (f '' C) 3 := by
    refine ⟨⟨1, h1, hf1⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [f_eq_abs_re hw, abs_le]
    have := abs_le.1 (abs_re_le_one hw)
    constructor <;> linarith
  have hL : IsLeast (f '' C) 0 :=
    ⟨⟨_, hp.1, hp.2⟩, by rintro _ ⟨w, -, rfl⟩; exact norm_nonneg _⟩
  refine ⟨hG, ?_, hL, ?_⟩
  · ext w
    constructor
    · rintro ⟨hw, hg⟩
      exact eq_one_of_f_eq_three_re hw (hg.unique hG)
    · rintro rfl
      exact ⟨h1, hf1 ▸ hG⟩
  · ext w
    constructor
    · rintro ⟨hw, hl⟩
      exact eq_of_f_eq_zero_re hw (hl.unique hL)
    · rintro (rfl | rfl)
      · exact ⟨hp.1, hp.2 ▸ hL⟩
      · exact ⟨hm.1, hm.2 ▸ hL⟩

end Alt.Conj

namespace Alt.RootsOfUnity

/-- z が C 上にあるとき，|1 + 1/z⁵ + 1/z¹⁰| = 0 となるのは，
z¹⁵ - 1 = (z⁵ - 1)(z¹⁰ + z⁵ + 1) より z¹⁵ = 1 かつ z⁵ ≠ 1 のとき。 -/
theorem g_eq_zero_iff {z : ℂ} (hz : z ∈ C) : g z = 0 ↔ z ^ 15 = 1 ∧ z ^ 5 ≠ 1 := by
  have h1 : ‖z‖ = 1 := hz
  have h0 : z ≠ 0 := by rintro rfl; simp at h1
  have e : 1 + 1 / z ^ 5 + 1 / z ^ 10 = (z ^ 10 + z ^ 5 + 1) / z ^ 10 := by
    field_simp
  have f15 : z ^ 15 - 1 = (z ^ 5 - 1) * (z ^ 10 + z ^ 5 + 1) := by ring
  rw [g, e, norm_eq_zero, div_eq_zero_iff, or_iff_left (pow_ne_zero _ h0)]
  constructor
  · intro h
    refine ⟨by linear_combination f15 + (z ^ 5 - 1) * h, fun h5 ↦ ?_⟩
    have : z ^ 10 = 1 := by rw [show z ^ 10 = (z ^ 5) ^ 2 by ring, h5, one_pow]
    rw [this, h5] at h
    norm_num at h
  · rintro ⟨h15, h5⟩
    have : (z ^ 5 - 1) * (z ^ 10 + z ^ 5 + 1) = 0 := by rw [← f15, h15, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h5)

/-- (3) 別解（1 の累乗根）：z が C 上を動くとき，|1 + 1/z⁵ + 1/z¹⁰| を最小にする z の個数は 10。 -/
theorem part3 : gMinimizers.encard = 10 := by
  have hS : gMinimizers =
      ↑(Polynomial.nthRootsFinset 15 (1 : ℂ) \ Polynomial.nthRootsFinset 5 (1 : ℂ)) := by
    rw [gMinimizers_eq]
    ext z
    simp only [Set.mem_ofPred_eq, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe,
      Polynomial.mem_nthRootsFinset (by norm_num : 0 < 15),
      Polynomial.mem_nthRootsFinset (by norm_num : 0 < 5)]
    constructor
    · rintro ⟨hz, h⟩
      exact (g_eq_zero_iff hz).1 h
    · rintro ⟨h15, h5⟩
      have hz : z ∈ C := norm_eq_one_of_pow_eq_one h15 (by norm_num)
      exact ⟨hz, (g_eq_zero_iff hz).2 ⟨h15, h5⟩⟩
  have hsub : Polynomial.nthRootsFinset 5 (1 : ℂ) ⊆ Polynomial.nthRootsFinset 15 (1 : ℂ) := by
    intro z hz
    rw [Polynomial.mem_nthRootsFinset (by norm_num)] at hz ⊢
    rw [show z ^ 15 = (z ^ 5) ^ 3 by ring, hz, one_pow]
  rw [hS, Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset hsub,
    (isPrimitiveRoot_exp 15 (by norm_num)).card_nthRootsFinset,
    (isPrimitiveRoot_exp 5 (by norm_num)).card_nthRootsFinset]
  rfl

end Alt.RootsOfUnity

end NyushiMath.Tsukuba.Y2026.General.Problem04
