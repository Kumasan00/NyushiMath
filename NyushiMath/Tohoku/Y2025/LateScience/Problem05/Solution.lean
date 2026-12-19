module

public import Mathlib
import NyushiMath.Lib.RegularPolygon

/-!
# 東北大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateScience.Problem05

open Complex EuclideanGeometry Real

/-- V₀V₁V₂V₃V₄ が正五角形：へこみのない五角形（各辺を通る直線に関して，残りの頂点がすべて
同じ側にある）で，辺の長さがすべて等しく，内角の大きさがすべて等しい。添字は mod 5 で考える。 -/
def IsRegularPentagon (V : Fin 5 → ℂ) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k)) ∧
    (∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1))) ∧
    ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1))

/-- 設定：A は複素数 1 を表す点で，ABCDE は単位円に内接する（5頂点が単位円周上にある）
正五角形。 -/
def Setting (A B C D E : ℂ) : Prop :=
  A = 1 ∧ IsRegularPentagon ![A, B, C, D, E] ∧
    ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖C‖ = 1 ∧ ‖D‖ = 1 ∧ ‖E‖ = 1

/-- 設定をみたす正五角形 ABCDE が存在する：円に内接する正 N 角形の存在で，N = 5，中心 0，
頂点 A = 1 とする。 -/
theorem exists_setting : ∃ A B C D E : ℂ, Setting A B C D E := by
  have := Complex.finrank_real_complex_fact
  obtain ⟨V, h0, hO, hconv, hside, hangle⟩ :=
    NyushiMath.exists_regularPolygon 5 (by norm_num) (0 : ℂ) 1 one_pos (by simp)
  have hV : ![V 0, V 1, V 2, V 3, V 4] = V := by ext i; fin_cases i <;> rfl
  have hn : ∀ i, ‖V i‖ = 1 := fun i ↦ by rw [← dist_zero_right, hO]
  refine ⟨V 0, V 1, V 2, V 3, V 4, h0, ?_, hn 0, hn 1, hn 2, hn 3, hn 4⟩
  rw [hV]
  exact ⟨hconv, fun i j ↦ by rw [hside, hside], hangle⟩

/-- 求める対象：PA·PB·PC·PD·PE = 1 を満たす単位円周上の点 P を
P = cos θ + i sin θ（0 ≤ θ < 2π）と表したときの θ のとり得る値全体。 -/
def thetaValues (A B C D E : ℂ) : Set ℝ :=
  {θ | ∃ P : ℂ, ‖P‖ = 1 ∧ dist P A * dist P B * dist P C * dist P D * dist P E = 1 ∧
    P = Real.cos θ + I * Real.sin θ ∧ θ ∈ Set.Ico 0 (2 * π)}

/-- 凸性より，辺 Vᵢ Vᵢ₊₁ の両端以外の頂点 Vⱼ は Vᵢ と異なる（Vⱼ は直線 Vᵢ Vᵢ₊₁ 上にない）。 -/
theorem vertex_ne (V : Fin 5 → ℂ)
    (hconv : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k))
    (i j : Fin 5) (h₁ : j ≠ i) (h₂ : j ≠ i + 1) : V j ≠ V i := by
  intro heq
  have := (hconv i j j h₁ h₂ h₁ h₂).left_notMem
  rw [heq] at this
  exact this (left_mem_affineSpan_pair ℝ _ _)

open ComplexConjugate in
/-- 単位円周上の3点 a，b，c が |bc| = |ab| を満たすならば，c = a または ac = b²。 -/
theorem eq_or_mul_eq_sq_of_dist_eq {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : dist b c = dist a b) : c = a ∨ a * c = b ^ 2 := by
  have ha' : a * conj a = 1 := by rw [mul_conj', ha]; norm_num
  have hb' : b * conj b = 1 := by rw [mul_conj', hb]; norm_num
  have hc' : c * conj c = 1 := by rw [mul_conj', hc]; norm_num
  have hE : (c - b) * conj (c - b) = (a - b) * conj (a - b) := by
    rw [mul_conj', mul_conj', ← Complex.dist_eq, ← Complex.dist_eq, dist_comm c b, h]
  simp only [map_sub] at hE
  have : (c - a) * (a * c - b ^ 2) = 0 := by
    linear_combination (-a * b * c) * hE + (a * b * c - a * b ^ 2) * hc' -
      (a * b * c - b ^ 2 * c) * ha' - (a * c ^ 2 - a ^ 2 * c) * hb'
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- |B| = 1 のとき，単位円周上の点 c が |Bⁿ⁺¹ c| = |1 B| を満たすならば，c = Bⁿ または
c = Bⁿ⁺²。 -/
theorem next_vertex {B c : ℂ} (n : ℕ) (hB : ‖B‖ = 1) (hc : ‖c‖ = 1)
    (h : dist (B ^ (n + 1)) c = dist 1 B) : c = B ^ n ∨ c = B ^ (n + 2) := by
  have hBn (m : ℕ) : ‖B ^ m‖ = 1 := by rw [norm_pow, hB, one_pow]
  have hd : dist (B ^ n) (B ^ (n + 1)) = dist 1 B := by
    rw [Complex.dist_eq, Complex.dist_eq, show B ^ n - B ^ (n + 1) = B ^ n * (1 - B) by ring,
      norm_mul, hBn, one_mul]
  rcases eq_or_mul_eq_sq_of_dist_eq (hBn n) (hBn (n + 1)) hc (h.trans hd.symm) with h' | h'
  · exact Or.inl h'
  · right
    have hB0 : B ^ n ≠ 0 := by rw [← norm_ne_zero_iff, hBn]; norm_num
    apply mul_left_cancel₀ hB0
    rw [h']
    ring

/-- 単位円に内接し A = 1 を頂点とする正五角形 ABCDE の頂点は 1，B，B²，B³，B⁴ で，
B⁵ = 1，B ≠ 1（受験で証明なしに使われる事実）。 -/
theorem vertices_eq {A B C D E : ℂ} (h : Setting A B C D E) :
    A = 1 ∧ C = B ^ 2 ∧ D = B ^ 3 ∧ E = B ^ 4 ∧ B ^ 5 = 1 ∧ B ≠ 1 := by
  obtain ⟨rfl, ⟨hconv, hside, -⟩, -, hB, hC, hD, hE⟩ := h
  have hne := vertex_ne _ hconv
  have hd (i : Fin 5) : dist (![1, B, C, D, E] i) (![1, B, C, D, E] (i + 1)) = dist 1 B :=
    (hside i 0).trans (by simp)
  have hC1 : C ≠ 1 := by simpa using hne 0 2 (by decide) (by decide)
  have hDB : D ≠ B := by simpa using hne 1 3 (by decide) (by decide)
  have hEC : E ≠ C := by simpa using hne 2 4 (by decide) (by decide)
  have hD1 : 1 ≠ D := by simpa using hne 3 0 (by decide) (by decide)
  have hB1 : 1 ≠ B := by simpa using hne 1 0 (by decide) (by decide)
  have hC2 : C = B ^ 2 := by
    rcases next_vertex 0 hB hC (by simpa using hd 1) with h | h
    · exact absurd (by simpa using h) hC1
    · exact h
  have hD3 : D = B ^ 3 := by
    rcases next_vertex 1 hB hD (by simpa [hC2] using hd 2) with h | h
    · exact absurd (by simpa using h) hDB
    · exact h
  have hE4 : E = B ^ 4 := by
    rcases next_vertex 2 hB hE (by simpa [hD3] using hd 3) with h | h
    · exact absurd (h.trans hC2.symm) hEC
    · exact h
  have hB5 : B ^ 5 = 1 := by
    rcases next_vertex 3 hB norm_one (by simpa [hE4] using hd 4) with h | h
    · exact absurd (h.trans hD3.symm) hD1
    · exact h.symm
  exact ⟨rfl, hC2, hD3, hE4, hB5, Ne.symm hB1⟩

/-- B⁵ = 1，B ≠ 1 のとき，1，B，B²，B³，B⁴ は z⁵ = 1 の5つの解で，
z⁵ - 1 = (z - 1)(z - B)(z - B²)(z - B³)(z - B⁴)。 -/
theorem pow_five_sub_one_eq_prod {B : ℂ} (hB5 : B ^ 5 = 1) (hB1 : B ≠ 1) (z : ℂ) :
    z ^ 5 - 1 = (z - 1) * (z - B) * (z - B ^ 2) * (z - B ^ 3) * (z - B ^ 4) := by
  have hs : 1 + B + B ^ 2 + B ^ 3 + B ^ 4 = 0 := by
    have : (B - 1) * (1 + B + B ^ 2 + B ^ 3 + B ^ 4) = 0 := by linear_combination hB5
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hB1)
  linear_combination (z ^ 4 - (B + B ^ 3) * z ^ 3 + (B ^ 3 + B ^ 5) * z ^ 2 - B ^ 6 * z +
    (B - 1) * (B ^ 5 + 1)) * hs

/-- ド・モアブルの定理：(cos θ + i sin θ)⁵ = cos 5θ + i sin 5θ。 -/
theorem pow_five_eq (θ : ℝ) :
    ((Real.cos θ : ℂ) + I * Real.sin θ) ^ 5 = Real.cos (5 * θ) + I * Real.sin (5 * θ) := by
  rw [ofReal_cos, ofReal_sin, mul_comm I, cos_add_sin_mul_I_pow, ofReal_cos, ofReal_sin,
    mul_comm I]
  push_cast
  ring_nf

/-- P = cos θ + i sin θ のとき，PA·PB·PC·PD·PE = |P⁵ - 1| = √(2 - 2cos 5θ)。 -/
theorem dist_prod_eq {A B C D E : ℂ} (h : Setting A B C D E) (θ : ℝ) :
    dist ((Real.cos θ : ℂ) + I * Real.sin θ) A * dist ((Real.cos θ : ℂ) + I * Real.sin θ) B *
        dist ((Real.cos θ : ℂ) + I * Real.sin θ) C * dist ((Real.cos θ : ℂ) + I * Real.sin θ) D *
        dist ((Real.cos θ : ℂ) + I * Real.sin θ) E = √(2 - 2 * Real.cos (5 * θ)) := by
  obtain ⟨rfl, rfl, rfl, rfl, hB5, hB1⟩ := vertices_eq h
  simp only [Complex.dist_eq, ← norm_mul]
  rw [← pow_five_sub_one_eq_prod hB5 hB1, pow_five_eq,
    show (Real.cos (5 * θ) : ℂ) + I * Real.sin (5 * θ) - 1 =
      ((Real.cos (5 * θ) - 1 : ℝ) : ℂ) + Real.sin (5 * θ) * I by push_cast; ring,
    Complex.norm_add_mul_I]
  congr 1
  linear_combination Real.sin_sq_add_cos_sq (5 * θ)

/-- 0 ≤ θ < 2π で cos 5θ = 1/2 となるのは θ = π/15 + 2lπ/5，π/3 + 2lπ/5（l = 0, 1, 2, 3, 4）。 -/
theorem theta_iff (θ : ℝ) :
    (θ ∈ Set.Ico 0 (2 * π) ∧ Real.cos (5 * θ) = 1 / 2) ↔
      ∃ l ∈ Finset.range 5,
        θ = π / 15 + 2 * (l : ℝ) * π / 5 ∨ θ = π / 3 + 2 * (l : ℝ) * π / 5 := by
  rw [← Real.cos_pi_div_three, eq_comm, Real.cos_eq_cos_iff]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, k, hk | hk⟩
    · have hk₀ : (-1 : ℝ) < k := by
        by_contra hk'
        push Not at hk'
        nlinarith [Real.pi_pos]
      have hk₁ : (k : ℝ) < 5 := by
        by_contra hk'
        push Not at hk'
        nlinarith [Real.pi_pos]
      have hk₀' : -1 < k := by exact_mod_cast hk₀
      have hk₁' : k < 5 := by exact_mod_cast hk₁
      obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
      refine ⟨l, Finset.mem_range.2 (by omega), Or.inl ?_⟩
      push_cast at hk
      linarith
    · have hk₀ : (0 : ℝ) < k := by
        by_contra hk'
        push Not at hk'
        nlinarith [Real.pi_pos]
      have hk₁ : (k : ℝ) < 6 := by
        by_contra hk'
        push Not at hk'
        nlinarith [Real.pi_pos]
      have hk₀' : 0 < k := by exact_mod_cast hk₀
      have hk₁' : k < 6 := by exact_mod_cast hk₁
      obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l + 1 := ⟨(k - 1).toNat, by omega⟩
      refine ⟨l, Finset.mem_range.2 (by omega), Or.inr ?_⟩
      push_cast at hk
      linarith
  · rintro ⟨l, hl, hθ | hθ⟩
    · have hl' : (l : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      refine ⟨⟨by rw [hθ]; positivity, by nlinarith [Real.pi_pos]⟩, l, Or.inl ?_⟩
      rw [hθ]
      push_cast
      ring
    · have hl' : (l : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      refine ⟨⟨by rw [hθ]; positivity, by nlinarith [Real.pi_pos]⟩, l + 1, Or.inr ?_⟩
      rw [hθ]
      push_cast
      ring

/-- θ のとり得る値は π/15 + 2lπ/5，π/3 + 2lπ/5（l = 0, 1, 2, 3, 4）。 -/
theorem main (A B C D E : ℂ) (h : Setting A B C D E) :
    thetaValues A B C D E =
      {θ | ∃ l ∈ Finset.range 5,
        θ = π / 15 + 2 * (l : ℝ) * π / 5 ∨ θ = π / 3 + 2 * (l : ℝ) * π / 5} := by
  ext θ
  simp only [thetaValues, Set.mem_ofPred_eq]
  rw [← theta_iff]
  constructor
  · rintro ⟨P, -, hprod, rfl, hθ⟩
    rw [dist_prod_eq h θ, Real.sqrt_eq_one] at hprod
    exact ⟨hθ, by linarith⟩
  · rintro ⟨hθ, hcos⟩
    refine ⟨Real.cos θ + I * Real.sin θ, ?_, ?_, rfl, hθ⟩
    · rw [mul_comm I, Complex.norm_add_mul_I, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    · rw [dist_prod_eq h θ, Real.sqrt_eq_one]
      linarith


namespace Alt.SineProduct

/-- 単位円周上の2点 cos θ + i sin θ，cos φ + i sin φ の距離は 2|sin((θ - φ)/2)|。 -/
theorem dist_eq_two_mul_abs_sin (θ φ : ℝ) :
    dist ((Real.cos θ : ℂ) + I * Real.sin θ) ((Real.cos φ : ℂ) + I * Real.sin φ) =
      2 * |Real.sin ((θ - φ) / 2)| := by
  have hexp (x : ℝ) : (Real.cos x : ℂ) + I * Real.sin x = exp (x * I) := by
    rw [ofReal_cos, ofReal_sin, mul_comm I, exp_mul_I]
  rw [hexp, hexp, Complex.dist_eq,
    show exp (θ * I) - exp (φ * I) = exp (φ * I) * (exp (I * ↑(θ - φ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; push_cast; ring_nf,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_two]

/-- sin(x - α) sin(x - (π - α)) = sin²α - sin²x。 -/
theorem sin_mul_sin_eq (x α : ℝ) :
    Real.sin (x - α) * Real.sin (x - (π - α)) = Real.sin α ^ 2 - Real.sin x ^ 2 := by
  rw [show x - (π - α) = x + α - π by ring, Real.sin_sub_pi, Real.sin_sub, Real.sin_add]
  linear_combination (-Real.sin x ^ 2) * Real.sin_sq_add_cos_sq α +
    Real.sin α ^ 2 * Real.sin_sq_add_cos_sq x

/-- 5倍角の公式：sin 5x = 16 sin⁵x - 20 sin³x + 5 sin x。 -/
theorem sin_five_mul (x : ℝ) :
    Real.sin (5 * x) = 16 * Real.sin x ^ 5 - 20 * Real.sin x ^ 3 + 5 * Real.sin x := by
  rw [show 5 * x = 3 * x + 2 * x by ring, Real.sin_add, Real.sin_three_mul, Real.cos_three_mul,
    Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (8 * Real.sin x * Real.cos x ^ 2 + 8 * Real.sin x - 16 * Real.sin x ^ 3) *
    Real.sin_sq_add_cos_sq x

/-- cos(π/5) = (1 + √5)/4 から，sin²(π/5) = (5 - √5)/8，sin²(2π/5) = (5 + √5)/8。 -/
theorem sin_sq_pi_div_five :
    Real.sin (π / 5) ^ 2 = (5 - √5) / 8 ∧ Real.sin (2 * π / 5) ^ 2 = (5 + √5) / 8 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc2 : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    linear_combination h5 / 8
  constructor
  · rw [Real.sin_sq, Real.cos_pi_div_five]
    linear_combination (-1 / 16) * h5
  · rw [Real.sin_sq, hc2]
    linear_combination (-1 / 16) * h5

/-- 16 sin x sin(x - π/5) sin(x - 2π/5) sin(x - 3π/5) sin(x - 4π/5) = sin 5x。 -/
theorem sin_prod_eq (x : ℝ) :
    16 * Real.sin x * Real.sin (x - π / 5) * Real.sin (x - 2 * π / 5) *
      Real.sin (x - 3 * π / 5) * Real.sin (x - 4 * π / 5) = Real.sin (5 * x) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 := sin_mul_sin_eq x (π / 5)
  have h2 := sin_mul_sin_eq x (2 * π / 5)
  rw [show π - π / 5 = 4 * π / 5 by ring] at h1
  rw [show π - 2 * π / 5 = 3 * π / 5 by ring] at h2
  obtain ⟨ha, hb⟩ := sin_sq_pi_div_five
  rw [sin_five_mul]
  calc _ = 16 * Real.sin x * (Real.sin (x - π / 5) * Real.sin (x - 4 * π / 5)) *
          (Real.sin (x - 2 * π / 5) * Real.sin (x - 3 * π / 5)) := by ring
    _ = 16 * Real.sin x * ((5 - √5) / 8 - Real.sin x ^ 2) * ((5 + √5) / 8 - Real.sin x ^ 2) := by
      rw [h1, h2, ha, hb]
    _ = _ := by linear_combination (-Real.sin x / 4) * h5

/-- 頂点 A，B，C，D，E は zₖ = cos(2kπ/5) + i sin(2kπ/5)（k = 0, 1, 2, 3, 4）を並べかえたもので，
任意の点 P について PA·PB·PC·PD·PE = Pz₀·Pz₁·Pz₂·Pz₃·Pz₄（受験で証明なしに使われる事実）。 -/
theorem dist_prod_eq_dist_prod_roots {A B C D E : ℂ} (h : Setting A B C D E) (P : ℂ) :
    dist P A * dist P B * dist P C * dist P D * dist P E =
      dist P 1 * dist P (Real.cos (2 * π / 5) + I * Real.sin (2 * π / 5)) *
        dist P (Real.cos (4 * π / 5) + I * Real.sin (4 * π / 5)) *
        dist P (Real.cos (6 * π / 5) + I * Real.sin (6 * π / 5)) *
        dist P (Real.cos (8 * π / 5) + I * Real.sin (8 * π / 5)) := by
  obtain ⟨rfl, rfl, rfl, rfl, hB5, hB1⟩ := vertices_eq h
  set ζ : ℂ := Real.cos (2 * π / 5) + I * Real.sin (2 * π / 5) with hζ
  have hζk (k : ℕ) : ζ ^ k = Real.cos (k * (2 * π / 5)) + I * Real.sin (k * (2 * π / 5)) := by
    rw [hζ, ofReal_cos, ofReal_sin, ofReal_cos, ofReal_sin, mul_comm I, mul_comm I,
      cos_add_sin_mul_I_pow]
    push_cast
    ring_nf
  have hζ5 : ζ ^ 5 = 1 := by
    rw [hζk, show ((5 : ℕ) : ℝ) * (2 * π / 5) = 2 * π by push_cast; ring, Real.cos_two_pi,
      Real.sin_two_pi]
    push_cast
    ring
  have hζ1 : ζ ≠ 1 := by
    intro h1
    have := congrArg Complex.im h1
    simp only [hζ, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, one_im] at this
    have : 0 < Real.sin (2 * π / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_pos])
    linarith
  have hroots : (P - 1) * (P - B) * (P - B ^ 2) * (P - B ^ 3) * (P - B ^ 4) =
      (P - 1) * (P - ζ) * (P - ζ ^ 2) * (P - ζ ^ 3) * (P - ζ ^ 4) := by
    rw [← pow_five_sub_one_eq_prod hB5 hB1, ← pow_five_sub_one_eq_prod hζ5 hζ1]
  have e2 : ζ ^ 2 = Real.cos (4 * π / 5) + I * Real.sin (4 * π / 5) := by
    rw [hζk]; push_cast; ring_nf
  have e3 : ζ ^ 3 = Real.cos (6 * π / 5) + I * Real.sin (6 * π / 5) := by
    rw [hζk]; push_cast; ring_nf
  have e4 : ζ ^ 4 = Real.cos (8 * π / 5) + I * Real.sin (8 * π / 5) := by
    rw [hζk]; push_cast; ring_nf
  simp only [Complex.dist_eq, ← norm_mul]
  rw [hroots, e2, e3, e4]

/-- P = cos θ + i sin θ のとき，Pz₀·Pz₁·Pz₂·Pz₃·Pz₄ = 2|sin(5θ/2)|。 -/
theorem dist_prod_roots_eq (θ : ℝ) :
    dist ((Real.cos θ : ℂ) + I * Real.sin θ) 1 *
        dist ((Real.cos θ : ℂ) + I * Real.sin θ) (Real.cos (2 * π / 5) + I * Real.sin (2 * π / 5)) *
        dist ((Real.cos θ : ℂ) + I * Real.sin θ) (Real.cos (4 * π / 5) + I * Real.sin (4 * π / 5)) *
        dist ((Real.cos θ : ℂ) + I * Real.sin θ) (Real.cos (6 * π / 5) + I * Real.sin (6 * π / 5)) *
        dist ((Real.cos θ : ℂ) + I * Real.sin θ) (Real.cos (8 * π / 5) + I * Real.sin (8 * π / 5)) =
      2 * |Real.sin (5 * θ / 2)| := by
  have h0 : (1 : ℂ) = Real.cos 0 + I * Real.sin 0 := by simp
  rw [h0, dist_eq_two_mul_abs_sin, dist_eq_two_mul_abs_sin, dist_eq_two_mul_abs_sin,
    dist_eq_two_mul_abs_sin, dist_eq_two_mul_abs_sin, show 5 * θ / 2 = 5 * (θ / 2) by ring,
    ← sin_prod_eq (θ / 2)]
  rw [show (θ - 0) / 2 = θ / 2 by ring, show (θ - 2 * π / 5) / 2 = θ / 2 - π / 5 by ring,
    show (θ - 4 * π / 5) / 2 = θ / 2 - 2 * π / 5 by ring,
    show (θ - 6 * π / 5) / 2 = θ / 2 - 3 * π / 5 by ring,
    show (θ - 8 * π / 5) / 2 = θ / 2 - 4 * π / 5 by ring]
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  ring

/-- 2|sin(5θ/2)| = 1 となるのは cos 5θ = 1/2 のとき（cos 5θ = 1 - 2sin²(5θ/2)）。 -/
theorem two_mul_abs_sin_eq_one_iff (θ : ℝ) :
    2 * |Real.sin (5 * θ / 2)| = 1 ↔ Real.cos (5 * θ) = 1 / 2 := by
  have hcos : Real.cos (5 * θ) = 1 - 2 * Real.sin (5 * θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (5 * θ / 2)
    rw [show 2 * (5 * θ / 2) = 5 * θ by ring] at h2
    rw [h2]
    linear_combination 2 * Real.sin_sq_add_cos_sq (5 * θ / 2)
  rw [hcos, ← sq_abs]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith [abs_nonneg (Real.sin (5 * θ / 2))]

/-- 別解（三角関数の積）：θ のとり得る値は π/15 + 2lπ/5，π/3 + 2lπ/5（l = 0, 1, 2, 3, 4）。 -/
theorem main (A B C D E : ℂ) (h : Setting A B C D E) :
    thetaValues A B C D E =
      {θ | ∃ l ∈ Finset.range 5,
        θ = π / 15 + 2 * (l : ℝ) * π / 5 ∨ θ = π / 3 + 2 * (l : ℝ) * π / 5} := by
  ext θ
  simp only [thetaValues, Set.mem_ofPred_eq]
  rw [← theta_iff]
  constructor
  · rintro ⟨P, -, hprod, rfl, hθ⟩
    rw [dist_prod_eq_dist_prod_roots h, dist_prod_roots_eq, two_mul_abs_sin_eq_one_iff] at hprod
    exact ⟨hθ, hprod⟩
  · rintro ⟨hθ, hcos⟩
    refine ⟨Real.cos θ + I * Real.sin θ, ?_, ?_, rfl, hθ⟩
    · rw [mul_comm I, Complex.norm_add_mul_I, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    · rw [dist_prod_eq_dist_prod_roots h, dist_prod_roots_eq, two_mul_abs_sin_eq_one_iff]
      exact hcos

end Alt.SineProduct

end NyushiMath.Tohoku.Y2025.LateScience.Problem05
