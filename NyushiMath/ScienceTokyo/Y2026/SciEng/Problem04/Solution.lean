module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 理工学系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/SciEng/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.SciEng.Problem04

open Complex ComplexConjugate Real

/-- 実数 θ に対して e(θ) = cos θ + i sin θ。 -/
noncomputable def e (θ : ℝ) : ℂ := Real.cos θ + I * Real.sin θ

/-- 直線 ℓ_n：点 e((n - 1)π/3) と点 e(nπ/3) を通る直線。 -/
noncomputable abbrev ℓ (n : ℕ) : AffineSubspace ℝ ℂ :=
  line[ℝ, e ((n - 1) / 3 * π), e (n / 3 * π)]

/-- R_n(z)：直線 ℓ_n に関して点 z と対称な位置にある点。 -/
noncomputable def R (n : ℕ) (z : ℂ) : ℂ := EuclideanGeometry.reflection (ℓ n) z

/-! ### e(θ) の性質 -/

/-- e(θ) = exp(iθ)（オイラーの公式）。 -/
theorem e_eq_exp (θ : ℝ) : e θ = Complex.exp (θ * I) := by
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, e]; ring

/-- e(x + y) = e(x) e(y)（ド・モアブルの定理）。 -/
theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e_eq_exp, ← Complex.exp_add]; push_cast; ring_nf

/-- e(x) の共役は e(-x)。 -/
theorem conj_e (x : ℝ) : conj (e x) = e (-x) := by
  rw [e, e, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- |e(x)| = 1。 -/
theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq_exp, Complex.norm_exp_ofReal_mul_I]

/-- e は周期 2π をもつ。 -/
theorem e_add_two_pi_mul (x : ℝ) (k : ℤ) : e (x + 2 * k * π) = e x := by
  rw [e_eq_exp, e_eq_exp, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

/-- e(x) = e(y) となるのは x と y の差が 2π の整数倍のときに限る。 -/
theorem e_eq_e_iff (x y : ℝ) : e x = e y ↔ ∃ k : ℤ, x = y + 2 * k * π := by
  constructor
  · intro h
    rw [e_eq_exp, e_eq_exp, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  · rintro ⟨k, rfl⟩
    exact e_add_two_pi_mul y k

/-- e(0) = 1。 -/
theorem e_zero : e 0 = 1 := by simp [e]

/-- e(-π) = -1。 -/
theorem e_neg_pi : e (-π) = -1 := by simp [e]

/-- e(π/6) = √3/2 + i/2。 -/
theorem e_pi_div_six : e (π / 6) = √3 / 2 + I / 2 := by
  simp [e, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring

/-- e(-π/6) = √3/2 - i/2。 -/
theorem e_neg_pi_div_six : e (-(π / 6)) = √3 / 2 - I / 2 := by
  simp [e, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring

/-- (√3)² = 3（複素数として）。 -/
theorem sqrt3_sq : (√3 : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow]; simp

/-! ### 直線に関する対称移動 -/

/-- 異なる2点 p, q を通る直線に関して z と対称な点は p + (q - p)/conj(q - p) · conj(z - p)。 -/
theorem reflection_line_eq (p q z : ℂ) (hpq : p ≠ q) :
    EuclideanGeometry.reflection line[ℝ, p, q] z = p + (q - p) / conj (q - p) * conj (z - p) := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hd' : conj (q - p) ≠ 0 := (map_ne_zero _).mpr hd
  -- z から直線に下ろした垂線の足は p + Re((z - p)/(q - p)) (q - p)
  have hproj : (EuclideanGeometry.orthogonalProjection line[ℝ, p, q] z : ℂ) =
      AffineMap.lineMap p q ((z - p) / (q - p)).re := by
    rw [EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
    refine ⟨AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal_singleton_iff_inner_right,
      Complex.inner]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    rw [show z - (↑((z - p) / (q - p)).re * (q - p) + p) =
      (z - p) - ↑((z - p) / (q - p)).re * (q - p) by ring, show p - q = -(q - p) by ring]
    generalize z - p = v at *
    generalize q - p = d at *
    have hn : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
      rw [sq, sq, ← Complex.normSq_apply]; simpa using hd
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.sub_im, Complex.mul_im,
      Complex.normSq_apply, Complex.neg_re, Complex.neg_im]
    field_simp
    ring
  rw [EuclideanGeometry.reflection_apply', hproj, AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add, Complex.real_smul, Complex.re_eq_add_conj, map_div₀]
  field_simp
  ring

/-- 単位円上の異なる2点 p, q を通る直線に関して z と対称な点は p + q - pq z̄。 -/
theorem reflection_line_unit (p q z : ℂ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    EuclideanGeometry.reflection line[ℝ, p, q] z = p + q - p * q * conj z := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hcp : conj p = p⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hp]; simp
  have hcq : conj q = q⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hq]; simp
  have hd' : conj (q - p) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hpq.symm)
  have hu : (q - p) / conj (q - p) = -(p * q) := by
    rw [div_eq_iff hd', map_sub, hcp, hcq]
    field_simp
    ring
  rw [reflection_line_eq p q z hpq, hu, map_sub, hcp]
  field_simp
  ring

/-- ℓ_n を定める2点 e((n - 1)π/3) と e(nπ/3) は異なる。 -/
theorem e_ne_e_ℓ (n : ℕ) : e ((n - 1) / 3 * π) ≠ e (n / 3 * π) := by
  rw [Ne, e_eq_e_iff]
  rintro ⟨k, hk⟩
  have h6 : ((-1 : ℤ) : ℝ) = ((6 * k : ℤ) : ℝ) := by
    push_cast
    have := Real.pi_pos
    field_simp at hk
    nlinarith
  have := Int.cast_injective h6
  omega

/-- R_n(z) = e((2n - 4)π/3) z̄ + √3 e((2n - 1)π/6)。 -/
theorem R_eq (n : ℕ) (z : ℂ) :
    R n z = e ((2 * n - 4) / 3 * π) * conj z + √3 * e ((2 * n - 1) / 6 * π) := by
  have hR : R n z = e ((n - 1) / 3 * π) + e (n / 3 * π) -
      e ((n - 1) / 3 * π) * e (n / 3 * π) * conj z :=
    reflection_line_unit _ _ z (norm_e _) (norm_e _) (e_ne_e_ℓ n)
  -- -e((n - 1)π/3) e(nπ/3) = e(-π) e((2n - 1)π/3) = e((2n - 4)π/3)
  have h1 : e ((2 * n - 4) / 3 * π) = -(e ((n - 1) / 3 * π) * e (n / 3 * π)) := by
    rw [← e_add, show (2 * n - 4) / 3 * π = -π + ((n - 1) / 3 * π + n / 3 * π) by ring, e_add,
      e_neg_pi]
    ring
  -- e((n - 1)π/3) + e(nπ/3) = e((2n - 1)π/6) (e(-π/6) + e(π/6)) = √3 e((2n - 1)π/6)
  have h2 : e ((n - 1) / 3 * π) + e (n / 3 * π) = √3 * e ((2 * n - 1) / 6 * π) := by
    rw [show (n - 1) / 3 * π = (2 * n - 1) / 6 * π + -(π / 6) by ring,
      show n / 3 * π = (2 * n - 1) / 6 * π + π / 6 by ring, e_add, e_add, e_pi_div_six,
      e_neg_pi_div_six]
    ring
  rw [hR, h1, ← h2]
  ring

/-- (1) R_n(z) = e(θ₁) z̄ + √3 e(θ₂) がすべての z で成り立つのは，
θ₁ = (2n - 4)π/3 + 2k₁π，θ₂ = (2n - 1)π/6 + 2k₂π（k₁, k₂ は整数）のとき。 -/
theorem part1 (n : ℕ) (_hn : 0 < n) (θ₁ θ₂ : ℝ) :
    (∀ z, R n z = e θ₁ * conj z + √3 * e θ₂) ↔
      ∃ k₁ k₂ : ℤ, θ₁ = (2 * n - 4) / 3 * π + 2 * k₁ * π ∧
        θ₂ = (2 * n - 1) / 6 * π + 2 * k₂ * π := by
  constructor
  · intro h
    -- z = 0, 1 を代入して e(θ₂), e(θ₁) を決める
    have h0 := h 0
    have h1 := h 1
    rw [R_eq] at h0 h1
    simp only [map_zero, mul_zero, zero_add, map_one, mul_one] at h0 h1
    have hs : (√3 : ℂ) ≠ 0 := by simp
    have h2 : e θ₂ = e ((2 * n - 1) / 6 * π) := (mul_left_cancel₀ hs h0).symm
    rw [h2] at h1
    have h3 : e θ₁ = e ((2 * n - 4) / 3 * π) := (add_right_cancel h1).symm
    obtain ⟨k₁, hk₁⟩ := (e_eq_e_iff _ _).mp h3
    obtain ⟨k₂, hk₂⟩ := (e_eq_e_iff _ _).mp h2
    exact ⟨k₁, k₂, hk₁, hk₂⟩
  · rintro ⟨k₁, k₂, rfl, rfl⟩ z
    rw [R_eq, e_add_two_pi_mul, e_add_two_pi_mul]

/-- n が奇数のときの形 z_n = {a + (b - (√3/2)(n - 1))i} e((n - 1)π/3) を R_n で移すと，
n + 1 に対する偶数のときの形 {a - 3/2 + ((√3/2)n - b)i} e((n + 3)π/3) になる。 -/
theorem R_odd (n : ℕ) (a b : ℝ) :
    R n ((a + (b - √3 / 2 * (n - 1)) * I) * e ((n - 1) / 3 * π)) =
      (a - 3 / 2 + (√3 / 2 * ((n + 1 : ℕ) - 1) - b) * I) * e (((n + 1 : ℕ) + 2) / 3 * π) := by
  rw [R_eq, map_mul, conj_e]
  simp only [map_add, map_sub, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    map_one, map_ofNat]
  push_cast
  have hA : e ((2 * n - 4) / 3 * π) * e (-((n - 1) / 3 * π)) = e ((n + 1 + 2) / 3 * π) := by
    rw [← e_add, show (2 * n - 4) / 3 * π + -((n - 1) / 3 * π) =
      (n + 1 + 2) / 3 * π + 2 * (-1 : ℤ) * π by push_cast; ring, e_add_two_pi_mul]
  have hB : e ((2 * n - 1) / 6 * π) = e ((n + 1 + 2) / 3 * π) * -(√3 / 2 - I / 2) := by
    rw [show (2 * n - 1) / 6 * π = (n + 1 + 2) / 3 * π + (-π + -(π / 6)) by ring,
      e_add, e_add, e_neg_pi, e_neg_pi_div_six]
    ring
  rw [hB]
  linear_combination (a - (b - √3 / 2 * (n - 1)) * I) * hA -
    e ((n + 1 + 2) / 3 * π) / 2 * sqrt3_sq

/-- n が偶数のときの形 z_n = {a - 3/2 + ((√3/2)(n - 1) - b)i} e((n + 2)π/3) を R_n で移すと，
n + 1 に対する奇数のときの形 {a + (b - (√3/2)n)i} e(nπ/3) になる。 -/
theorem R_even (n : ℕ) (a b : ℝ) :
    R n ((a - 3 / 2 + (√3 / 2 * (n - 1) - b) * I) * e ((n + 2) / 3 * π)) =
      (a + (b - √3 / 2 * ((n + 1 : ℕ) - 1)) * I) * e (((n + 1 : ℕ) - 1) / 3 * π) := by
  rw [R_eq, map_mul, conj_e]
  simp only [map_add, map_sub, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    map_one, map_ofNat]
  push_cast
  have hA : e ((2 * n - 4) / 3 * π) * e (-((n + 2) / 3 * π)) = e ((n + 1 - 1) / 3 * π) := by
    rw [← e_add, show (2 * n - 4) / 3 * π + -((n + 2) / 3 * π) =
      (n + 1 - 1) / 3 * π + 2 * (-1 : ℤ) * π by push_cast; ring, e_add_two_pi_mul]
  have hB : e ((2 * n - 1) / 6 * π) = e ((n + 1 - 1) / 3 * π) * (√3 / 2 - I / 2) := by
    rw [show (2 * n - 1) / 6 * π = (n + 1 - 1) / 3 * π + -(π / 6) by ring,
      e_add, e_neg_pi_div_six]
  rw [hB]
  linear_combination (a - 3 / 2 - (√3 / 2 * (n - 1) - b) * I) * hA +
    e ((n + 1 - 1) / 3 * π) / 2 * sqrt3_sq

/-- (2) z₁ = a + bi，z_{n+1} = R_n(z_n) で定まる列の一般項は，n が奇数のとき
z_n = {a + (b - (√3/2)(n - 1))i} e((n - 1)π/3)，n が偶数のとき
z_n = {a - 3/2 + ((√3/2)(n - 1) - b)i} e((n + 2)π/3)。 -/
theorem part2 (a b : ℝ) (z : ℕ → ℂ) (h₁ : z 1 = a + b * I)
    (hrec : ∀ n ≥ 1, z (n + 1) = R n (z n)) :
    ∀ n ≥ 1,
      (Odd n → z n = (a + (b - √3 / 2 * (n - 1)) * I) * e ((n - 1) / 3 * π)) ∧
      (Even n → z n = (a - 3 / 2 + (√3 / 2 * (n - 1) - b) * I) * e ((n + 2) / 3 * π)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    simp [h₁, e_zero]
  | succ n hn ih =>
    rw [hrec n hn]
    rcases Nat.even_or_odd n with h | h
    · refine ⟨fun _ => ?_, fun h' => absurd h' (by simpa [Nat.even_add_one] using h)⟩
      rw [ih.2 h, R_even]
    · refine ⟨fun h' => absurd h' (by simpa [Nat.odd_add_one] using h), fun _ => ?_⟩
      rw [ih.1 h, R_odd]

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem04
