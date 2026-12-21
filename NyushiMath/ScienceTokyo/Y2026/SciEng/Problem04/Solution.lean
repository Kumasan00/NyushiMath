module

public import Mathlib
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.Recurrence
import NyushiMath.Lib.Trigonometric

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
  rw [← NyushiMath.cos_eq_cos_and_sin_eq_sin_iff, e, e, Complex.ext_iff]
  simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
    add_zero, add_im, mul_im, one_mul, zero_add]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, h₂.symm⟩⟩

/-- e(0) = 1。 -/
theorem e_zero : e 0 = 1 := by simp [e]

/-- e(-π) = -1。 -/
theorem e_neg_pi : e (-π) = -1 := by simp [e]

/-- e(-π/6) = √3/2 - i/2。 -/
theorem e_neg_pi_div_six : e (-(π / 6)) = √3 / 2 - I / 2 := by
  simp [e, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring

/-- e(π/2) = i。 -/
theorem e_pi_div_two : e (π / 2) = I := by simp [e]

/-- e(-π/2) = -i。 -/
theorem e_neg_pi_div_two : e (-(π / 2)) = -I := by simp [e]

/-- e(π/3) = 1/2 + (√3/2)i。 -/
theorem e_pi_div_three : e (π / 3) = 1 / 2 + √3 / 2 * I := by
  simp [e, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

/-- e(2π/3) = -1/2 + (√3/2)i。 -/
theorem e_two_pi_div_three : e (2 * π / 3) = -(1 / 2) + √3 / 2 * I := by
  rw [e, NyushiMath.cos_two_pi_div_three, NyushiMath.sin_two_pi_div_three]
  push_cast; ring

/-- (√3)² = 3（複素数として）。 -/
theorem sqrt3_sq : (√3 : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow]; simp

/-! ### 直線に関する対称移動 -/

/-- 平面の等長変換 f で直線 pq と点 z を移すと，z の対称点も f で移る。 -/
theorem reflection_line_map (f : ℂ ≃ᵃⁱ[ℝ] ℂ) (p q z : ℂ) :
    EuclideanGeometry.reflection line[ℝ, f p, f q] (f z) =
      f (EuclideanGeometry.reflection line[ℝ, p, q] z) := by
  have hmap : line[ℝ, f p, f q] =
      line[ℝ, p, q].map f.toAffineIsometry.toAffineMap := by
    rw [AffineSubspace.map_span, Set.image_pair]
    rfl
  rw [EuclideanGeometry.eq_reflection_of_eq_subspace hmap]
  exact EuclideanGeometry.reflection_map _ f.toAffineIsometry z

/-- 直線 pq と点 z を原点のまわりに θ 回転すると，z の対称点も θ 回転する。 -/
theorem reflection_line_rotate (θ : ℝ) (p q z : ℂ) :
    EuclideanGeometry.reflection line[ℝ, e θ * p, e θ * q] (e θ * z) =
      e θ * EuclideanGeometry.reflection line[ℝ, p, q] z :=
  reflection_line_map
    (rotation ⟨e θ, mem_sphere_zero_iff_norm.mpr (norm_e θ)⟩).toAffineIsometryEquiv p q z

/-- 直線 pq と点 z を c 平行移動すると，z の対称点も c 平行移動する。 -/
theorem reflection_line_translate (c p q z : ℂ) :
    EuclideanGeometry.reflection line[ℝ, p + c, q + c] (z + c) =
      EuclideanGeometry.reflection line[ℝ, p, q] z + c :=
  reflection_line_map (AffineIsometryEquiv.vaddConst ℝ c) p q z

/-- 直線 ℓ_2（点 (√3/2)i を通り虚軸に垂直な直線）に関して z と対称な点は，-(√3/2)i 平行移動して
共役をとり，(√3/2)i 平行移動して戻した点 conj(z - (√3/2)i) + (√3/2)i。 -/
theorem reflection_ℓ_two (z : ℂ) :
    EuclideanGeometry.reflection line[ℝ, e (π / 3), e (2 * π / 3)] z =
      conj (z - √3 / 2 * I) + √3 / 2 * I := by
  have h := reflection_line_translate (√3 / 2 * I) ((1 / 2 : ℝ) : ℂ) ((-(1 / 2) : ℝ) : ℂ)
    (z - √3 / 2 * I)
  rw [NyushiMath.reflection_real_axis (by norm_num), sub_add_cancel] at h
  rw [e_pi_div_three, e_two_pi_div_three, ← h]
  push_cast
  rfl

/-- ℓ_n は ℓ_2 を原点のまわりに (n - 2)π/3 回転した直線だから，
R_n(z) = e((n - 2)π/3) {conj(z e(-(n - 2)π/3) - (√3/2)i) + (√3/2)i}。 -/
theorem R_eq_rotate (n : ℕ) (z : ℂ) :
    R n z = e ((n - 2) / 3 * π) *
      (conj (z * e (-((n - 2) / 3 * π)) - √3 / 2 * I) + √3 / 2 * I) := by
  have hz : z = e ((n - 2) / 3 * π) * (z * e (-((n - 2) / 3 * π))) := by
    rw [mul_left_comm, ← e_add, add_neg_cancel, e_zero, mul_one]
  have h := reflection_line_rotate ((n - 2) / 3 * π) (e (π / 3)) (e (2 * π / 3))
    (z * e (-((n - 2) / 3 * π)))
  rw [← hz, reflection_ℓ_two, ← e_add, ← e_add,
    show ((n : ℝ) - 2) / 3 * π + π / 3 = (n - 1) / 3 * π by ring,
    show ((n : ℝ) - 2) / 3 * π + 2 * π / 3 = n / 3 * π by ring] at h
  exact h

/-- R_n(z) = e((2n - 4)π/3) z̄ + √3 e((2n - 1)π/6)。 -/
theorem R_eq (n : ℕ) (z : ℂ) :
    R n z = e ((2 * n - 4) / 3 * π) * conj z + √3 * e ((2 * n - 1) / 6 * π) := by
  rw [R_eq_rotate, show (2 * n - 4) / 3 * π = (n - 2) / 3 * π + (n - 2) / 3 * π by ring,
    show (2 * n - 1) / 6 * π = (n - 2) / 3 * π + π / 2 by ring, e_add, e_add, e_pi_div_two]
  simp only [map_sub, map_mul, map_div₀, conj_e, neg_neg, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  ring

/-- e(α) z̄ + √3 e(β) = e(θ₁) z̄ + √3 e(θ₂) がすべての z で成り立つのは，θ₁ と α，θ₂ と β の差が
それぞれ 2π の整数倍のとき。 -/
theorem forall_conj_eq_iff (α β θ₁ θ₂ : ℝ) :
    (∀ z, e α * conj z + √3 * e β = e θ₁ * conj z + √3 * e θ₂) ↔
      ∃ k₁ k₂ : ℤ, θ₁ = α + 2 * k₁ * π ∧ θ₂ = β + 2 * k₂ * π := by
  constructor
  · intro h
    -- z = 0, 1 を代入して e(θ₂), e(θ₁) を決める
    have h0 := h 0
    have h1 := h 1
    simp only [map_zero, mul_zero, zero_add, map_one, mul_one] at h0 h1
    have hs : (√3 : ℂ) ≠ 0 := by simp
    have h2 : e θ₂ = e β := (mul_left_cancel₀ hs h0).symm
    rw [h2] at h1
    have h3 : e θ₁ = e α := (add_right_cancel h1).symm
    obtain ⟨k₁, hk₁⟩ := (e_eq_e_iff _ _).mp h3
    obtain ⟨k₂, hk₂⟩ := (e_eq_e_iff _ _).mp h2
    exact ⟨k₁, k₂, hk₁, hk₂⟩
  · rintro ⟨k₁, k₂, rfl, rfl⟩ z
    rw [e_add_two_pi_mul, e_add_two_pi_mul]

/-- (1) R_n(z) = e(θ₁) z̄ + √3 e(θ₂) がすべての z で成り立つのは，
θ₁ = (2n - 4)π/3 + 2k₁π，θ₂ = (2n - 1)π/6 + 2k₂π（k₁, k₂ は整数）のとき。 -/
theorem part1 (n : ℕ) (_hn : 0 < n) (θ₁ θ₂ : ℝ) :
    (∀ z, R n z = e θ₁ * conj z + √3 * e θ₂) ↔
      ∃ k₁ k₂ : ℤ, θ₁ = (2 * n - 4) / 3 * π + 2 * k₁ * π ∧
        θ₂ = (2 * n - 1) / 6 * π + 2 * k₂ * π := by
  simp only [R_eq]
  exact forall_conj_eq_iff _ _ θ₁ θ₂

/-! ### 2つおきの関係 -/

/-- R_n，R_{n+1} の順に移すと，
R_{n+1}(R_n(z)) = e(2π/3) z + √3 e((2n - 1)π/6)。 -/
theorem R_succ_R (n : ℕ) (z : ℂ) :
    R (n + 1) (R n z) = e (2 * π / 3) * z + √3 * e ((2 * n - 1) / 6 * π) := by
  rw [R_eq, R_eq]
  simp only [map_add, map_mul, conj_e, Complex.conj_conj, Complex.conj_ofReal]
  push_cast
  have h1 : e ((2 * (n + 1) - 4) / 3 * π) * e (-((2 * n - 4) / 3 * π)) = e (2 * π / 3) := by
    rw [← e_add]; ring_nf
  have h2 : e ((2 * (n + 1) - 4) / 3 * π) * e (-((2 * n - 1) / 6 * π)) =
      e ((2 * n - 1) / 6 * π) * e (-(π / 3)) := by
    rw [← e_add, ← e_add]; ring_nf
  have h3 : e ((2 * (n + 1) - 1) / 6 * π) = e ((2 * n - 1) / 6 * π) * e (π / 3) := by
    rw [← e_add]; ring_nf
  -- e(-π/3) + e(π/3) = 1
  have h4 : e (-(π / 3)) + e (π / 3) = 1 := by
    rw [← conj_e, e_pi_div_three]
    simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_one]
    ring
  linear_combination z * h1 + √3 * h2 + √3 * h3 + √3 * e ((2 * n - 1) / 6 * π) * h4

/-- w_n = e(-nπ/3) z_n とおくと w_{n+2} = w_n + √3 e(-5π/6)。 -/
theorem w_add_two (z : ℕ → ℂ) (hrec : ∀ n ≥ 1, z (n + 1) = R n (z n)) (n : ℕ) (hn : 1 ≤ n) :
    e (-((n + 2 : ℕ) / 3 * π)) * z (n + 2) = e (-(n / 3 * π)) * z n + √3 * e (-(5 * π / 6)) := by
  rw [hrec (n + 1) (by omega), hrec n hn, R_succ_R]
  push_cast
  have h1 : e (-((n + 2) / 3 * π)) * e (2 * π / 3) = e (-(n / 3 * π)) := by
    rw [← e_add]; ring_nf
  have h2 : e (-((n + 2) / 3 * π)) * e ((2 * n - 1) / 6 * π) = e (-(5 * π / 6)) := by
    rw [← e_add]; ring_nf
  linear_combination z n * h1 + √3 * h2

/-- w_{n+2} = w_n + d なら，w_k から2つおきにとった列は公差 d の等差数列で，w_{k+2m} = w_k + md。 -/
theorem eq_add_mul_of_add_two (w : ℕ → ℂ) (d : ℂ) (h : ∀ n ≥ 1, w (n + 2) = w n + d)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ) : w (k + 2 * m) = w k + m * d := by
  simpa using NyushiMath.eq_add_mul_of_succ (a := fun m ↦ w (k + 2 * m))
    (fun m ↦ by rw [show k + 2 * (m + 1) = k + 2 * m + 2 by ring]; exact h _ (by omega)) m

/-- z_{k+2m} = e((k + 2m)π/3) {e(-kπ/3) z_k + m√3 e(-5π/6)}。 -/
theorem z_add_two_mul (z : ℕ → ℂ) (hrec : ∀ n ≥ 1, z (n + 1) = R n (z n)) (k : ℕ) (hk : 1 ≤ k)
    (m : ℕ) :
    z (k + 2 * m) = e ((k + 2 * m : ℕ) / 3 * π) *
      (e (-(k / 3 * π)) * z k + m * (√3 * e (-(5 * π / 6)))) := by
  rw [← eq_add_mul_of_add_two (fun n => e (-(n / 3 * π)) * z n) _ (w_add_two z hrec) k hk m,
    ← mul_assoc, ← e_add, add_neg_cancel, e_zero, one_mul]

/-- (2) z₁ = a + bi，z_{n+1} = R_n(z_n) で定まる列の一般項は，n が奇数のとき
z_n = {a + (b - (√3/2)(n - 1))i} e((n - 1)π/3)，n が偶数のとき
z_n = {a - 3/2 + ((√3/2)(n - 1) - b)i} e((n + 2)π/3)。 -/
theorem part2 (a b : ℝ) (z : ℕ → ℂ) (h₁ : z 1 = a + b * I)
    (hrec : ∀ n ≥ 1, z (n + 1) = R n (z n)) :
    ∀ n ≥ 1,
      (Odd n → z n = (a + (b - √3 / 2 * (n - 1)) * I) * e ((n - 1) / 3 * π)) ∧
      (Even n → z n = (a - 3 / 2 + (√3 / 2 * (n - 1) - b) * I) * e ((n + 2) / 3 * π)) := by
  intro n hn
  constructor
  · -- n = 1 + 2m：w₁ = e(-π/3)(a + bi) から
    rintro ⟨m, rfl⟩
    rw [add_comm (2 * m) 1, z_add_two_mul z hrec 1 le_rfl m, h₁]
    push_cast
    have h1 : e ((1 + 2 * m) / 3 * π) * e (-(1 / 3 * π)) = e ((1 + 2 * m - 1) / 3 * π) := by
      rw [← e_add]; ring_nf
    have h2 : e ((1 + 2 * m) / 3 * π) * e (-(5 * π / 6)) = e ((1 + 2 * m - 1) / 3 * π) * -I := by
      rw [← e_neg_pi_div_two, ← e_add, ← e_add]; ring_nf
    linear_combination (a + b * I) * h1 + m * √3 * h2
  · -- n = 2 + 2m：w₂ = e(-2π/3) z₂，z₂ = R₁(z₁) から
    rintro ⟨m, hm⟩
    obtain ⟨m, rfl⟩ : ∃ l, n = 2 + 2 * l := ⟨m - 1, by omega⟩
    rw [z_add_two_mul z hrec 2 (by norm_num) m, hrec 1 le_rfl, h₁, R_eq]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    have h1 : e ((2 + 2 * m) / 3 * π) * (e (-(2 / 3 * π)) * e ((2 * 1 - 4) / 3 * π)) =
        e ((2 + 2 * m + 2) / 3 * π) := by
      rw [← e_add, ← e_add, ← e_add_two_pi_mul _ 1]; push_cast; ring_nf
    have h2 : e ((2 + 2 * m) / 3 * π) * (e (-(2 / 3 * π)) * e ((2 * 1 - 1) / 6 * π)) =
        e ((2 + 2 * m + 2) / 3 * π) * -(√3 / 2 - I / 2) := by
      rw [← e_neg_pi_div_six, ← neg_one_mul (e (-(π / 6))), ← e_neg_pi, ← e_add, ← e_add, ← e_add,
        ← e_add]
      ring_nf
    have h3 : e ((2 + 2 * m) / 3 * π) * e (-(5 * π / 6)) = e ((2 + 2 * m + 2) / 3 * π) * I := by
      rw [← e_pi_div_two, ← e_add, ← e_add, ← e_add_two_pi_mul _ 1]; push_cast; ring_nf
    linear_combination (a - b * I) * h1 + √3 * h2 + m * √3 * h3 -
      e ((2 + 2 * m + 2) / 3 * π) / 2 * sqrt3_sq

/-! ### 別解 -/

namespace Alt.ChordReflection

/-- e(π/6) = √3/2 + i/2。 -/
theorem e_pi_div_six : e (π / 6) = √3 / 2 + I / 2 := by
  simp [e, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring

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

/-- 単位円上の2点 e((n - 1)π/3)，e(nπ/3) を通る直線に関する対称点として，
R_n(z) = e((2n - 4)π/3) z̄ + √3 e((2n - 1)π/6)。 -/
theorem R_eq (n : ℕ) (z : ℂ) :
    R n z = e ((2 * n - 4) / 3 * π) * conj z + √3 * e ((2 * n - 1) / 6 * π) := by
  have hR : R n z = e ((n - 1) / 3 * π) + e (n / 3 * π) -
      e ((n - 1) / 3 * π) * e (n / 3 * π) * conj z :=
    NyushiMath.reflection_line_unit (norm_e _) (norm_e _) (e_ne_e_ℓ n) z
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

/-- (1) 別解（2点を通る直線に関する対称移動の公式）：R_n(z) = e(θ₁) z̄ + √3 e(θ₂) がすべての z で
成り立つのは，θ₁ = (2n - 4)π/3 + 2k₁π，θ₂ = (2n - 1)π/6 + 2k₂π（k₁, k₂ は整数）のとき。 -/
theorem part1 (n : ℕ) (_hn : 0 < n) (θ₁ θ₂ : ℝ) :
    (∀ z, R n z = e θ₁ * conj z + √3 * e θ₂) ↔
      ∃ k₁ k₂ : ℤ, θ₁ = (2 * n - 4) / 3 * π + 2 * k₁ * π ∧
        θ₂ = (2 * n - 1) / 6 * π + 2 * k₂ * π := by
  simp only [R_eq]
  exact forall_conj_eq_iff _ _ θ₁ θ₂

end Alt.ChordReflection

namespace Alt.Induction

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

/-- (2) 別解（一般項の推測と帰納法）：z₁ = a + bi，z_{n+1} = R_n(z_n) で定まる列の一般項は，n が奇数のとき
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

end Alt.Induction

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem04
