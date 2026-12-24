module

public import Mathlib
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Recurrence

/-!
# 東京理科大学 2026年度入試 理学部第一部 学部共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2026/SciCommon/Problem02/README.md)

数列 {a_n}，{b_n}（n = 1, 2, 3, …）を `a b : ℕ → ℝ` で表す。`a 0`，`b 0` は使わない。
-/

@[expose] public section

namespace NyushiMath.TUS.Y2026.SciCommon.Problem02

open Filter Topology Real

/-- 座標平面（ベクトルの大きさとなす角を使う）。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 数列 {a_n}，{b_n} の定義：a_1 = 1，b_1 = √3，n = 1, 2, 3, … に対して
a_{n+1} = (√6/4) a_n - (√2/4) b_n，b_{n+1} = (√2/4) a_n + (√6/4) b_n。 -/
def Seq (a b : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ b 1 = √3 ∧
    (∀ n ≥ 1, a (n + 1) = √6 / 4 * a n - √2 / 4 * b n) ∧
    ∀ n ≥ 1, b (n + 1) = √2 / 4 * a n + √6 / 4 * b n

/-- ベクトル c_n = (a_n, b_n)。 -/
def c (a b : ℕ → ℝ) (n : ℕ) : Plane := !₂[a n, b n]

/-- ベクトル d_n = c_{6n-5} + c_{6n-2}（n = 1, 2, 3, …。n ≧ 1 なので添字の引き算は切り捨てに
ならない）。 -/
def d (a b : ℕ → ℝ) (n : ℕ) : Plane := c a b (6 * n - 5) + c a b (6 * n - 2)

/-- √6 = √2 √3。 -/
theorem sqrt_six : √6 = √2 * √3 := by
  rw [← sqrt_mul (by norm_num)]
  norm_num

/-- |c_1| = 2。 -/
theorem norm_c_one {a b : ℕ → ℝ} (h : Seq a b) : ‖c a b 1‖ = 2 := by
  obtain ⟨ha, hb, _, _⟩ := h
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), NyushiMath.norm_sq_eq_fin_two]
  simp only [c, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb]
  linear_combination h3

/-- |c_{n+1}|² = (1/2)|c_n|²。 -/
theorem norm_c_succ_sq {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    ‖c a b (n + 1)‖ ^ 2 = 1 / 2 * ‖c a b n‖ ^ 2 := by
  obtain ⟨_, _, ha, hb⟩ := h
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  rw [NyushiMath.norm_sq_eq_fin_two, NyushiMath.norm_sq_eq_fin_two]
  simp only [c, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ha n hn, hb n hn]
  linear_combination (a n ^ 2 + b n ^ 2) / 16 * (h2 + h6)

/-- |c_{n+1}| = (1/√2)|c_n|。 -/
theorem norm_c_succ {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    ‖c a b (n + 1)‖ = 1 / √2 * ‖c a b n‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_c_succ_sq h hn, mul_pow, div_pow,
    sq_sqrt (by norm_num), one_pow]

/-- 2(1/√2)^{n-1} = 1/√(2^{n-3})（n ≧ 1）。 -/
theorem two_mul_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    2 * (1 / √2) ^ (n - 1) = 1 / √((2 : ℝ) ^ ((n : ℤ) - 3)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hexp : ((m + 1 : ℕ) : ℤ) - 3 = m - 2 := by push_cast; ring
  have hsqrt : √((2 : ℝ) ^ ((m : ℤ) - 2)) = √2 ^ m / 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity), ← sq, div_pow, ← pow_mul, mul_comm m 2, pow_mul, sq_sqrt (by norm_num)]
    norm_num
  rw [hexp, hsqrt, Nat.add_sub_cancel, one_div_pow, one_div_div, mul_one_div]

/-- (1) |c_n| = 1/√(2^{n-3})（指数 n - 3 は整数の引き算）。 -/
theorem part1 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    ‖c a b n‖ = 1 / √((2 : ℝ) ^ ((n : ℤ) - 3)) := by
  -- {|c_n|} は初項 2，公比 1/√2 の等比数列
  rw [NyushiMath.eq_mul_pow_of_succ_of_one_le (a := fun n ↦ ‖c a b n‖)
    (fun n hn ↦ norm_c_succ h hn) hn, norm_c_one h, two_mul_pow_eq hn]

/-- |c_n| > 0（(1) から）。 -/
theorem norm_c_pos {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) : 0 < ‖c a b n‖ := by
  rw [part1 h hn]
  positivity

/-- c_n・c_{n+1} = (√6/4)|c_n|²。 -/
theorem inner_c_succ {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    inner ℝ (c a b n) (c a b (n + 1)) = √6 / 4 * ‖c a b n‖ ^ 2 := by
  obtain ⟨_, _, ha, hb⟩ := h
  rw [NyushiMath.norm_sq_eq_fin_two, c, c, NyushiMath.vec_inner_fin_two, ha n hn, hb n hn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- (2) c_n と c_{n+1} のなす角は 30°。 -/
theorem part2 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    InnerProductGeometry.angle (c a b n) (c a b (n + 1)) = π / 6 := by
  have hpos := norm_c_pos h hn
  -- cos α = (√6/4)|c_n|² / (|c_n|・(1/√2)|c_n|) = √3/2
  have hcos : inner ℝ (c a b n) (c a b (n + 1)) / (‖c a b n‖ * ‖c a b (n + 1)‖) =
      cos (π / 6) := by
    have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    rw [inner_c_succ h hn, norm_c_succ h hn, cos_pi_div_six, sqrt_six]
    field_simp
    linear_combination 2 * h2
  rw [InnerProductGeometry.angle, hcos, arccos_cos (by positivity) (by linarith [pi_pos])]

/-- 漸化式を2回用いると a_{n+2} = (1/4)(a_n - √3 b_n)，b_{n+2} = (1/4)(√3 a_n + b_n)。 -/
theorem add_two_eq {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 2) = 1 / 4 * (a n - √3 * b n) ∧ b (n + 2) = 1 / 4 * (√3 * a n + b n) := by
  obtain ⟨_, _, ha, hb⟩ := h
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [ha (n + 1) (by omega), hb (n + 1) (by omega), ha n hn, hb n hn, sqrt_six]
  constructor
  · linear_combination (a n * (√3 ^ 2 - 1) - 2 * √3 * b n) / 16 * h2 + a n / 8 * h3
  · linear_combination (b n * (√3 ^ 2 - 1) + 2 * √3 * a n) / 16 * h2 + b n / 8 * h3

/-- c_n・c_{n+2} = (1/4)|c_n|²。 -/
theorem inner_c_add_two {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    inner ℝ (c a b n) (c a b (n + 2)) = 1 / 4 * ‖c a b n‖ ^ 2 := by
  obtain ⟨ha, hb⟩ := add_two_eq h hn
  rw [NyushiMath.norm_sq_eq_fin_two, c, c, NyushiMath.vec_inner_fin_two, ha, hb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- (3) c_n と c_{n+2} のなす角は 60°。 -/
theorem part3 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    InnerProductGeometry.angle (c a b n) (c a b (n + 2)) = π / 3 := by
  have hpos := norm_c_pos h hn
  -- cos β = (1/4)|c_n|² / (|c_n|・(1/√2)²|c_n|) = 1/2
  have hcos : inner ℝ (c a b n) (c a b (n + 2)) / (‖c a b n‖ * ‖c a b (n + 2)‖) =
      cos (π / 3) := by
    have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    rw [inner_c_add_two h hn, norm_c_succ h (by omega : 1 ≤ n + 1), norm_c_succ h hn,
      cos_pi_div_three]
    field_simp
    linear_combination 2 * h2
  rw [InnerProductGeometry.angle, hcos, arccos_cos (by positivity) (by linarith [pi_pos])]

/-- a_{n+3} = -(√2/4) b_n，b_{n+3} = (√2/4) a_n。 -/
theorem add_three_eq {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 3) = -(√2 / 4) * b n ∧ b (n + 3) = √2 / 4 * a n := by
  obtain ⟨ha₂, hb₂⟩ := add_two_eq h (by omega : 1 ≤ n + 1)
  obtain ⟨_, _, ha, hb⟩ := h
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [show n + 3 = n + 1 + 2 from rfl, ha₂, hb₂, ha n hn, hb n hn, sqrt_six]
  constructor
  · linear_combination -(√2 * b n) / 16 * h3
  · linear_combination √2 * a n / 16 * h3

/-- (4) c_{n+6} = -(1/8) c_n。 -/
theorem part4 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    c a b (n + 6) = -(1 / 8 : ℝ) • c a b n := by
  obtain ⟨ha₃, hb₃⟩ := add_three_eq h hn
  obtain ⟨ha₆, hb₆⟩ := add_three_eq h (by omega : 1 ≤ n + 3)
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [c, c, NyushiMath.vec_smul_fin_two, NyushiMath.vec_eq_iff_fin_two]
  rw [hb₃] at ha₆
  rw [ha₃] at hb₆
  constructor
  · linear_combination ha₆ - a n / 16 * h2
  · linear_combination hb₆ - b n / 16 * h2

/-- c_{6m+r} = (-1/8)^m c_r（r ≧ 1）。 -/
theorem c_six_mul_add {a b : ℕ → ℝ} (h : Seq a b) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    c a b (6 * m + r) = (-1 / 8 : ℝ) ^ m • c a b r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 6 * (m + 1) + r = 6 * m + r + 6 by ring, part4 h (by omega), ih, smul_smul, pow_succ']
    norm_num

/-- d_n = (-1/8)^{n-1} d_1。 -/
theorem d_eq {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    d a b n = (-1 / 8 : ℝ) ^ (n - 1) • d a b 1 := by
  rw [d, d, show 6 * n - 5 = 6 * (n - 1) + 1 by omega, show 6 * n - 2 = 6 * (n - 1) + 4 by omega,
    c_six_mul_add h le_rfl, c_six_mul_add h (by norm_num), ← smul_add]

/-- (5) n が 2 以上の自然数のとき，d_1 + … + d_n = (8/9)(1 - (-1/8)^n) d_1。 -/
theorem part5 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (_hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, d a b k = (8 / 9 * (1 - (-1 / 8) ^ n) : ℝ) • d a b 1 := by
  -- 初項 1，公比 -1/8 の等比数列の和
  have hsum : ∑ k ∈ Finset.Icc 1 n, (-1 / 8 : ℝ) ^ (k - 1) = 8 / 9 * (1 - (-1 / 8) ^ n) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    rw [geom_sum_eq (by norm_num)]
    ring
  rw [Finset.sum_congr rfl fun k hk ↦ d_eq h (Finset.mem_Icc.1 hk).1, ← Finset.sum_smul, hsum]

/-- |d_1| = 3√2/2。 -/
theorem norm_d_one {a b : ℕ → ℝ} (h : Seq a b) : ‖d a b 1‖ = 3 * √2 / 2 := by
  obtain ⟨ha₄, hb₄⟩ := add_three_eq h le_rfl
  obtain ⟨ha, hb, _, _⟩ := h
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hd : d a b 1 = !₂[1 - √2 / 4 * √3, √3 + √2 / 4] := by
    rw [show d a b 1 = c a b 1 + c a b (1 + 3) from rfl, c, c, NyushiMath.vec_add_fin_two,
      ha₄, hb₄, ha, hb, NyushiMath.vec_eq_iff_fin_two]
    constructor <;> ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hd, NyushiMath.norm_sq_eq_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (√3 ^ 2 / 16 - 35 / 16) * h2 + 9 / 8 * h3

/-- n → ∞ のとき (8/9)(1 - (-1/8)^n) → 8/9。 -/
theorem tendsto_coeff :
    Tendsto (fun n : ℕ ↦ (8 / 9 * (1 - (-1 / 8) ^ n) : ℝ)) atTop (𝓝 (8 / 9)) := by
  have hpow : Tendsto (fun n : ℕ ↦ (-1 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; norm_num)
  simpa using (hpow.const_sub 1).const_mul (8 / 9)

/-- (6) n → ∞ のとき |d_1 + … + d_n| は 4√2/3 に収束する。 -/
theorem part6 {a b : ℕ → ℝ} (h : Seq a b) :
    Tendsto (fun n ↦ ‖∑ k ∈ Finset.Icc 1 n, d a b k‖) atTop (𝓝 (4 * √2 / 3)) := by
  have hlim := (tendsto_coeff.smul_const (d a b 1)).norm
  rw [norm_smul, norm_d_one h, norm_of_nonneg (by norm_num),
    show 8 / 9 * (3 * √2 / 2) = 4 * √2 / 3 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [part5 h hn]

namespace Alt.Complex

/-- 複素数 γ_n = a_n + i b_n。複素数平面の点 γ_n の位置ベクトルが c_n。 -/
noncomputable def γ (a b : ℕ → ℝ) (n : ℕ) : ℂ := a n + b n * Complex.I

/-- 公比 w = (1/√2)(cos π/6 + i sin π/6)。w を掛けることは，原点のまわりの π/6 の回転と 1/√2 倍。 -/
noncomputable def w : ℂ := ((1 / √2 : ℝ) : ℂ) * (cos (π / 6) + sin (π / 6) * Complex.I)

/-- c_n は複素数 γ_n を座標平面のベクトルとみたもの。 -/
theorem c_eq_repr (a b : ℕ → ℝ) (n : ℕ) :
    c a b n = Complex.orthonormalBasisOneI.repr (γ a b n) := by
  rw [c, eq_comm, NyushiMath.eq_vec_iff_fin_two]
  simp [γ]

/-- |c_n| = |γ_n|。 -/
theorem norm_c_eq (a b : ℕ → ℝ) (n : ℕ) : ‖c a b n‖ = ‖γ a b n‖ := by
  rw [c_eq_repr, LinearIsometryEquiv.norm_map]

/-- γ_1 = 1 + √3 i = 2(cos π/3 + i sin π/3)。 -/
theorem γ_one {a b : ℕ → ℝ} (h : Seq a b) :
    γ a b 1 = ((2 : ℝ) : ℂ) * (cos (π / 3) + sin (π / 3) * Complex.I) := by
  rw [γ, h.1, h.2.1, cos_pi_div_three, sin_pi_div_three]
  push_cast
  ring

/-- w = √6/4 + (√2/4)i。 -/
theorem w_eq : w = (√6 / 4 : ℝ) + (√2 / 4 : ℝ) * Complex.I := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hinv : 1 / √2 = √2 / 2 := by
    field_simp
    exact h2.symm
  rw [w, hinv, cos_pi_div_six, sin_pi_div_six, sqrt_six]
  push_cast
  ring

/-- 漸化式から γ_{n+1} = w γ_n。 -/
theorem γ_succ {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    γ a b (n + 1) = w * γ a b n := by
  rw [γ, γ, h.2.2.1 n hn, h.2.2.2 n hn, w_eq]
  push_cast
  linear_combination -(√2 / 4 * b n : ℂ) * Complex.I_sq

/-- γ_{n+k} = w^k γ_n。 -/
theorem γ_add {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    γ a b (n + k) = w ^ k * γ a b n := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, γ_succ h (by omega), ih, pow_succ', mul_assoc]

/-- (1) 別解（複素数平面）：|c_n| = 1/√(2^{n-3})（指数 n - 3 は整数の引き算）。 -/
theorem part1 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    ‖c a b n‖ = 1 / √((2 : ℝ) ^ ((n : ℤ) - 3)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [norm_c_eq, γ_add h le_rfl, norm_mul, norm_pow, w, NyushiMath.norm_polar (by positivity),
    γ_one h, NyushiMath.norm_polar (by norm_num), ← two_mul_pow_eq hn, Nat.add_sub_cancel_left,
    mul_comm]

/-- γ_n ≠ 0（γ_1 ≠ 0 に 0 でない w を掛けていくから）。 -/
theorem γ_ne_zero {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) : γ a b n ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← norm_pos_iff, γ_add h le_rfl, norm_mul, norm_pow, w, NyushiMath.norm_polar (by positivity),
    γ_one h, NyushiMath.norm_polar (by norm_num)]
  positivity

/-- 0 ≦ θ ≦ π で γ_m = r(cos θ + i sin θ)γ_n（r > 0），つまり γ_m が γ_n を θ だけ回転して r 倍した
点なら，c_n と c_m のなす角は θ。 -/
theorem angle_c_eq {a b : ℕ → ℝ} (h : Seq a b) {n m : ℕ} (hn : 1 ≤ n) {r θ : ℝ} (hr : 0 < r)
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ π)
    (hz : γ a b m = (r : ℂ) * (cos θ + sin θ * Complex.I) * γ a b n) :
    InnerProductGeometry.angle (c a b n) (c a b m) = θ := by
  have hn₀ := γ_ne_zero h hn
  have hr₀ : (r : ℂ) * (cos θ + sin θ * Complex.I) ≠ 0 := by
    rw [← norm_pos_iff, NyushiMath.norm_polar hr.le]
    exact hr
  rw [c_eq_repr, c_eq_repr, InnerProductGeometry.angle_comm,
    ← LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.angle_map,
    Complex.angle_eq_abs_arg (by rw [hz]; exact mul_ne_zero hr₀ hn₀) hn₀, hz,
    mul_div_cancel_right₀ _ hn₀, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [pi_pos], hθ⟩, abs_of_nonneg hθ₀]

/-- (2) 別解（複素数平面）：c_n と c_{n+1} のなす角は 30°。 -/
theorem part2 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    InnerProductGeometry.angle (c a b n) (c a b (n + 1)) = π / 6 := by
  have hz := γ_add h hn 1
  rw [pow_one, w] at hz
  exact angle_c_eq h hn (by positivity) (by positivity) (by linarith [pi_pos]) hz

/-- (3) 別解（複素数平面）：c_n と c_{n+2} のなす角は 60°。 -/
theorem part3 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    InnerProductGeometry.angle (c a b n) (c a b (n + 2)) = π / 3 := by
  have hz := γ_add h hn 2
  rw [w, NyushiMath.polar_sq, show 2 * (π / 6) = π / 3 by ring] at hz
  exact angle_c_eq h hn (by positivity) (by positivity) (by linarith [pi_pos]) hz

/-- w⁶ = (1/√2)⁶(cos π + i sin π) = -1/8。 -/
theorem w_pow_six : w ^ 6 = -1 / 8 := by
  have h2 : (1 / √2) ^ 6 = 1 / 8 := by
    rw [one_div_pow, show √2 ^ 6 = (√2 ^ 2) ^ 3 by ring, sq_sqrt (by norm_num)]
    norm_num
  rw [w, NyushiMath.polar_pow, h2, show ((6 : ℕ) : ℝ) * (π / 6) = π by push_cast; ring, cos_pi,
    sin_pi]
  push_cast
  ring

/-- (4) 別解（複素数平面）：c_{n+6} = -(1/8) c_n。 -/
theorem part4 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    c a b (n + 6) = -(1 / 8 : ℝ) • c a b n := by
  rw [c_eq_repr, c_eq_repr, γ_add h hn, w_pow_six, ← map_smul, Complex.real_smul]
  push_cast
  ring_nf

/-- 複素数 δ_n = γ_{6n-5} + γ_{6n-2}。複素数平面の点 δ_n の位置ベクトルが d_n。 -/
noncomputable def δ (a b : ℕ → ℝ) (n : ℕ) : ℂ := γ a b (6 * n - 5) + γ a b (6 * n - 2)

/-- d_n は複素数 δ_n を座標平面のベクトルとみたもの。 -/
theorem d_eq_repr (a b : ℕ → ℝ) (n : ℕ) :
    d a b n = Complex.orthonormalBasisOneI.repr (δ a b n) := by
  rw [d, δ, c_eq_repr, c_eq_repr, map_add]

/-- δ_n = (w⁶)^{n-1} δ_1。 -/
theorem δ_eq {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (hn : 1 ≤ n) :
    δ a b n = (w ^ 6) ^ (n - 1) * δ a b 1 := by
  rw [δ, δ, show 6 * n - 5 = 1 + 6 * (n - 1) by omega, show 6 * n - 2 = 4 + 6 * (n - 1) by omega,
    γ_add h le_rfl, γ_add h (by norm_num), pow_mul, ← mul_add]

/-- (5) 別解（複素数平面）：n が 2 以上の自然数のとき，d_1 + … + d_n = (8/9)(1 - (-1/8)^n) d_1。 -/
theorem part5 {a b : ℕ → ℝ} (h : Seq a b) {n : ℕ} (_hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, d a b k = (8 / 9 * (1 - (-1 / 8) ^ n) : ℝ) • d a b 1 := by
  have hsum : ∑ k ∈ Finset.Icc 1 n, δ a b k =
      ((8 / 9 * (1 - (-1 / 8) ^ n) : ℝ) : ℂ) * δ a b 1 := by
    rw [Finset.sum_congr rfl fun k hk ↦ δ_eq h (Finset.mem_Icc.1 hk).1, ← Finset.sum_mul,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    rw [w_pow_six, geom_sum_eq (by norm_num)]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ d_eq_repr a b k, ← map_sum, hsum, d_eq_repr, ← map_smul,
    Complex.real_smul]

/-- |δ_1| = |1 + w³||γ_1| = |1 + i/(2√2)|・2 = 3√2/2。 -/
theorem norm_δ_one {a b : ℕ → ℝ} (h : Seq a b) : ‖δ a b 1‖ = 3 * √2 / 2 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hw : w ^ 3 = (√2 / 4 : ℝ) * Complex.I := by
    have h3 : (1 / √2) ^ 3 = √2 / 4 := by
      field_simp
      linear_combination -(√2 ^ 2 + 2) * h2
    rw [w, NyushiMath.polar_pow, h3, show ((3 : ℕ) : ℝ) * (π / 6) = π / 2 by push_cast; ring,
      cos_pi_div_two, sin_pi_div_two]
    push_cast
    ring
  have hδ : δ a b 1 = (1 + w ^ 3) * γ a b 1 := by
    rw [show δ a b 1 = γ a b 1 + γ a b (1 + 3) from rfl, γ_add h le_rfl]
    ring
  have hnorm : ‖1 + w ^ 3‖ = 3 * √2 / 4 := by
    rw [hw, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.I_re, Complex.add_im,
      Complex.one_im, Complex.im_ofReal_mul, Complex.I_im]
    linear_combination -1 / 2 * h2
  rw [hδ, norm_mul, hnorm, γ_one h, NyushiMath.norm_polar (by norm_num)]
  ring

/-- (6) 別解（複素数平面）：n → ∞ のとき |d_1 + … + d_n| は 4√2/3 に収束する。 -/
theorem part6 {a b : ℕ → ℝ} (h : Seq a b) :
    Tendsto (fun n ↦ ‖∑ k ∈ Finset.Icc 1 n, d a b k‖) atTop (𝓝 (4 * √2 / 3)) := by
  have hlim := (tendsto_coeff.smul_const (d a b 1)).norm
  rw [norm_smul, d_eq_repr, LinearIsometryEquiv.norm_map, norm_δ_one h, norm_of_nonneg
    (by norm_num), show 8 / 9 * (3 * √2 / 2) = 4 * √2 / 3 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [part5 h hn, d_eq_repr]

end Alt.Complex

end NyushiMath.TUS.Y2026.SciCommon.Problem02
