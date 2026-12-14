module

public import Mathlib

/-!
# 九州大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.LateScience.Problem05

open Complex Filter Topology

/-- f(z) の定義域：√3(i - 1)z ≠ -(7 + i) となる複素数 z 全体。 -/
def Dom : Set ℂ := {z | (√3 : ℂ) * (I - 1) * z ≠ -(7 + I)}

/-- f(z) = ((5 + 3i)z + √3(i - 1))/(√3(i - 1)z + 7 + i)（z ∈ `Dom` でだけ使う）。 -/
noncomputable def f (z : ℂ) : ℂ :=
  ((5 + 3 * I) * z + √3 * (I - 1)) / (√3 * (I - 1) * z + 7 + I)

/-- (1) の対象：定義域のすべての z に対し，右辺 ((1 + 3λ)z + √3(λ - 1))/(√3(λ - 1)z + 3 + λ) が
定まり（分母 ≠ 0），f(z) と等しくなる複素数 λ 全体。 -/
def lambdaSet : Set ℂ :=
  {l | ∀ z ∈ Dom, (√3 : ℂ) * (l - 1) * z + 3 + l ≠ 0 ∧
    f z = ((1 + 3 * l) * z + √3 * (l - 1)) / (√3 * (l - 1) * z + 3 + l)}

/-- √3 · √3 = 3（複素数として）。 -/
theorem sqrt3_mul_sqrt3 : (√3 : ℂ) * √3 = 3 := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- √3 ≠ 0（複素数として）。 -/
theorem sqrt3_ne_zero : (√3 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'

/-- 7 + i ≠ 0。 -/
theorem seven_add_I_ne_zero : (7 + I : ℂ) ≠ 0 := by
  intro h
  have := congrArg re h
  norm_num at this

/-- z = 0 は f の定義域にある。 -/
theorem zero_mem_Dom : (0 : ℂ) ∈ Dom := by
  simp only [Dom, Set.mem_ofPred_eq, mul_zero, ne_eq, zero_eq_neg]
  exact seven_add_I_ne_zero

/-- z = 0 を代入した等式 √3(i - 1)/(7 + i) = √3(λ - 1)/(3 + λ) から λ = (1 + i)/2。 -/
theorem eq_of_zero {l : ℂ} (hl : 3 + l ≠ 0)
    (h : (√3 : ℂ) * (I - 1) / (7 + I) = √3 * (l - 1) / (3 + l)) : l = (1 + I) / 2 := by
  rw [div_eq_div_iff seven_add_I_ne_zero hl, mul_assoc, mul_assoc] at h
  have h' := mul_left_cancel₀ sqrt3_ne_zero h
  linear_combination (-1 / 8 : ℂ) * h'

/-- λ = (1 + i)/2 のとき，右辺の分子・分母はそれぞれ f の分子・分母の 1/2 で，
右辺は f(z) に等しい。 -/
theorem f_eq_lambda₁ {z : ℂ} (hz : z ∈ Dom) :
    (√3 : ℂ) * ((1 + I) / 2 - 1) * z + 3 + (1 + I) / 2 ≠ 0 ∧
      f z = ((1 + 3 * ((1 + I) / 2)) * z + √3 * ((1 + I) / 2 - 1)) /
        (√3 * ((1 + I) / 2 - 1) * z + 3 + (1 + I) / 2) := by
  have hz' : (√3 : ℂ) * (I - 1) * z + 7 + I ≠ 0 := by
    intro h
    exact hz (by linear_combination h)
  have hd : (√3 : ℂ) * ((1 + I) / 2 - 1) * z + 3 + (1 + I) / 2 =
      (√3 * (I - 1) * z + 7 + I) / 2 := by ring
  have hn : (1 + 3 * ((1 + I) / 2)) * z + √3 * ((1 + I) / 2 - 1) =
      ((5 + 3 * I) * z + √3 * (I - 1)) / 2 := by ring
  refine ⟨by rw [hd]; exact div_ne_zero hz' two_ne_zero, ?_⟩
  rw [hd, hn, div_div_div_cancel_right₀ two_ne_zero]
  rfl

/-- (1) λ₁ = (1 + i)/2：条件を満たす λ はただ1つで，(1 + i)/2 である。 -/
theorem part1 : lambdaSet = {(1 + I) / 2} := by
  ext l
  rw [Set.mem_singleton_iff]
  constructor
  · intro hl
    obtain ⟨hd, he⟩ := hl 0 zero_mem_Dom
    simp only [mul_zero, zero_add] at hd he
    refine eq_of_zero hd ?_
    rw [← he]
    simp [f]
  · rintro rfl z hz
    exact f_eq_lambda₁ hz

/-- (2) の不等式：|z| = |λ₁| となるすべての複素数 z に対し |3 + z^m| > |√3(z^m - 1)|
（(1) の λ₁ = (1 + i)/2 を代入）。 -/
def IneqHolds (m : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = ‖(1 + I) / 2‖ → ‖(√3 : ℂ) * (z ^ m - 1)‖ < ‖3 + z ^ m‖

/-- 複素数 w に対し |3 + w|² - |√3(w - 1)|² = 2(3 + 6 Re w - |w|²)。 -/
theorem norm_sq_sub_norm_sq (w : ℂ) :
    ‖3 + w‖ ^ 2 - ‖(√3 : ℂ) * (w - 1)‖ ^ 2 = 2 * (3 + 6 * w.re - ‖w‖ ^ 2) := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]
  norm_num
  ring

/-- |√3(w - 1)| < |3 + w| となるのは 3 + 6 Re w - |w|² > 0 のとき，かつそのときに限る。 -/
theorem norm_lt_iff (w : ℂ) :
    ‖(√3 : ℂ) * (w - 1)‖ < ‖3 + w‖ ↔ 0 < 3 + 6 * w.re - ‖w‖ ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> linarith [norm_sq_sub_norm_sq w]

/-- |λ₁|² = |(1 + i)/2|² = 1/2。 -/
theorem norm_lambda₁_sq : ‖(1 + I) / 2‖ ^ 2 = 1 / 2 := by
  rw [Complex.sq_norm, normSq_apply]
  norm_num

/-- |w|² ≤ 1/8 ならば 3 + 6 Re w - |w|² > 0（Re w ≥ -|w| > -23/48 による）。 -/
theorem pos_of_norm_sq_le {w : ℂ} (hw : ‖w‖ ^ 2 ≤ 1 / 8) : 0 < 3 + 6 * w.re - ‖w‖ ^ 2 := by
  have hre : -‖w‖ ≤ w.re := (abs_le.1 (abs_re_le_norm w)).1
  nlinarith [norm_nonneg w]

/-- |z| = |λ₁| のとき |z^m|² = (1/2)^m。 -/
theorem norm_pow_sq {z : ℂ} (hz : ‖z‖ = ‖(1 + I) / 2‖) (m : ℕ) : ‖z ^ m‖ ^ 2 = (1 / 2) ^ m := by
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, hz, norm_lambda₁_sq]

/-- m = 3 のとき不等式が成り立つ：|z^3|² = 1/8 だから。 -/
theorem ineqHolds_three : IneqHolds 3 := by
  intro z hz
  rw [norm_lt_iff]
  apply pos_of_norm_sq_le
  rw [norm_pow_sq hz]
  norm_num

/-- m = 1 のとき不等式は成り立たない：z = -(1 + i)/2 では 3 + 6 Re z - |z|² = -1/2。 -/
theorem not_ineqHolds_one : ¬IneqHolds 1 := by
  intro h
  have := (norm_lt_iff _).1 (h (-((1 + I) / 2)) (norm_neg _))
  rw [pow_one, norm_neg, norm_lambda₁_sq] at this
  norm_num at this

/-- m = 2 のとき不等式は成り立たない：z = (√2/2)i では z² = -1/2 で
3 + 6 Re z² - |z²|² = -1/4。 -/
theorem not_ineqHolds_two : ¬IneqHolds 2 := by
  intro h
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsq : (((√2 : ℝ) : ℂ) / 2 * I) ^ 2 = -1 / 2 := by
    linear_combination (I ^ 2 / 4) * h2 + (1 / 2) * I_sq
  have hn : ‖((√2 : ℝ) : ℂ) / 2 * I‖ = ‖(1 + I) / 2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_lambda₁_sq, ← norm_pow, hsq]
    norm_num
  have := (norm_lt_iff _).1 (h _ hn)
  rw [hsq] at this
  norm_num at this

/-- (2) 不等式が成り立つ最小の自然数 m は 3。 -/
theorem part2 : IsLeast {m : ℕ | 0 < m ∧ IneqHolds m} 3 := by
  refine ⟨⟨by norm_num, ineqHolds_three⟩, ?_⟩
  rintro m ⟨hm, hineq⟩
  by_contra hlt
  push Not at hlt
  interval_cases m
  · exact not_ineqHolds_one hineq
  · exact not_ineqHolds_two hineq

/-- (3) の数列 z₀，z₁，z₂，…：z₀ = z で，各 n について z_n は f の定義域にあり，
z_{n+1} = f(z_n)。 -/
def IsSeq (z : ℂ) (zs : ℕ → ℂ) : Prop :=
  zs 0 = z ∧ ∀ n, zs n ∈ Dom ∧ zs (n + 1) = f (zs n)

/-- w = λ₁ⁿ は 3 + 6 Re w - |w|² > 0 を満たす（n = 0, 1, 2 は直接計算，n ≥ 3 は |w|² ≤ 1/8）。 -/
theorem pos_lambda₁_pow (n : ℕ) :
    0 < 3 + 6 * (((1 + I) / 2) ^ n).re - ‖((1 + I) / 2) ^ n‖ ^ 2 := by
  match n with
  | 0 => norm_num
  | 1 =>
    rw [pow_one, norm_lambda₁_sq]
    norm_num
  | 2 =>
    have h : ((1 + I) / 2) ^ 2 = I / 2 := by linear_combination (1 / 4 : ℂ) * I_sq
    rw [h, Complex.sq_norm, normSq_apply]
    norm_num
  | n + 3 =>
    apply pos_of_norm_sq_le
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, norm_lambda₁_sq, pow_add]
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith

/-- |z| = 1 のとき，すべての n で √3(λ₁ⁿ - 1)z + 3 + λ₁ⁿ ≠ 0
（|√3(λ₁ⁿ - 1)z| = |√3(λ₁ⁿ - 1)| < |3 + λ₁ⁿ| による）。 -/
theorem denom_ne_zero {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    (√3 : ℂ) * (((1 + I) / 2) ^ n - 1) * z + 3 + ((1 + I) / 2) ^ n ≠ 0 := by
  have hlt := (norm_lt_iff _).2 (pos_lambda₁_pow n)
  intro h
  have h' : 3 + ((1 + I) / 2) ^ n = -((√3 : ℂ) * (((1 + I) / 2) ^ n - 1) * z) := by
    linear_combination h
  rw [h', norm_neg, norm_mul _ z, hz, mul_one] at hlt
  exact lt_irrefl _ hlt

/-- 1次分数変換の合成（分子）：N(μ) = (1 + 3μ)z + √3(μ - 1)，D(μ) = √3(μ - 1)z + 3 + μ と
おくと (5 + 3i)N(μ) + √3(i - 1)D(μ) = 8N(λ₁μ)。 -/
theorem comp_numer (μ z : ℂ) :
    (5 + 3 * I) * ((1 + 3 * μ) * z + √3 * (μ - 1)) + √3 * (I - 1) * (√3 * (μ - 1) * z + 3 + μ) =
      8 * ((1 + 3 * ((1 + I) / 2 * μ)) * z + √3 * ((1 + I) / 2 * μ - 1)) := by
  linear_combination ((I - 1) * (μ - 1) * z) * sqrt3_mul_sqrt3

/-- 1次分数変換の合成（分母）：√3(i - 1)N(μ) + (7 + i)D(μ) = 8D(λ₁μ)。 -/
theorem comp_denom (μ z : ℂ) :
    √3 * (I - 1) * ((1 + 3 * μ) * z + √3 * (μ - 1)) + (7 + I) * (√3 * (μ - 1) * z + 3 + μ) =
      8 * (√3 * ((1 + I) / 2 * μ - 1) * z + 3 + (1 + I) / 2 * μ) := by
  linear_combination ((I - 1) * (μ - 1)) * sqrt3_mul_sqrt3

/-- D(μ) ≠ 0，D(λ₁μ) ≠ 0 のとき，u = N(μ)/D(μ) は f の定義域にあり，f(u) = N(λ₁μ)/D(λ₁μ)。 -/
theorem f_comp {μ z : ℂ} (hd : (√3 : ℂ) * (μ - 1) * z + 3 + μ ≠ 0)
    (hd' : (√3 : ℂ) * ((1 + I) / 2 * μ - 1) * z + 3 + (1 + I) / 2 * μ ≠ 0) :
    ((1 + 3 * μ) * z + √3 * (μ - 1)) / (√3 * (μ - 1) * z + 3 + μ) ∈ Dom ∧
      f (((1 + 3 * μ) * z + √3 * (μ - 1)) / (√3 * (μ - 1) * z + 3 + μ)) =
        ((1 + 3 * ((1 + I) / 2 * μ)) * z + √3 * ((1 + I) / 2 * μ - 1)) /
          (√3 * ((1 + I) / 2 * μ - 1) * z + 3 + (1 + I) / 2 * μ) := by
  set N := (1 + 3 * μ) * z + √3 * (μ - 1)
  set D := (√3 : ℂ) * (μ - 1) * z + 3 + μ
  have hden : (√3 : ℂ) * (I - 1) * (N / D) + 7 + I =
      8 * (√3 * ((1 + I) / 2 * μ - 1) * z + 3 + (1 + I) / 2 * μ) / D := by
    rw [← comp_denom μ z]
    field_simp
    simp only [N, D]
    ring
  have hden0 : (√3 : ℂ) * (I - 1) * (N / D) + 7 + I ≠ 0 := by
    rw [hden]
    exact div_ne_zero (mul_ne_zero (by norm_num) hd') hd
  refine ⟨fun h ↦ hden0 (by linear_combination h), ?_⟩
  have hnum : (5 + 3 * I) * (N / D) + √3 * (I - 1) =
      8 * ((1 + 3 * ((1 + I) / 2 * μ)) * z + √3 * ((1 + I) / 2 * μ - 1)) / D := by
    rw [← comp_numer μ z]
    field_simp
    simp only [N, D]
    ring
  unfold f
  rw [add_assoc, ← add_assoc _ 7 I, hnum, hden, div_div_div_cancel_right₀ hd,
    mul_div_mul_left _ _ (by norm_num : (8 : ℂ) ≠ 0)]

/-- |z| = 1 のとき，z_n = N(λ₁ⁿ)/D(λ₁ⁿ) で定まる数列は (3) の条件を満たす。 -/
theorem isSeq_formula {z : ℂ} (hz : ‖z‖ = 1) :
    IsSeq z fun n ↦ ((1 + 3 * ((1 + I) / 2) ^ n) * z + √3 * (((1 + I) / 2) ^ n - 1)) /
      (√3 * (((1 + I) / 2) ^ n - 1) * z + 3 + ((1 + I) / 2) ^ n) := by
  refine ⟨?_, fun n ↦ ?_⟩
  · have : (√3 : ℂ) * (((1 + I) / 2) ^ 0 - 1) * z + 3 + ((1 + I) / 2) ^ 0 = 4 := by ring
    beta_reduce
    rw [this]
    ring
  · have hd' := denom_ne_zero hz (n + 1)
    beta_reduce
    rw [pow_succ'] at hd' ⊢
    obtain ⟨hdom, hf⟩ := f_comp (denom_ne_zero hz n) hd'
    exact ⟨hdom, hf.symm⟩

/-- |z| = 1 のとき，(3) の数列が定まる（各 z_n が f の定義域にある）。 -/
theorem exists_isSeq {z : ℂ} (hz : ‖z‖ = 1) : ∃ zs, IsSeq z zs := by
  exact ⟨_, isSeq_formula hz⟩

/-- (3) |z| = 1 のとき，z₂ = ((2 + 3i)z + √3(i - 2))/(√3(i - 2)z + 6 + i) であり，
すべての n で z_n = ((1 + 3λ₁ⁿ)z + √3(λ₁ⁿ - 1))/(√3(λ₁ⁿ - 1)z + 3 + λ₁ⁿ)
（(1) の λ₁ = (1 + i)/2 を代入）。どちらも右辺の分母は 0 でない。 -/
theorem part3 {z : ℂ} (hz : ‖z‖ = 1) {zs : ℕ → ℂ} (h : IsSeq z zs) :
    ((√3 : ℂ) * (I - 2) * z + 6 + I ≠ 0 ∧
      zs 2 = ((2 + 3 * I) * z + √3 * (I - 2)) / (√3 * (I - 2) * z + 6 + I)) ∧
      ∀ n : ℕ, (√3 : ℂ) * (((1 + I) / 2) ^ n - 1) * z + 3 + ((1 + I) / 2) ^ n ≠ 0 ∧
        zs n = ((1 + 3 * ((1 + I) / 2) ^ n) * z + √3 * (((1 + I) / 2) ^ n - 1)) /
          (√3 * (((1 + I) / 2) ^ n - 1) * z + 3 + ((1 + I) / 2) ^ n) := by
  -- 数学的帰納法で z_n = N(λ₁ⁿ)/D(λ₁ⁿ)
  have hform : ∀ n : ℕ, zs n = ((1 + 3 * ((1 + I) / 2) ^ n) * z + √3 * (((1 + I) / 2) ^ n - 1)) /
      (√3 * (((1 + I) / 2) ^ n - 1) * z + 3 + ((1 + I) / 2) ^ n) := by
    intro n
    induction n with
    | zero => exact h.1.trans (isSeq_formula hz).1.symm
    | succ n ih =>
      rw [(h.2 n).2, ih]
      exact ((isSeq_formula hz).2 n).2.symm
  refine ⟨?_, fun n ↦ ⟨denom_ne_zero hz n, hform n⟩⟩
  -- n = 2 では λ₁² = i/2
  have hl2 : ((1 + I) / 2) ^ 2 = I / 2 := by linear_combination (1 / 4 : ℂ) * I_sq
  have hd2 := denom_ne_zero hz 2
  rw [hl2] at hd2
  have hden : (√3 : ℂ) * (I - 2) * z + 6 + I ≠ 0 := fun h ↦ hd2 (by linear_combination h / 2)
  refine ⟨hden, ?_⟩
  rw [hform 2, hl2, div_eq_div_iff hd2 hden]
  ring

/-- |z| = 1 のとき 3 - √3z ≠ 0（|√3z| = √3 ≠ 3）。 -/
theorem three_sub_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : (3 : ℂ) - √3 * z ≠ 0 := by
  intro h
  have h' : (√3 : ℂ) * z = 3 := by linear_combination -h
  have := congrArg norm h'
  rw [norm_mul, hz, mul_one, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)] at this
  norm_num at this

/-- |λ₁| = 1/√2 < 1 だから λ₁ⁿ → 0。 -/
theorem tendsto_lambda₁_pow : Tendsto (fun n : ℕ ↦ ((1 + I) / 2) ^ n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_lambda₁_sq]
  norm_num

/-- |z| = 1 のとき，N(μ)/D(μ) で μ = 0 とした値は (z - √3)/(3 - √3z) = -1/√3。 -/
theorem value_at_zero {z : ℂ} (hz : ‖z‖ = 1) :
    ((1 + 3 * 0) * z + √3 * (0 - 1)) / (√3 * (0 - 1) * z + 3 + 0) = ((-1 / √3 : ℝ) : ℂ) := by
  have h3 := three_sub_ne_zero hz
  rw [div_eq_iff fun h ↦ h3 (by linear_combination h)]
  push_cast
  field_simp [sqrt3_ne_zero]
  linear_combination (-1 : ℂ) * sqrt3_mul_sqrt3

/-- (4) |z| = 1 のとき，z_n の実部 r_n は n → ∞ で -1/√3 に収束する。 -/
theorem part4 {z : ℂ} (hz : ‖z‖ = 1) {zs : ℕ → ℂ} (h : IsSeq z zs) :
    Tendsto (fun n ↦ (zs n).re) atTop (𝓝 (-1 / √3)) := by
  -- z_n = N(λ₁ⁿ)/D(λ₁ⁿ) で，N(μ)/D(μ) は μ = 0 で連続（D(0) = 3 - √3z ≠ 0）
  have hd0 : (√3 : ℂ) * (0 - 1) * z + 3 + 0 ≠ 0 := by
    have := three_sub_ne_zero hz
    intro h
    exact this (by linear_combination h)
  have hc : ContinuousAt (fun μ : ℂ ↦ ((1 + 3 * μ) * z + √3 * (μ - 1)) /
      (√3 * (μ - 1) * z + 3 + μ)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hd0
  have hlim := hc.tendsto.comp tendsto_lambda₁_pow
  rw [value_at_zero hz] at hlim
  have hzs : Tendsto zs atTop (𝓝 ((-1 / √3 : ℝ) : ℂ)) :=
    hlim.congr fun n ↦ ((part3 hz h).2 n).2.symm
  have hre := (continuous_re.tendsto _).comp hzs
  rw [ofReal_re] at hre
  exact hre

open scoped Matrix

namespace Alt.Matrix

/-- f の係数行列 A = [[5 + 3i, √3(i - 1)], [√3(i - 1), 7 + i]]。 -/
local notation "𝐀" => !![5 + 3 * I, (√3 : ℂ) * (I - 1); √3 * (I - 1), 7 + I]

/-- 射影 P = (1/4)[[1, -√3], [-√3, 3]]（(√3, 1) に沿った (1, -√3) 方向への射影）。 -/
local notation "𝐏" => !![(1 : ℂ) / 4, -√3 / 4; -√3 / 4, 3 / 4]

/-- 射影 Q = (1/4)[[3, √3], [√3, 1]]（(1, -√3) に沿った (√3, 1) 方向への射影）。 -/
local notation "𝐐" => !![(3 : ℂ) / 4, √3 / 4; √3 / 4, 1 / 4]

/-- (√3)² = 3（複素数として）。 -/
theorem sqrt3_sq : (√3 : ℂ) ^ 2 = 3 := by
  rw [sq, sqrt3_mul_sqrt3]

/-- P² = P。 -/
theorem P_mul_P : 𝐏 * 𝐏 = 𝐏 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [sqrt3_sq] <;> ring_nf

/-- Q² = Q。 -/
theorem Q_mul_Q : 𝐐 * 𝐐 = 𝐐 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [sqrt3_sq] <;> ring_nf

/-- PQ = O。 -/
theorem P_mul_Q : 𝐏 * 𝐐 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [sqrt3_sq] <;> ring_nf

/-- QP = O。 -/
theorem Q_mul_P : 𝐐 * 𝐏 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [sqrt3_sq] <;> ring_nf

/-- P + Q = E（単位行列）。 -/
theorem P_add_Q : 𝐏 + 𝐐 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- (P + μQ)(P + νQ) = P + μνQ。 -/
theorem mul_eq (μ ν : ℂ) : (𝐏 + μ • 𝐐) * (𝐏 + ν • 𝐐) = 𝐏 + (μ * ν) • 𝐐 := by
  rw [add_mul, mul_add, mul_add, P_mul_P, mul_smul_comm, P_mul_Q, smul_mul_assoc, Q_mul_P,
    smul_mul_smul_comm, Q_mul_Q, smul_zero, smul_zero, add_zero, zero_add]

/-- f の係数行列 A = [[5 + 3i, √3(i - 1)], [√3(i - 1), 7 + i]] は A = 8(P + λ₁Q) と分解される。 -/
theorem coeff_eq : 𝐀 = (8 : ℂ) • (𝐏 + ((1 + I) / 2) • 𝐐) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Aⁿ = 8ⁿ(P + λ₁ⁿQ)。 -/
theorem pow_eq (n : ℕ) : 𝐀 ^ n = (8 : ℂ) ^ n • (𝐏 + ((1 + I) / 2) ^ n • 𝐐) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_smul, one_smul, P_add_Q]
  | succ n ih =>
    rw [pow_succ, ih, coeff_eq, smul_mul_smul_comm, mul_eq, pow_succ, pow_succ]

/-- (P + μQ)(z, 1)ᵀ = (1/4)(N(μ), D(μ))ᵀ（N(μ) = (1 + 3μ)z + √3(μ - 1)，
D(μ) = √3(μ - 1)z + 3 + μ）。 -/
theorem mulVec_eq (z μ : ℂ) : (𝐏 + μ • 𝐐) *ᵥ ![z, 1] =
    (1 / 4 : ℂ) • ![(1 + 3 * μ) * z + √3 * (μ - 1), √3 * (μ - 1) * z + 3 + μ] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- 1次分数変換と行列の対応：ベクトル v = (v₀, v₁) で v₁ ≠ 0，(Av)₁ ≠ 0 なら，v₀/v₁ は f の定義域に
あり，f(v₀/v₁) = (Av)₀/(Av)₁。 -/
theorem f_mulVec {v : Fin 2 → ℂ} (hv : v 1 ≠ 0) (hAv : (𝐀 *ᵥ v) 1 ≠ 0) :
    v 0 / v 1 ∈ Dom ∧ f (v 0 / v 1) = (𝐀 *ᵥ v) 0 / (𝐀 *ᵥ v) 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hAv ⊢
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at hAv ⊢
  have hden : (√3 : ℂ) * (I - 1) * (v 0 / v 1) + 7 + I =
      (√3 * (I - 1) * v 0 + (7 + I) * v 1) / v 1 := by
    field_simp
    ring
  refine ⟨fun h ↦ hAv ?_, ?_⟩
  · have h' : (√3 : ℂ) * (I - 1) * (v 0 / v 1) + 7 + I = 0 := by linear_combination h
    rw [hden, div_eq_zero_iff] at h'
    exact h'.resolve_right hv
  · unfold f
    rw [add_assoc, ← add_assoc _ 7 I, hden, div_eq_div_iff (div_ne_zero hAv hv) hAv]
    field_simp

/-- |z| = 1 のとき，Aⁿ(z, 1)ᵀ の第2成分は 0 でない（8ⁿ/4 · D(λ₁ⁿ) ≠ 0）。 -/
theorem mulVec_one_ne_zero {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : (𝐀 ^ n *ᵥ ![z, 1]) 1 ≠ 0 := by
  rw [pow_eq, Matrix.smul_mulVec, mulVec_eq]
  simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (by norm_num) (denom_ne_zero hz n))

/-- z_n = (Aⁿ(z, 1)ᵀ)₀/(Aⁿ(z, 1)ᵀ)₁（数学的帰納法）。 -/
theorem seq_eq {z : ℂ} (hz : ‖z‖ = 1) {zs : ℕ → ℂ} (h : IsSeq z zs) (n : ℕ) :
    zs n = (𝐀 ^ n *ᵥ ![z, 1]) 0 / (𝐀 ^ n *ᵥ ![z, 1]) 1 := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    have h1 := mulVec_one_ne_zero hz (n + 1)
    rw [pow_succ', ← Matrix.mulVec_mulVec] at h1 ⊢
    rw [(h.2 n).2, ih]
    exact (f_mulVec (mulVec_one_ne_zero hz n) h1).2

/-- (3) 別解（行列）：f の係数行列を A = 8(P + λ₁Q)（P² = P，Q² = Q，PQ = QP = O，P + Q = E）と
分解して Aⁿ = 8ⁿ(P + λ₁ⁿQ) を求め，z_n = (Aⁿ(z, 1)ᵀ)₀/(Aⁿ(z, 1)ᵀ)₁ から
z₂ = ((2 + 3i)z + √3(i - 2))/(√3(i - 2)z + 6 + i)，
z_n = ((1 + 3λ₁ⁿ)z + √3(λ₁ⁿ - 1))/(√3(λ₁ⁿ - 1)z + 3 + λ₁ⁿ)。 -/
theorem part3 {z : ℂ} (hz : ‖z‖ = 1) {zs : ℕ → ℂ} (h : IsSeq z zs) :
    ((√3 : ℂ) * (I - 2) * z + 6 + I ≠ 0 ∧
      zs 2 = ((2 + 3 * I) * z + √3 * (I - 2)) / (√3 * (I - 2) * z + 6 + I)) ∧
      ∀ n : ℕ, (√3 : ℂ) * (((1 + I) / 2) ^ n - 1) * z + 3 + ((1 + I) / 2) ^ n ≠ 0 ∧
        zs n = ((1 + 3 * ((1 + I) / 2) ^ n) * z + √3 * (((1 + I) / 2) ^ n - 1)) /
          (√3 * (((1 + I) / 2) ^ n - 1) * z + 3 + ((1 + I) / 2) ^ n) := by
  have hform : ∀ n : ℕ, zs n = ((1 + 3 * ((1 + I) / 2) ^ n) * z + √3 * (((1 + I) / 2) ^ n - 1)) /
      (√3 * (((1 + I) / 2) ^ n - 1) * z + 3 + ((1 + I) / 2) ^ n) := by
    intro n
    rw [seq_eq hz h n, pow_eq, Matrix.smul_mulVec, mulVec_eq]
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    rw [mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (8 : ℂ) ≠ 0)),
      mul_div_mul_left _ _ (by norm_num : (1 / 4 : ℂ) ≠ 0)]
  refine ⟨?_, fun n ↦ ⟨denom_ne_zero hz n, hform n⟩⟩
  have hl2 : ((1 + I) / 2) ^ 2 = I / 2 := by linear_combination (1 / 4 : ℂ) * I_sq
  have hd2 := denom_ne_zero hz 2
  rw [hl2] at hd2
  have hden : (√3 : ℂ) * (I - 2) * z + 6 + I ≠ 0 := fun h ↦ hd2 (by linear_combination h / 2)
  refine ⟨hden, ?_⟩
  rw [hform 2, hl2, div_eq_div_iff hd2 hden]
  ring

end Alt.Matrix

namespace Alt.FixedPoint

/-- f の定義域の u に対し f(u) - √3 = 8(u - √3)/(√3(i - 1)u + 7 + i)（√3 は f の不動点）。 -/
theorem f_sub_sqrt3 {u : ℂ} (hu : u ∈ Dom) :
    f u - √3 = 8 * (u - √3) / (√3 * (I - 1) * u + 7 + I) := by
  have hd : (√3 : ℂ) * (I - 1) * u + 7 + I ≠ 0 := fun h ↦ hu (by linear_combination h)
  unfold f
  rw [div_sub' hd, div_left_inj₀ hd]
  linear_combination (-(I - 1) * u) * sqrt3_mul_sqrt3

/-- f の定義域の u に対し f(u) + 1/√3 = 8λ₁(u + 1/√3)/(√3(i - 1)u + 7 + i)
（-1/√3 は f の不動点）。 -/
theorem f_add_inv_sqrt3 {u : ℂ} (hu : u ∈ Dom) :
    f u + 1 / √3 = 8 * ((1 + I) / 2) * (u + 1 / √3) / (√3 * (I - 1) * u + 7 + I) := by
  have hd : (√3 : ℂ) * (I - 1) * u + 7 + I ≠ 0 := fun h ↦ hu (by linear_combination h)
  have h1 : (√3 : ℂ) * (1 / √3) = 1 := mul_one_div_cancel sqrt3_ne_zero
  have hN : (5 + 3 * I) * u + √3 * (I - 1) + 1 / √3 * (√3 * (I - 1) * u + 7 + I) =
      8 * ((1 + I) / 2) * (u + 1 / √3) := by
    linear_combination ((I - 1) * (u - √3)) * h1 + ((I - 1) * (1 / √3)) * sqrt3_mul_sqrt3
  unfold f
  rw [div_add' _ _ _ hd, hN]

/-- |z| = 1 のとき z ≠ √3。 -/
theorem ne_sqrt3 {z : ℂ} (hz : ‖z‖ = 1) : z ≠ √3 := by
  rintro rfl
  rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)] at hz
  norm_num at hz

/-- |z| = 1 のとき，すべての n で z_n ≠ √3（f(u) - √3 = 8(u - √3)/(…) による帰納法）。 -/
theorem seq_ne_sqrt3 {z : ℂ} (hz : ‖z‖ = 1) {zs : ℕ → ℂ} (h : IsSeq z zs) (n : ℕ) :
    zs n ≠ √3 := by
  induction n with
  | zero => rw [h.1]; exact ne_sqrt3 hz
  | succ n ih =>
    have hd : (√3 : ℂ) * (I - 1) * zs n + 7 + I ≠ 0 := fun h' ↦ (h.2 n).1 (by linear_combination h')
    rw [(h.2 n).2, ← sub_ne_zero, f_sub_sqrt3 (h.2 n).1]
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 ih)) hd

/-- w_n = (z_n + 1/√3)/(z_n - √3) とおくと w_{n+1} = λ₁w_n。 -/
theorem ratio_succ {z : ℂ} (hz : ‖z‖ = 1) {zs : ℕ → ℂ} (h : IsSeq z zs) (n : ℕ) :
    (zs (n + 1) + 1 / √3) / (zs (n + 1) - √3) = (1 + I) / 2 * ((zs n + 1 / √3) / (zs n - √3)) := by
  have hd : (√3 : ℂ) * (I - 1) * zs n + 7 + I ≠ 0 := fun h' ↦ (h.2 n).1 (by linear_combination h')
  have hn := sub_ne_zero.2 (seq_ne_sqrt3 hz h n)
  rw [(h.2 n).2, f_sub_sqrt3 (h.2 n).1, f_add_inv_sqrt3 (h.2 n).1]
  field_simp
  rw [mul_div_cancel_right₀]
  convert hd using 1
  ring

/-- w_n = λ₁ⁿw₀。 -/
theorem ratio_eq {z : ℂ} (hz : ‖z‖ = 1) {zs : ℕ → ℂ} (h : IsSeq z zs) (n : ℕ) :
    (zs n + 1 / √3) / (zs n - √3) = ((1 + I) / 2) ^ n * ((z + 1 / √3) / (z - √3)) := by
  induction n with
  | zero => rw [h.1, pow_zero, one_mul]
  | succ n ih => rw [ratio_succ hz h, ih, pow_succ']; ring

/-- u ≠ √3 のとき，w = (u + 1/√3)/(u - √3) から u = (√3w + 1/√3)/(w - 1) と戻せる。 -/
theorem eq_of_ratio {u : ℂ} (hu : u ≠ √3) :
    u = (√3 * ((u + 1 / √3) / (u - √3)) + 1 / √3) / ((u + 1 / √3) / (u - √3) - 1) := by
  have hu' := sub_ne_zero.2 hu
  have hs := sqrt3_ne_zero
  have hw : (u + 1 / √3) / (u - √3) - 1 = (1 / √3 + √3) / (u - √3) := by
    field_simp
    ring
  have hc : (1 / √3 + √3 : ℂ) ≠ 0 := by
    rw [div_add' _ _ _ hs, sqrt3_mul_sqrt3]
    exact div_ne_zero (by norm_num) hs
  rw [hw, eq_div_iff (div_ne_zero hc hu')]
  field_simp
  ring

/-- (4) 別解（不動点）：f の不動点 √3，-1/√3 をとり w_n = (z_n + 1/√3)/(z_n - √3) とおくと
w_n = λ₁ⁿw₀ → 0 だから，z_n = (√3w_n + 1/√3)/(w_n - 1) → -1/√3 で，r_n → -1/√3。 -/
theorem part4 {z : ℂ} (hz : ‖z‖ = 1) {zs : ℕ → ℂ} (h : IsSeq z zs) :
    Tendsto (fun n ↦ (zs n).re) atTop (𝓝 (-1 / √3)) := by
  have hw : Tendsto (fun n ↦ (zs n + 1 / √3) / (zs n - √3)) atTop (𝓝 0) := by
    simp_rw [ratio_eq hz h]
    simpa using tendsto_lambda₁_pow.mul_const ((z + 1 / √3) / (z - √3))
  have hc : ContinuousAt (fun w : ℂ ↦ (√3 * w + 1 / √3) / (w - 1)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hlim := hc.tendsto.comp hw
  have hval : (√3 * 0 + 1 / √3) / (0 - 1) = (((-1 / √3 : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hval] at hlim
  have hzs : Tendsto zs atTop (𝓝 ((-1 / √3 : ℝ) : ℂ)) :=
    hlim.congr fun n ↦ (eq_of_ratio (seq_ne_sqrt3 hz h n)).symm
  have hre := (continuous_re.tendsto _).comp hzs
  rw [ofReal_re] at hre
  exact hre

end Alt.FixedPoint

end NyushiMath.Kyushu.Y2025.LateScience.Problem05
