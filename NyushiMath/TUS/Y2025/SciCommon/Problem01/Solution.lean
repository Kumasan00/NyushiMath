module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Vieta

/-!
# 東京理科大学 2025年度入試 理学部第一部 学部共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2025/SciCommon/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2025.SciCommon.Problem01

open Real Polynomial

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- (2) の双曲線 C: x² - y² = 1。 -/
def C : Set Plane := {X | X 0 ^ 2 - X 1 ^ 2 = 1}

/-- (2) の直線 ℓ: y = 2x + k。 -/
def ℓ (k : ℝ) : Set Plane := {X | X 1 = 2 * X 0 + k}

/-- C の x < 0 の部分を x = g(y) と表す関数 g(y) = -√(y² + 1)。 -/
noncomputable def g (y : ℝ) : ℝ := -√(y ^ 2 + 1)

/-- C の x < 0 の部分 x = g(y) の y = t における接線：点 (g(t), t) を通り，y に対する x の変化率が
微分係数 g'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set Plane := {X | X 0 = deriv g t * (X 1 - t) + g t}

/-- (2) (a) の条件：x < 0 において C と ℓ が点 T で接する（T は C の x < 0 の部分の点で，ℓ は T に
おける C の接線）。 -/
def IsTangentAt (k : ℝ) (T : Plane) : Prop := T ∈ C ∧ T 0 < 0 ∧ ℓ k = tangent (T 1)

/-- (2) (b)(c) の条件：x < 0 において，C と ℓ は2つの交点 Q₁，Q₂ をもつ（x < 0 の範囲の交点の全体が
異なる2点 Q₁，Q₂）。 -/
def IsInter (k : ℝ) (Q₁ Q₂ : Plane) : Prop := Q₁ ≠ Q₂ ∧ {X ∈ C ∩ ℓ k | X 0 < 0} = {Q₁, Q₂}

/-- (2) (b) の対象：√3 < k（(ウ) の値を代入）の範囲で k を動かすときの，C と ℓ の x < 0 における
2つの交点の中点 P の軌跡。 -/
def locus : Set Plane := {P | ∃ k, √3 < k ∧ ∃ Q₁ Q₂, IsInter k Q₁ Q₂ ∧ P = midpoint ℝ Q₁ Q₂}

/-- (3) の方程式の左辺 x³ + px + q（x の実数係数の多項式）。 -/
noncomputable def f (p q : ℝ) : ℝ[X] := X ^ 3 + Polynomial.C p * X + Polynomial.C q

/-- (3) の条件：x³ + px + q = 0 の3つの解が x₁，x₂，x₃ である（複素数の範囲で，2重解は2個，3重解は
3個と数えて並べた解の全体が x₁，x₂，x₃）。 -/
def IsRoots (p q : ℝ) (x₁ x₂ x₃ : ℂ) : Prop := (f p q).aroots ℂ = {x₁, x₂, x₃}

/-- (3) の D = (x₁ - x₂)²(x₁ - x₃)²(x₂ - x₃)²。 -/
def D (x₁ x₂ x₃ : ℂ) : ℂ := (x₁ - x₂) ^ 2 * (x₁ - x₃) ^ 2 * (x₂ - x₃) ^ 2

/-- x³ + px + q = 0 が重解をもつ：2重解は2個，3重解は3個と数えるとき，2個以上と数えられる解がある。 -/
def HasMultipleRoot (p q : ℝ) : Prop := ∃ x, 2 ≤ ((f p q).aroots ℂ).count x

/-- (3) (c) の条件：x₁ = 1 のとき，p に対する D の値が実数 d である。 -/
def IsDValue (p d : ℝ) : Prop := ∃ q x₂ x₃, IsRoots p q 1 x₂ x₃ ∧ D 1 x₂ x₃ = d

/-- C の x < 0 の部分は，曲線 x = g(y) である。 -/
theorem mem_C_and_neg_iff (X : Plane) : X ∈ C ∧ X 0 < 0 ↔ X 0 = g (X 1) := by
  have hpos : 0 < X 1 ^ 2 + 1 := by positivity
  change X 0 ^ 2 - X 1 ^ 2 = 1 ∧ X 0 < 0 ↔ X 0 = -√(X 1 ^ 2 + 1)
  constructor
  · rintro ⟨h, h0⟩
    rw [show X 1 ^ 2 + 1 = X 0 ^ 2 by linarith, sqrt_sq_eq_abs, abs_of_neg h0, neg_neg]
  · intro h
    rw [h, neg_sq, sq_sqrt hpos.le]
    exact ⟨by ring, neg_lt_zero.2 (sqrt_pos.2 hpos)⟩

/-- C と ℓ の交点は，y を消去した2次方程式 3x² + 4kx + k² + 1 = 0 の実数解 x に対する ℓ 上の点。 -/
theorem mem_inter_iff {k : ℝ} (X : Plane) :
    X ∈ C ∩ ℓ k ↔ 3 * X 0 ^ 2 + 4 * k * X 0 + (k ^ 2 + 1) = 0 ∧ X 1 = 2 * X 0 + k := by
  change X 0 ^ 2 - X 1 ^ 2 = 1 ∧ X 1 = 2 * X 0 + k ↔ _
  refine and_congr_left fun h ↦ ?_
  rw [h]
  constructor <;> intro h' <;> linear_combination -h'

/-- C と ℓ が x < 0 で2点 Q₁，Q₂ で交わるのは，Q₁，Q₂ の x 座標が2次方程式の異なる2つの負の解のとき
（2次方程式の解は2個以下）。 -/
theorem isInter_iff {k : ℝ} {Q₁ Q₂ : Plane} :
    IsInter k Q₁ Q₂ ↔ Q₁ 0 ≠ Q₂ 0 ∧ (Q₁ ∈ C ∩ ℓ k ∧ Q₁ 0 < 0) ∧ (Q₂ ∈ C ∩ ℓ k ∧ Q₂ 0 < 0) := by
  constructor
  · rintro ⟨hne, hS⟩
    have h₁ : Q₁ ∈ {X ∈ C ∩ ℓ k | X 0 < 0} := hS ▸ Set.mem_insert _ _
    have h₂ : Q₂ ∈ {X ∈ C ∩ ℓ k | X 0 < 0} := hS ▸ Set.mem_insert_of_mem _ rfl
    refine ⟨fun h0 ↦ hne ?_, h₁, h₂⟩
    ext i
    fin_cases i
    · exact h0
    · change Q₁ 1 = Q₂ 1
      rw [((mem_inter_iff Q₁).1 h₁.1).2, ((mem_inter_iff Q₂).1 h₂.1).2, h0]
  · rintro ⟨h0, h₁, h₂⟩
    refine ⟨fun h ↦ h0 (by rw [h]), Set.Subset.antisymm (fun X hX ↦ ?_) ?_⟩
    · obtain ⟨hx, hy⟩ := (mem_inter_iff X).1 hX.1
      obtain ⟨hx₁, hy₁⟩ := (mem_inter_iff Q₁).1 h₁.1
      obtain ⟨hx₂, hy₂⟩ := (mem_inter_iff Q₂).1 h₂.1
      obtain ⟨hs, ht⟩ := NyushiMath.vieta_quadratic three_ne_zero h0 hx₁ hx₂
      have : (X 0 - Q₁ 0) * (X 0 - Q₂ 0) = 0 := by linear_combination hx / 3 - X 0 * hs + ht
      rcases mul_eq_zero.1 this with h | h
      · left
        ext i
        fin_cases i
        · exact sub_eq_zero.1 h
        · exact (hy.trans (by rw [sub_eq_zero.1 h])).trans hy₁.symm
      · right
        ext i
        fin_cases i
        · exact sub_eq_zero.1 h
        · exact (hy.trans (by rw [sub_eq_zero.1 h])).trans hy₂.symm
    · rintro X (rfl | rfl)
      exacts [h₁, h₂]

/-- √3 < k のとき，C と ℓ は x < 0 において2つの交点をもつ。 -/
theorem exists_isInter {k : ℝ} (hk : √3 < k) : ∃ Q₁ Q₂, IsInter k Q₁ Q₂ := by
  -- 2次方程式の解は x = (-2k ± √(k² - 3))/3 で，√(k² - 3) < 2k だからともに負。
  have hk0 : 0 < k := (sqrt_nonneg 3).trans_lt hk
  have hk3 : 0 < k ^ 2 - 3 := sub_pos.2 ((sqrt_lt' hk0).1 hk)
  have hs0 : 0 < √(k ^ 2 - 3) := sqrt_pos.2 hk3
  have hs := sq_sqrt hk3.le
  have hsk : √(k ^ 2 - 3) < 2 * k := (sqrt_lt' (by positivity)).2 (by nlinarith)
  generalize √(k ^ 2 - 3) = s at hs0 hs hsk
  refine ⟨!₂[(-2 * k - s) / 3, 2 * ((-2 * k - s) / 3) + k],
    !₂[(-2 * k + s) / 3, 2 * ((-2 * k + s) / 3) + k], isInter_iff.2 ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · change (-2 * k - s) / 3 ≠ (-2 * k + s) / 3
    exact ne_of_lt (by linarith)
  · refine (mem_inter_iff _).2 ⟨?_, rfl⟩
    change 3 * ((-2 * k - s) / 3) ^ 2 + 4 * k * ((-2 * k - s) / 3) + (k ^ 2 + 1) = 0
    linear_combination hs / 3
  · change (-2 * k - s) / 3 < 0
    linarith
  · refine (mem_inter_iff _).2 ⟨?_, rfl⟩
    change 3 * ((-2 * k + s) / 3) ^ 2 + 4 * k * ((-2 * k + s) / 3) + (k ^ 2 + 1) = 0
    linear_combination hs / 3
  · change (-2 * k + s) / 3 < 0
    linarith

/-- どの実数 p についても，x₁ = 1 が解となる実数 q と，残りの2つの解 x₂，x₃ がとれる。 -/
theorem exists_isRoots_one (p : ℝ) : ∃ q x₂ x₃, IsRoots p q 1 x₂ x₃ := by
  have hd : (f p (-1 - p)).natDegree = 3 := by unfold f; compute_degree!
  have h0 : f p (-1 - p) ≠ 0 := by
    intro h
    simp [h] at hd
  have h1 : (1 : ℂ) ∈ (f p (-1 - p)).aroots ℂ := by
    rw [mem_aroots]
    exact ⟨h0, by simp [f]⟩
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h1
  have hc : ((f p (-1 - p)).aroots ℂ).card = 3 := by
    rw [IsAlgClosed.card_aroots_eq_natDegree, hd]
  rw [ht, Multiset.card_cons] at hc
  obtain ⟨x₂, x₃, h⟩ := Multiset.card_eq_two.1 (Nat.succ_injective hc)
  exact ⟨-1 - p, x₂, x₃, by rw [IsRoots, ht, h]; rfl⟩

/-- sin x ≧ 0 のとき，√(sin³x - sin⁵x) = √(sin³x cos²x) = (sin x)^(3/2) |cos x|。 -/
theorem sqrt_sin_pow_sub {x : ℝ} (hx : 0 ≤ sin x) :
    √(sin x ^ 3 - sin x ^ 5) = sin x ^ (3 / 2 : ℝ) * |cos x| := by
  have h : sin x ^ 3 - sin x ^ 5 = sin x ^ 3 * cos x ^ 2 := by
    rw [cos_sq']
    ring
  rw [h, sqrt_mul (pow_nonneg hx 3), sqrt_sq_eq_abs, sqrt_eq_rpow, ← rpow_natCast_mul hx]
  norm_num

/-- u = sin x とおく置換積分：∫ₐᵇ (sin x)^(3/2) cos x dx = ∫ u^(3/2) du（u は sin a から sin b まで）。 -/
theorem integral_sin_rpow_mul_cos (a b : ℝ) :
    ∫ x in a..b, sin x ^ (3 / 2 : ℝ) * cos x =
      2 / 5 * (sin b ^ (5 / 2 : ℝ) - sin a ^ (5 / 2 : ℝ)) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b) (f := sin) (f' := cos)
    (g := fun u ↦ u ^ (3 / 2 : ℝ)) (fun x _ ↦ hasDerivAt_sin x) continuous_cos.continuousOn
    (continuous_rpow_const (by norm_num))
  simp only [Function.comp_apply] at h
  rw [h, integral_rpow (Or.inl (by norm_num)), show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
  ring

/-- (1) (ア)(イ) ∫₀^π √(sin³x - sin⁵x) dx = 4/5。 -/
theorem part1 : ∫ x in 0..π, √(sin x ^ 3 - sin x ^ 5) = 4 / 5 := by
  have hπ := pi_pos
  have hc : Continuous fun x ↦ √(sin x ^ 3 - sin x ^ 5) := by fun_prop
  have h52 : (5 / 2 : ℝ) ≠ 0 := by norm_num
  -- cos x の符号で π/2 の左右に分ける。
  have h₁ : ∫ x in 0..π / 2, √(sin x ^ 3 - sin x ^ 5) = 2 / 5 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ sin x ^ (3 / 2 : ℝ) * cos x),
      integral_sin_rpow_mul_cos, sin_pi_div_two, sin_zero, one_rpow, zero_rpow h52]
    · norm_num
    · intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      change √(sin x ^ 3 - sin x ^ 5) = sin x ^ (3 / 2 : ℝ) * cos x
      rw [sqrt_sin_pow_sub (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])),
        abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1]) hx.2)]
  have h₂ : ∫ x in π / 2..π, √(sin x ^ 3 - sin x ^ 5) = 2 / 5 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ -(sin x ^ (3 / 2 : ℝ) * cos x)),
      intervalIntegral.integral_neg, integral_sin_rpow_mul_cos, sin_pi_div_two, sin_pi, one_rpow,
      zero_rpow h52]
    · norm_num
    · intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      change √(sin x ^ 3 - sin x ^ 5) = -(sin x ^ (3 / 2 : ℝ) * cos x)
      rw [sqrt_sin_pow_sub (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) hx.2),
        abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2])), mul_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π / 2))
    (hc.intervalIntegrable (π / 2) π), h₁, h₂]
  norm_num

/-- 2次方程式 3x² + 4kx + k² + 1 = 0 が負の実数解をもつのは √3 ≦ k のとき（放物線
y = 3(x + 2k/3)² - k²/3 + 1 の頂点が x < 0，y ≦ 0 の範囲にあるとき）。 -/
theorem exists_neg_root_iff {k : ℝ} :
    (∃ x < 0, 3 * x ^ 2 + 4 * k * x + (k ^ 2 + 1) = 0) ↔ √3 ≤ k := by
  constructor
  · rintro ⟨x, hx, h⟩
    have hk : 0 < k := by
      by_contra! hk
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hk hx.le, sq_nonneg x, sq_nonneg k]
    rw [sqrt_le_left hk.le]
    nlinarith [sq_nonneg (x + 2 / 3 * k)]
  · intro hk
    have hk0 : 0 < k := (sqrt_pos.2 (by norm_num)).trans_le hk
    have hk3 : 0 ≤ k ^ 2 - 3 := sub_nonneg.2 ((sqrt_le_left hk0.le).1 hk)
    refine ⟨(-2 * k - √(k ^ 2 - 3)) / 3, by linarith [sqrt_nonneg (k ^ 2 - 3)], ?_⟩
    linear_combination sq_sqrt hk3 / 3

/-- g'(t) = t/g(t)（g(t) = -√(t² + 1) は 0 でない）。 -/
theorem hasDerivAt_g (t : ℝ) : HasDerivAt g (t / g t) t := by
  have hpos : 0 < t ^ 2 + 1 := by positivity
  have h := (((hasDerivAt_pow 2 t).add_const 1).sqrt hpos.ne').neg
  refine h.congr_deriv ?_
  have : √(t ^ 2 + 1) ≠ 0 := (sqrt_pos.2 hpos).ne'
  unfold g
  field_simp
  norm_num

/-- 直線 ℓ が C の x < 0 の部分の y = t における接線と一致するのは，傾きが等しく（g'(t) = 1/2），
接点 (g(t), t) が ℓ 上にあるとき。 -/
theorem l_eq_tangent_iff {k t : ℝ} : ℓ k = tangent t ↔ deriv g t = 1 / 2 ∧ t = 2 * g t + k := by
  constructor
  · intro h
    have h₀ : !₂[0, k] ∈ tangent t := h ▸ (by simp [ℓ] : !₂[0, k] ∈ ℓ k)
    have h₁ : !₂[1, 2 + k] ∈ tangent t := h ▸ (by simp [ℓ] : !₂[1, 2 + k] ∈ ℓ k)
    change 0 = deriv g t * (k - t) + g t at h₀
    change 1 = deriv g t * (2 + k - t) + g t at h₁
    have hd : deriv g t = 1 / 2 := by linarith
    rw [hd] at h₀
    exact ⟨hd, by linarith⟩
  · rintro ⟨hd, ht⟩
    ext X
    change X 1 = 2 * X 0 + k ↔ X 0 = deriv g t * (X 1 - t) + g t
    rw [hd]
    constructor <;> intro h <;> linarith

/-- x < 0 において C と ℓ が点 T で接するのは，T の x 座標が2次方程式 3x² + 4kx + k² + 1 = 0 の負の重解
x = -2k/3 のとき。 -/
theorem isTangentAt_iff {k : ℝ} {T : Plane} :
    IsTangentAt k T ↔ T ∈ C ∩ ℓ k ∧ T 0 < 0 ∧ T 0 = -(2 / 3) * k := by
  constructor
  · rintro ⟨hC, h0, h⟩
    have hg := (mem_C_and_neg_iff T).1 ⟨hC, h0⟩
    obtain ⟨hd, ht⟩ := l_eq_tangent_iff.1 h
    rw [(hasDerivAt_g _).deriv, ← hg, div_eq_iff h0.ne] at hd
    rw [← hg] at ht
    exact ⟨⟨hC, ht⟩, h0, by linarith⟩
  · rintro ⟨⟨hC, hl⟩, h0, h⟩
    have hg := (mem_C_and_neg_iff T).1 ⟨hC, h0⟩
    change T 1 = 2 * T 0 + k at hl
    refine ⟨hC, h0, l_eq_tangent_iff.2 ⟨?_, by rw [← hg]; exact hl⟩⟩
    rw [(hasDerivAt_g _).deriv, ← hg, div_eq_iff h0.ne]
    linarith

/-- (2) (a) (ウ) x < 0 において C と ℓ が交点をもつための条件は √3 ≦ k。(エ)～(ク) x < 0 において
C と ℓ が接するときの接点は (-(2/3)√3, -√3/3)。 -/
theorem part2_1 :
    (∀ k, (∃ X ∈ C ∩ ℓ k, X 0 < 0) ↔ √3 ≤ k) ∧
      {T | ∃ k, IsTangentAt k T} = {!₂[-(2 / 3) * √3, -(√3 / 3)]} := by
  constructor
  · intro k
    rw [← exists_neg_root_iff]
    constructor
    · rintro ⟨X, hX, h0⟩
      exact ⟨X 0, h0, ((mem_inter_iff X).1 hX).1⟩
    · rintro ⟨x, h0, h⟩
      exact ⟨!₂[x, 2 * x + k], (mem_inter_iff _).2 ⟨h, rfl⟩, h0⟩
  · have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, NyushiMath.eq_vec_iff_fin_two,
      isTangentAt_iff, mem_inter_iff]
    constructor
    · rintro ⟨k, ⟨hx, hy⟩, h0, h⟩
      -- 重解をもつから -k²/3 + 1 = 0，重解 x = -2k/3 が負だから k > 0。よって k = √3。
      rw [h] at hx
      have hk : √3 = k := (sqrt_eq_iff_mul_self_eq (by norm_num) (by linarith)).2 (by linarith)
      rw [hk]
      exact ⟨h, by linarith⟩
    · rintro ⟨hx, hy⟩
      have : 0 < √3 := sqrt_pos.2 (by norm_num)
      refine ⟨√3, ⟨?_, by linarith⟩, by linarith, hx⟩
      rw [hx]
      linear_combination -h3 / 3

/-- 解と係数の関係：x < 0 における2つの交点の x 座標 α，β は α + β = -4k/3，αβ = (k² + 1)/3 を満たす。 -/
theorem vieta_of_isInter {k : ℝ} {Q₁ Q₂ : Plane} (h : IsInter k Q₁ Q₂) :
    Q₁ 0 + Q₂ 0 = -(4 * k) / 3 ∧ Q₁ 0 * Q₂ 0 = (k ^ 2 + 1) / 3 := by
  obtain ⟨hne, ⟨h₁, -⟩, ⟨h₂, -⟩⟩ := isInter_iff.1 h
  exact NyushiMath.vieta_quadratic three_ne_zero hne ((mem_inter_iff Q₁).1 h₁).1
    ((mem_inter_iff Q₂).1 h₂).1

/-- x < 0 において C と ℓ が2つの交点をもつならば √3 < k。 -/
theorem sqrt_three_lt_of_isInter {k : ℝ} {Q₁ Q₂ : Plane} (h : IsInter k Q₁ Q₂) : √3 < k := by
  obtain ⟨hs, ht⟩ := vieta_of_isInter h
  obtain ⟨hne, ⟨-, h₁⟩, ⟨-, h₂⟩⟩ := isInter_iff.1 h
  have hk : 0 < k := by linarith
  -- (α - β)² = (α + β)² - 4αβ = 4(k² - 3)/9 > 0。
  have hpos := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
  have : (Q₁ 0 - Q₂ 0) ^ 2 = 4 / 9 * (k ^ 2 - 3) := by
    linear_combination (Q₁ 0 + Q₂ 0 - 4 * k / 3) * hs - 4 * ht
  exact (sqrt_lt' hk).2 (by linarith)

/-- 2つの交点の中点 P の座標は (-2k/3, -k/3)。 -/
theorem midpoint_of_isInter {k : ℝ} {Q₁ Q₂ : Plane} (h : IsInter k Q₁ Q₂) :
    midpoint ℝ Q₁ Q₂ = !₂[-(2 / 3) * k, -(1 / 3) * k] := by
  obtain ⟨hs, -⟩ := vieta_of_isInter h
  obtain ⟨-, ⟨h₁, -⟩, ⟨h₂, -⟩⟩ := isInter_iff.1 h
  have hy₁ := ((mem_inter_iff Q₁).1 h₁).2
  have hy₂ := ((mem_inter_iff Q₂).1 h₂).2
  rw [NyushiMath.eq_vec_iff_fin_two, midpoint_eq_smul_add]
  simp only [invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  constructor <;> linarith

/-- (2) (b) (ケ)～(ス) 点 P の軌跡は y = (1/2)x の x < -(2/3)√3 の部分。 -/
theorem part2_2 : locus = {P | P 1 = 1 / 2 * P 0 ∧ P 0 < -(2 / 3) * √3} := by
  ext P
  constructor
  · rintro ⟨k, hk, Q₁, Q₂, h, rfl⟩
    rw [midpoint_of_isInter h]
    change -(1 / 3) * k = 1 / 2 * (-(2 / 3) * k) ∧ -(2 / 3) * k < -(2 / 3) * √3
    constructor <;> linarith
  · rintro ⟨hy, hx⟩
    have hk : √3 < -(3 / 2) * P 0 := by linarith
    obtain ⟨Q₁, Q₂, h⟩ := exists_isInter hk
    refine ⟨_, hk, Q₁, Q₂, h, ?_⟩
    rw [midpoint_of_isInter h, NyushiMath.eq_vec_iff_fin_two]
    constructor <;> linarith

/-- 線分 Q₁Q₂ の長さ：Q₁Q₂² = 5(α - β)² = 5{(α + β)² - 4αβ} = 4(5k² - 15)/9。 -/
theorem dist_of_isInter {k : ℝ} {Q₁ Q₂ : Plane} (h : IsInter k Q₁ Q₂) :
    dist Q₁ Q₂ = 2 / 3 * √(5 * k ^ 2 - 15) := by
  obtain ⟨hs, ht⟩ := vieta_of_isInter h
  have hk3 := (sqrt_lt' ((sqrt_nonneg 3).trans_lt (sqrt_three_lt_of_isInter h))).1
    (sqrt_three_lt_of_isInter h)
  obtain ⟨-, ⟨h₁, -⟩, ⟨h₂, -⟩⟩ := isInter_iff.1 h
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), NyushiMath.dist_sq_eq_fin_two,
    ((mem_inter_iff Q₁).1 h₁).2, ((mem_inter_iff Q₂).1 h₂).2, mul_pow, sq_sqrt (by linarith)]
  linear_combination 5 * (Q₁ 0 + Q₂ 0 - 4 * k / 3) * hs - 20 * ht

/-- (2) (c) (セ)～(ツ) 線分 Q₁Q₂ の長さは (2/3)√(5k² - 15)。(テ)～(ニ) 線分 Q₁Q₂ の長さが 2 となるのは
k = 2√30/5 のとき。 -/
theorem part2_3 :
    (∀ k Q₁ Q₂, IsInter k Q₁ Q₂ → dist Q₁ Q₂ = 2 / 3 * √(5 * k ^ 2 - 15)) ∧
      {k | ∃ Q₁ Q₂, IsInter k Q₁ Q₂ ∧ dist Q₁ Q₂ = 2} = {2 * √30 / 5} := by
  refine ⟨fun k Q₁ Q₂ h ↦ dist_of_isInter h, ?_⟩
  have h30 : √30 ^ 2 = 30 := sq_sqrt (by norm_num)
  have h30' : 0 < √30 := sqrt_pos.2 (by norm_num)
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Q₁, Q₂, h, hd⟩
    have hk := (sqrt_nonneg 3).trans_lt (sqrt_three_lt_of_isInter h)
    rw [dist_of_isInter h] at hd
    -- 5k² - 15 = 3² より k² = 24/5 で，k > 0。
    have h9 : 3 * 3 = 5 * k ^ 2 - 15 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).1 (by linarith)
    rw [← sq_eq_sq₀ hk.le (by positivity)]
    linarith
  · rintro rfl
    have hk : √3 < 2 * √30 / 5 := (sqrt_lt' (by positivity)).2 (by linarith)
    obtain ⟨Q₁, Q₂, h⟩ := exists_isInter hk
    refine ⟨Q₁, Q₂, h, ?_⟩
    rw [dist_of_isInter h, show 5 * (2 * √30 / 5) ^ 2 - 15 = 3 ^ 2 by linarith,
      sqrt_sq (by norm_num)]
    norm_num

/-- 複素数 z での方程式の左辺の値。 -/
theorem aeval_f (p q : ℝ) (z : ℂ) : aeval z (f p q) = z ^ 3 + p * z + q := by
  simp [f]

/-- 複素数の範囲で，x³ + px + q は最高次の係数が 1 の3次式。 -/
theorem monic_f (p q : ℝ) : (f p q).Monic := by
  unfold f
  monicity!

/-- 3次方程式の解と係数の関係：x³ + px + q = 0 の3つの解が x₁，x₂，x₃ であるのは，
x₁ + x₂ + x₃ = 0，x₁x₂ + x₂x₃ + x₃x₁ = p，x₁x₂x₃ = -q のとき。 -/
theorem isRoots_iff {p q : ℝ} {x₁ x₂ x₃ : ℂ} :
    IsRoots p q x₁ x₂ x₃ ↔
      x₁ + x₂ + x₃ = 0 ∧ x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = p ∧ x₁ * x₂ * x₃ = -q := by
  constructor
  · intro h
    let P : Cubic ℝ := ⟨1, 0, p, q⟩
    have hP : P.toPoly = f p q := by simp [P, Cubic.toPoly, f]
    have h3 : (Cubic.map (algebraMap ℝ ℂ) P).roots = {x₁, x₂, x₃} := by
      rw [Cubic.map_roots, hP]
      exact h
    have hb := Cubic.b_eq_three_roots (φ := algebraMap ℝ ℂ) (P := P) one_ne_zero h3
    have hc := Cubic.c_eq_three_roots (φ := algebraMap ℝ ℂ) (P := P) one_ne_zero h3
    have hd := Cubic.d_eq_three_roots (φ := algebraMap ℝ ℂ) (P := P) one_ne_zero h3
    simp only [P, map_one, map_zero, Complex.coe_algebraMap] at hb hc hd
    exact ⟨by linear_combination hb, by linear_combination -hc, by linear_combination hd⟩
  · rintro ⟨h₁, h₂, h₃⟩
    -- x³ + px + q = (x - x₁)(x - x₂)(x - x₃) と因数分解される。
    have hf : (f p q).map (algebraMap ℝ ℂ) =
        (({x₁, x₂, x₃} : Multiset ℂ).map fun a ↦ X - Polynomial.C a).prod := by
      have hq : (q : ℂ) = -(x₁ * x₂ * x₃) := by linear_combination h₃
      have h₁' := congrArg Polynomial.C h₁
      simp only [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
        Complex.coe_algebraMap, ← h₂, hq, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, map_add, map_mul,
        map_neg, map_zero] at h₁' ⊢
      linear_combination X ^ 2 * h₁'
    rw [IsRoots, aroots, hf, roots_multiset_prod_X_sub_C]

/-- x³ + px + q = 0 の3つの解が x₁，x₂，x₃ ならば，複素数の範囲での解は x₁，x₂，x₃ のいずれか。 -/
theorem mem_iff_of_isRoots {p q : ℝ} {x₁ x₂ x₃ : ℂ} (h : IsRoots p q x₁ x₂ x₃) (z : ℂ) :
    aeval z (f p q) = 0 ↔ z = x₁ ∨ z = x₂ ∨ z = x₃ := by
  rw [← and_iff_right (a := f p q ≠ 0) (b := aeval z (f p q) = 0) (monic_f p q).ne_zero,
    ← mem_aroots, show (f p q).aroots ℂ = _ from h]
  simp

/-- (1 - √2i)(1 + √2i) = 3。 -/
theorem one_sub_mul_one_add : (1 - √2 * Complex.I) * (1 + √2 * Complex.I) = 3 := by
  have h2 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination -(√2 : ℂ) ^ 2 * Complex.I_sq + h2

/-- 1 - √2i が解ならば，係数が実数だからその共役複素数 1 + √2i も解で，x₂，x₃ の一方に等しい。 -/
theorem conj_eq_or_eq {p q : ℝ} {x₂ x₃ : ℂ} (h : IsRoots p q (1 - √2 * Complex.I) x₂ x₃) :
    x₂ = 1 + √2 * Complex.I ∨ x₃ = 1 + √2 * Complex.I := by
  have hconj : (starRingEnd ℂ) (1 - √2 * Complex.I) = 1 + √2 * Complex.I := by simp
  have h' : aeval (1 + √2 * Complex.I) (f p q) = 0 := by
    rw [← hconj, aeval_conj, (mem_iff_of_isRoots h _).2 (Or.inl rfl), map_zero]
  rcases (mem_iff_of_isRoots h _).1 h' with h | h | h
  · have h2 : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
    have him := congrArg Complex.im h
    simp at him
    linarith
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- (3) (a) (ヌ)～(ヒ) x₁ = 1 - √2i のとき，他の2つの解は 1 + √2i と -2 であり，p = -1，q = 6。 -/
theorem part3_1 (p q : ℝ) (x₂ x₃ : ℂ) :
    IsRoots p q (1 - √2 * Complex.I) x₂ x₃ ↔
      ({x₂, x₃} : Multiset ℂ) = {1 + √2 * Complex.I, -2} ∧ p = -1 ∧ q = 6 := by
  have h3 := one_sub_mul_one_add
  -- 1 ± √2i と残りの解 α について，解と係数の関係から α = -2，p = -1，q = 6。
  have key {α : ℂ} (h : IsRoots p q (1 - √2 * Complex.I) (1 + √2 * Complex.I) α) :
      α = -2 ∧ p = -1 ∧ q = 6 := by
    obtain ⟨h₁, h₂, h₃⟩ := isRoots_iff.1 h
    have hα : α = -2 := by linear_combination h₁
    rw [hα] at h₂ h₃
    have hp : (p : ℂ) = -1 := by linear_combination -h₂ + h3
    have hq : (q : ℂ) = 6 := by linear_combination h₃ + 2 * h3
    exact ⟨hα, by exact_mod_cast hp, by exact_mod_cast hq⟩
  constructor
  · intro h
    rcases conj_eq_or_eq h with rfl | rfl
    · obtain ⟨rfl, hpq⟩ := key h
      exact ⟨rfl, hpq⟩
    · rw [IsRoots, Multiset.insert_eq_cons x₂, ← Multiset.singleton_add x₂,
        add_comm, Multiset.singleton_add] at h
      obtain ⟨rfl, hpq⟩ := key h
      exact ⟨Multiset.pair_comm _ _, hpq⟩
  · rintro ⟨hx, rfl, rfl⟩
    rw [IsRoots, Multiset.insert_eq_cons (1 - √2 * Complex.I), hx]
    refine isRoots_iff.2 ⟨by ring, ?_, ?_⟩
    · push_cast
      linear_combination h3
    · push_cast
      linear_combination -2 * h3

/-- x₁ = 1 のとき，x₂，x₃ は x² + x + p + 1 = 0 の2つの解で，x₂ + x₃ = -1，x₂x₃ = p + 1。 -/
theorem add_eq_and_mul_eq {p q : ℝ} {x₂ x₃ : ℂ} (h : IsRoots p q 1 x₂ x₃) :
    x₂ + x₃ = -1 ∧ x₂ * x₃ = p + 1 := by
  obtain ⟨h₁, h₂, -⟩ := isRoots_iff.1 h
  exact ⟨by linear_combination h₁, by linear_combination h₂ - h₁⟩

/-- x₁ = 1 のとき，D = {(1 - x₂)(1 - x₃)}²{(x₂ + x₃)² - 4x₂x₃} = (p + 3)²(-4p - 3)。 -/
theorem D_eq_mul {p q : ℝ} {x₂ x₃ : ℂ} (h : IsRoots p q 1 x₂ x₃) :
    D 1 x₂ x₃ = (p + 3) ^ 2 * (-4 * p - 3) := by
  obtain ⟨hs, ht⟩ := add_eq_and_mul_eq h
  have h₁ : (1 - x₂) * (1 - x₃) = p + 3 := by linear_combination ht - hs
  have h₂ : (x₂ - x₃) ^ 2 = -4 * p - 3 := by linear_combination (x₂ + x₃ - 1) * hs - 4 * ht
  rw [D, h₂, ← mul_pow, h₁]

/-- 重解をもつのは，3つの解 x₁，x₂，x₃ の少なくとも2つが等しいとき，つまり D = 0 のとき。 -/
theorem hasMultipleRoot_iff_D_eq_zero {p q : ℝ} {x₁ x₂ x₃ : ℂ} (h : IsRoots p q x₁ x₂ x₃) :
    HasMultipleRoot p q ↔ D x₁ x₂ x₃ = 0 := by
  have hD : D x₁ x₂ x₃ = 0 ↔ ¬({x₁, x₂, x₃} : Multiset ℂ).Nodup := by
    simp only [D, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero, Multiset.insert_eq_cons,
      Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton, Multiset.nodup_singleton]
    tauto
  rw [hD, Multiset.nodup_iff_count_le_one, HasMultipleRoot, show (f p q).aroots ℂ = _ from h]
  push Not
  rfl

/-- (3) (b) x₁ = 1 のとき，(フ)～(メ) D = -4p³ - 27p² - 54p - 27。(モ)(ヤ)(ユ) x³ + px + q = 0 が重解を
もつような p の値は -3 と -3/4。 -/
theorem part3_2 :
    (∀ p q x₂ x₃, IsRoots p q 1 x₂ x₃ →
      D 1 x₂ x₃ = -4 * (p : ℂ) ^ 3 - 27 * (p : ℂ) ^ 2 - 54 * (p : ℂ) - 27) ∧
      {p | ∃ q x₂ x₃, IsRoots p q 1 x₂ x₃ ∧ HasMultipleRoot p q} = {-3, -(3 / 4)} := by
  constructor
  · intro p q x₂ x₃ h
    rw [D_eq_mul h]
    ring
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    -- D = 0 は (p + 3)²(-4p - 3) = 0 と同値。
    have hD {q : ℝ} {x₂ x₃ : ℂ} (h : IsRoots p q 1 x₂ x₃) :
        HasMultipleRoot p q ↔ p = -3 ∨ p = -(3 / 4) := by
      have : (p + 3 : ℂ) ^ 2 * (-4 * p - 3) = ((p + 3) ^ 2 * (-4 * p - 3) : ℝ) := by push_cast; rfl
      rw [hasMultipleRoot_iff_D_eq_zero h, D_eq_mul h, this, Complex.ofReal_eq_zero, mul_eq_zero,
        pow_eq_zero_iff two_ne_zero]
      constructor <;> rintro (h | h)
      exacts [Or.inl (by linarith), Or.inr (by linarith), Or.inl (by linarith),
        Or.inr (by linarith)]
    constructor
    · rintro ⟨q, x₂, x₃, h, hm⟩
      exact (hD h).1 hm
    · intro hp
      obtain ⟨q, x₂, x₃, h⟩ := exists_isRoots_one p
      exact ⟨q, x₂, x₃, h, (hD h).2 hp⟩

/-- (b) の結果より，x₁ = 1 のときの D の値は実数 -4p³ - 27p² - 54p - 27。 -/
theorem isDValue_iff {p d : ℝ} :
    IsDValue p d ↔ d = -4 * p ^ 3 - 27 * p ^ 2 - 54 * p - 27 := by
  constructor
  · rintro ⟨q, x₂, x₃, h, hd⟩
    rw [part3_2.1 p q x₂ x₃ h] at hd
    exact_mod_cast hd.symm
  · rintro rfl
    obtain ⟨q, x₂, x₃, h⟩ := exists_isRoots_one p
    refine ⟨q, x₂, x₃, h, ?_⟩
    rw [part3_2.1 p q x₂ x₃ h]
    push_cast
    rfl

/-- 増減表：F(p) = -4p³ - 27p² - 54p - 27 は F'(p) = -6(2p + 3)(p + 3) より，-3 ≦ p ≦ -3/2 で増加し，
-3/2 ≦ p ≦ 3 で減少する。よって -3 ≦ p ≦ 3，p ≠ -3/2 のとき F(p) < F(-3/2) = 27/4。 -/
theorem lt_of_ne {p : ℝ} (hp : p ∈ Set.Icc (-3) 3) (hne : p ≠ -(3 / 2)) :
    -4 * p ^ 3 - 27 * p ^ 2 - 54 * p - 27 < 27 / 4 := by
  let F : ℝ → ℝ := fun p ↦ -4 * p ^ 3 - 27 * p ^ 2 - 54 * p - 27
  have hF (x : ℝ) : HasDerivAt F (-6 * (2 * x + 3) * (x + 3)) x := by
    refine ((((hasDerivAt_pow 3 x).const_mul (-4)).sub ((hasDerivAt_pow 2 x).const_mul 27)).sub
      ((hasDerivAt_id' x).const_mul 54)).sub_const 27 |>.congr_deriv ?_
    norm_num
    ring
  have hc : Continuous F := by fun_prop
  have h₁ : StrictMonoOn F (Set.Icc (-3) (-(3 / 2))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hF x).deriv]
    nlinarith [mul_pos (by linarith [hx.2] : 0 < -(2 * x + 3)) (by linarith [hx.1] : 0 < x + 3)]
  have h₂ : StrictAntiOn F (Set.Icc (-(3 / 2)) 3) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hF x).deriv]
    nlinarith [mul_pos (by linarith [hx.1] : 0 < 2 * x + 3) (by linarith [hx.1] : 0 < x + 3)]
  have h := NyushiMath.lt_of_strictMonoOn_Icc_of_strictAntiOn_Icc h₁ h₂ (by norm_num) hp hne
  have hv : F (-(3 / 2)) = 27 / 4 := by norm_num [F]
  rwa [hv] at h

/-- (3) (c) x₁ = 1，-3 ≦ p ≦ 3 とする。(ヨ)(ラ)(リ) D（(b) より実数）の最大値は 27/4 であり，
(ル)(レ) そのときの p の値は -3/2。 -/
theorem part3_3 :
    IsGreatest {d | ∃ p ∈ Set.Icc (-3) 3, IsDValue p d} (27 / 4) ∧
      {p ∈ Set.Icc (-3) 3 | IsDValue p (27 / 4)} = {-(3 / 2)} := by
  have hmem : (-(3 / 2) : ℝ) ∈ Set.Icc (-3) 3 := by norm_num
  have hv : IsDValue (-(3 / 2)) (27 / 4) := isDValue_iff.2 (by norm_num)
  refine ⟨⟨⟨_, hmem, hv⟩, ?_⟩, ?_⟩
  · rintro d ⟨p, hp, hd⟩
    rw [isDValue_iff.1 hd]
    by_cases hne : p = -(3 / 2)
    · rw [hne]
      norm_num
    · exact (lt_of_ne hp hne).le
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hd⟩
      by_contra hne
      exact (lt_of_ne hp hne).ne' (isDValue_iff.1 hd)
    · rintro rfl
      exact ⟨hmem, hv⟩

/-! ### 別解 -/

namespace Alt.Separation

/-- C の x < 0 の部分の点 (g(y), y) を通る直線 ℓ の k の値 k = y - 2x = y - 2g(y) = y + 2√(y² + 1)。 -/
theorem exists_iff {k : ℝ} : (∃ X ∈ C ∩ ℓ k, X 0 < 0) ↔ ∃ y, y - 2 * g y = k := by
  constructor
  · rintro ⟨X, ⟨hC, hl⟩, h0⟩
    refine ⟨X 1, ?_⟩
    rw [← (mem_C_and_neg_iff X).1 ⟨hC, h0⟩]
    change X 1 = 2 * X 0 + k at hl
    linarith
  · rintro ⟨y, hy⟩
    obtain ⟨hC, h0⟩ := (mem_C_and_neg_iff !₂[g y, y]).2 rfl
    refine ⟨_, ⟨hC, ?_⟩, h0⟩
    change y = 2 * g y + k
    linarith

/-- g'(t) = 1/2 となるのは t = -√3/3 のとき。 -/
theorem deriv_eq_iff {t : ℝ} : deriv g t = 1 / 2 ↔ t = -(√3 / 3) := by
  have hpos : 0 < t ^ 2 + 1 := by positivity
  have hs : 0 < √(t ^ 2 + 1) := sqrt_pos.2 hpos
  have hg0 : g t < 0 := neg_lt_zero.2 hs
  have hg2 : g t ^ 2 = t ^ 2 + 1 := by rw [g, neg_sq, sq_sqrt hpos.le]
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : 0 < √3 := sqrt_pos.2 (by norm_num)
  rw [(hasDerivAt_g t).deriv, div_eq_iff hg0.ne]
  constructor
  · intro h
    -- t = g(t)/2 < 0 で 4t² = t² + 1。
    have : (-t) ^ 2 = (√3 / 3) ^ 2 := by nlinarith
    rw [sq_eq_sq₀ (by linarith) (by positivity)] at this
    linarith
  · intro h
    have : (-g t) ^ 2 = (2 * √3 / 3) ^ 2 := by
      rw [neg_sq, hg2, h]
      linarith
    rw [sq_eq_sq₀ (by linarith) (by positivity)] at this
    linarith

/-- g(-√3/3) = -2√3/3。 -/
theorem g_eq : g (-(√3 / 3)) = -(2 / 3) * √3 := by
  have h := deriv_eq_iff.2 (rfl : -(√3 / 3) = -(√3 / 3))
  have h0 : g (-(√3 / 3)) < 0 := neg_lt_zero.2 (sqrt_pos.2 (by positivity))
  rw [(hasDerivAt_g _).deriv, div_eq_iff h0.ne] at h
  linarith

/-- k = y - 2g(y) = y + 2√(y² + 1) の最小値は √3（2乗して整理すると
4(y² + 1) - (√3 - y)² = (√3y + 1)² ≧ 0）。 -/
theorem sqrt_three_le (y : ℝ) : √3 ≤ y - 2 * g y := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h : (√3 - y) / 2 ≤ √(y ^ 2 + 1) :=
    le_sqrt_of_sq_le (by nlinarith [sq_nonneg (√3 * y + 1)])
  unfold g
  linarith

/-- (2) (a) 別解（定数分離）：(ウ) x < 0 において C と ℓ が交点をもつための条件は √3 ≦ k。
(エ)～(ク) x < 0 において C と ℓ が接するときの接点は (-(2/3)√3, -√3/3)。 -/
theorem part2_1 :
    (∀ k, (∃ X ∈ C ∩ ℓ k, X 0 < 0) ↔ √3 ≤ k) ∧
      {T | ∃ k, IsTangentAt k T} = {!₂[-(2 / 3) * √3, -(√3 / 3)]} := by
  constructor
  · intro k
    rw [exists_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact sqrt_three_le y
    · intro hk
      -- k = y - 2g(y) は y = -√3/3 で √3，y = k で k + 2√(k² + 1) ≧ k だから，中間値の定理による。
      have hc : Continuous fun y ↦ y - 2 * g y := by unfold g; fun_prop
      have hlo : -(√3 / 3) - 2 * g (-(√3 / 3)) ≤ k := by rw [g_eq]; linarith
      have hhi : k ≤ k - 2 * g k := by
        unfold g
        linarith [sqrt_nonneg (k ^ 2 + 1)]
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc
        (by linarith [sqrt_nonneg 3] : -(√3 / 3) ≤ k) hc.continuousOn ⟨hlo, hhi⟩
      exact ⟨y, hy⟩
  · ext T
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, NyushiMath.eq_vec_iff_fin_two]
    constructor
    · rintro ⟨k, hC, h0, h⟩
      have ht := deriv_eq_iff.1 (l_eq_tangent_iff.1 h).1
      exact ⟨by rw [(mem_C_and_neg_iff T).1 ⟨hC, h0⟩, ht, g_eq], ht⟩
    · rintro ⟨hx, hy⟩
      obtain ⟨hC, h0⟩ := (mem_C_and_neg_iff T).2 (by rw [hx, hy, g_eq])
      exact ⟨T 1 - 2 * g (T 1), hC, h0, l_eq_tangent_iff.2 ⟨deriv_eq_iff.2 hy, by ring⟩⟩

end Alt.Separation

namespace Alt.ChordMidpoint

/-- 弦の中点 P(X, Y) を基準に2つの交点を P ± s(1, 2)（s ≠ 0）と表すと，2点が C 上にあることから
X = 2Y，3s² = 3X²/4 - 1 > 0。よって P = (X, X/2)，X² > 4/3 で，P が ℓ 上にあるから k = -3X/2。 -/
theorem midpoint_eq {k : ℝ} {Q₁ Q₂ : Plane} (h : IsInter k Q₁ Q₂) :
    ∃ x < 0, 4 / 3 < x ^ 2 ∧ k = -(3 / 2) * x ∧ midpoint ℝ Q₁ Q₂ = !₂[x, 1 / 2 * x] := by
  obtain ⟨hne, ⟨⟨hC₁, hl₁⟩, h₁⟩, ⟨⟨hC₂, hl₂⟩, h₂⟩⟩ := isInter_iff.1 h
  change Q₁ 0 ^ 2 - Q₁ 1 ^ 2 = 1 at hC₁
  change Q₂ 0 ^ 2 - Q₂ 1 ^ 2 = 1 at hC₂
  change Q₁ 1 = 2 * Q₁ 0 + k at hl₁
  change Q₂ 1 = 2 * Q₂ 0 + k at hl₂
  -- 2点の式の差をとり，ℓ の傾きが 2 であることを使うと (Q₁ 0 - Q₂ 0)(X - 2Y) = 0。
  have hXY : (Q₁ 0 + Q₂ 0) / 2 = 2 * ((Q₁ 1 + Q₂ 1) / 2) := by
    have : (Q₁ 0 - Q₂ 0) * ((Q₁ 0 + Q₂ 0) / 2 - 2 * ((Q₁ 1 + Q₂ 1) / 2)) = 0 := by
      linear_combination (hC₁ - hC₂) / 2 + (Q₁ 1 + Q₂ 1) / 2 * (hl₁ - hl₂)
    linarith [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)]
  have hs := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
  refine ⟨(Q₁ 0 + Q₂ 0) / 2, by linarith, ?_, by linarith, ?_⟩
  · -- 2点の式の和から X² - Y² - 3s² = 1（s = (Q₁ 0 - Q₂ 0)/2）。
    have hY : (Q₁ 1 + Q₂ 1) / 2 = (Q₁ 0 + Q₂ 0) / 4 := by linarith
    have hd : (Q₁ 1 - Q₂ 1) / 2 = Q₁ 0 - Q₂ 0 := by linarith
    have : ((Q₁ 0 + Q₂ 0) / 2) ^ 2 - ((Q₁ 1 + Q₂ 1) / 2) ^ 2 + (Q₁ 0 - Q₂ 0) ^ 2 / 4 -
        ((Q₁ 1 - Q₂ 1) / 2) ^ 2 = 1 := by linear_combination (hC₁ + hC₂) / 2
    rw [hY, hd] at this
    linarith
  · rw [NyushiMath.eq_vec_iff_fin_two, midpoint_eq_smul_add]
    simp only [invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    constructor <;> linarith

/-- (2) (b) 別解（弦の中点）：(ケ)～(ス) 点 P の軌跡は y = (1/2)x の x < -(2/3)√3 の部分。 -/
theorem part2_2 : locus = {P | P 1 = 1 / 2 * P 0 ∧ P 0 < -(2 / 3) * √3} := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  ext P
  constructor
  · rintro ⟨k, _, Q₁, Q₂, h, rfl⟩
    obtain ⟨x, hx, hx2, -, hP⟩ := midpoint_eq h
    rw [hP]
    refine ⟨rfl, ?_⟩
    change x < -(2 / 3) * √3
    have : 2 / 3 * √3 < -x := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by linarith)
    linarith
  · rintro ⟨hy, hx⟩
    have hk : √3 < -(3 / 2) * P 0 := by linarith
    obtain ⟨Q₁, Q₂, h⟩ := exists_isInter hk
    obtain ⟨x, -, -, hkx, hP⟩ := midpoint_eq h
    refine ⟨_, hk, Q₁, Q₂, h, ?_⟩
    rw [hP, NyushiMath.eq_vec_iff_fin_two, show x = P 0 by linarith]
    exact ⟨rfl, hy⟩

end Alt.ChordMidpoint

namespace Alt.Substitution

/-- 1 - √2i を x³ + px + q = 0 に代入し，実部と虚部を比べると p = -1，q = 6。 -/
theorem eq_and_eq {p q : ℝ} (h : aeval (1 - √2 * Complex.I) (f p q) = 0) : p = -1 ∧ q = 6 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2' : 0 < √2 := sqrt_pos.2 (by norm_num)
  have h2c : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast h2
  -- (1 - √2i)³ = -5 - √2i。
  have hval : ((-5 + p + q : ℝ) : ℂ) + ((-√2 * (1 + p) : ℝ) : ℂ) * Complex.I = 0 := by
    rw [aeval_f] at h
    push_cast
    linear_combination h - (3 * √2 ^ 2 - √2 ^ 3 * Complex.I) * Complex.I_sq +
      (3 - √2 * Complex.I) * h2c
  have hre := congrArg Complex.re hval
  have him := congrArg Complex.im hval
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, mul_zero, mul_one, add_zero, zero_add] at hre him
  have hp := (mul_eq_zero.1 him).resolve_left (neg_ne_zero.2 h2'.ne')
  constructor <;> linarith

/-- x³ - x + 6 = (x + 2)(x² - 2x + 3) より，x³ - x + 6 = 0 の3つの解は 1 - √2i，1 + √2i，-2。 -/
theorem isRoots_neg_one_six :
    IsRoots (-1) 6 (1 - √2 * Complex.I) (1 + √2 * Complex.I) (-2) := by
  have h3 := congrArg Polynomial.C one_sub_mul_one_add
  have hf : (f (-1) 6).map (algebraMap ℝ ℂ) =
      (({1 - √2 * Complex.I, 1 + √2 * Complex.I, -2} : Multiset ℂ).map
        fun a ↦ X - Polynomial.C a).prod := by
    simp only [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_ofNat, map_X, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, map_add, map_sub,
      map_mul, map_neg, map_one, map_ofNat] at h3 ⊢
    linear_combination -(X + 2) * h3
  rw [IsRoots, aroots, hf, roots_multiset_prod_X_sub_C]

/-- (3) (a) 別解（解を代入して係数を決める）：(ヌ)～(ヒ) x₁ = 1 - √2i のとき，他の2つの解は 1 + √2i と
-2 であり，p = -1，q = 6。 -/
theorem part3_1 (p q : ℝ) (x₂ x₃ : ℂ) :
    IsRoots p q (1 - √2 * Complex.I) x₂ x₃ ↔
      ({x₂, x₃} : Multiset ℂ) = {1 + √2 * Complex.I, -2} ∧ p = -1 ∧ q = 6 := by
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := eq_and_eq ((mem_iff_of_isRoots h _).2 (Or.inl rfl))
    exact ⟨(Multiset.cons_inj_right _).1 (Eq.trans (Eq.symm h) isRoots_neg_one_six), rfl, rfl⟩
  · rintro ⟨hx, rfl, rfl⟩
    rw [IsRoots, Multiset.insert_eq_cons (1 - √2 * Complex.I), hx]
    exact isRoots_neg_one_six

end Alt.Substitution

namespace Alt.Discriminant

/-- x³ + px + q の判別式は -4p³ - 27q²。 -/
theorem discr_eq (p q : ℝ) : (⟨1, 0, p, q⟩ : Cubic ℝ).discr = -4 * p ^ 3 - 27 * q ^ 2 := by
  simp only [Cubic.discr]
  ring

/-- x³ + px + q = 0 の3つの解が x₁，x₂，x₃ ならば，(x₁ - x₂)²(x₁ - x₃)²(x₂ - x₃)² は判別式
-4p³ - 27q² に等しい。 -/
theorem D_eq {p q : ℝ} {x₁ x₂ x₃ : ℂ} (h : IsRoots p q x₁ x₂ x₃) :
    D x₁ x₂ x₃ = -4 * (p : ℂ) ^ 3 - 27 * (q : ℂ) ^ 2 := by
  let P : Cubic ℝ := ⟨1, 0, p, q⟩
  have hP : P.toPoly = f p q := by simp [P, Cubic.toPoly, f]
  have h3 : (Cubic.map (algebraMap ℝ ℂ) P).roots = {x₁, x₂, x₃} := by
    rw [Cubic.map_roots, hP]
    exact h
  have hd := Cubic.discr_eq_prod_three_roots (φ := algebraMap ℝ ℂ) (P := P) one_ne_zero h3
  rw [discr_eq] at hd
  simp only [P, map_one, Complex.coe_algebraMap] at hd
  push_cast at hd
  rw [D]
  linear_combination -hd

/-- x₁ = 1 が解ならば q = -p - 1。 -/
theorem q_eq {p q : ℝ} {x₂ x₃ : ℂ} (h : IsRoots p q 1 x₂ x₃) : q = -p - 1 := by
  have h1 := (mem_iff_of_isRoots h 1).2 (Or.inl rfl)
  rw [aeval_f] at h1
  have : (q : ℂ) = -p - 1 := by linear_combination h1
  exact_mod_cast this

/-- (3) (b) 別解（3次方程式の判別式）：x₁ = 1 のとき，(フ)～(メ) D = -4p³ - 27p² - 54p - 27。
(モ)(ヤ)(ユ) x³ + px + q = 0 が重解をもつような p の値は -3 と -3/4。 -/
theorem part3_2 :
    (∀ p q x₂ x₃, IsRoots p q 1 x₂ x₃ →
      D 1 x₂ x₃ = -4 * (p : ℂ) ^ 3 - 27 * (p : ℂ) ^ 2 - 54 * (p : ℂ) - 27) ∧
      {p | ∃ q x₂ x₃, IsRoots p q 1 x₂ x₃ ∧ HasMultipleRoot p q} = {-3, -(3 / 4)} := by
  have hD (p q : ℝ) (x₂ x₃ : ℂ) (h : IsRoots p q 1 x₂ x₃) :
      D 1 x₂ x₃ = -4 * (p : ℂ) ^ 3 - 27 * (p : ℂ) ^ 2 - 54 * (p : ℂ) - 27 := by
    rw [D_eq h, q_eq h]
    push_cast
    ring
  refine ⟨hD, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, x₂, x₃, h, hm⟩
    rw [hasMultipleRoot_iff_D_eq_zero h, hD p q x₂ x₃ h] at hm
    have : (p + 3) ^ 2 * (4 * p + 3) = 0 := by
      have : (p + 3 : ℂ) ^ 2 * (4 * p + 3) = 0 := by linear_combination -hm
      exact_mod_cast this
    rcases mul_eq_zero.1 this with h | h
    · left
      linarith [(pow_eq_zero_iff two_ne_zero).1 h]
    · right
      linarith
  · intro hp
    obtain ⟨q, x₂, x₃, h⟩ := exists_isRoots_one p
    refine ⟨q, x₂, x₃, h, (hasMultipleRoot_iff_D_eq_zero h).2 ?_⟩
    rw [hD p q x₂ x₃ h]
    rcases hp with rfl | rfl <;> push_cast <;> norm_num

end Alt.Discriminant

namespace Alt.Factorization

/-- 27/4 - (-4p³ - 27p² - 54p - 27) = (p + 3/2)²(4p + 15)（p = -3/2 で極値をとるから (p + 3/2)² で
割り切れる）。 -/
theorem sub_eq (p : ℝ) :
    27 / 4 - (-4 * p ^ 3 - 27 * p ^ 2 - 54 * p - 27) = (p + 3 / 2) ^ 2 * (4 * p + 15) := by
  ring

/-- (3) (c) 別解（最大値との差の因数分解）：x₁ = 1，-3 ≦ p ≦ 3 とする。(ヨ)(ラ)(リ) D（(b) より実数）の
最大値は 27/4 であり，(ル)(レ) そのときの p の値は -3/2。 -/
theorem part3_3 :
    IsGreatest {d | ∃ p ∈ Set.Icc (-3) 3, IsDValue p d} (27 / 4) ∧
      {p ∈ Set.Icc (-3) 3 | IsDValue p (27 / 4)} = {-(3 / 2)} := by
  have hmem : (-(3 / 2) : ℝ) ∈ Set.Icc (-3) 3 := by norm_num
  have hv : IsDValue (-(3 / 2)) (27 / 4) := isDValue_iff.2 (by norm_num)
  refine ⟨⟨⟨_, hmem, hv⟩, ?_⟩, ?_⟩
  · rintro d ⟨p, hp, hd⟩
    rw [isDValue_iff.1 hd, ← sub_nonneg, sub_eq]
    exact mul_nonneg (sq_nonneg _) (by linarith [hp.1])
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hd⟩
      have h := sub_eq p
      rw [← isDValue_iff.1 hd, sub_self] at h
      have h0 := (mul_eq_zero.1 h.symm).resolve_right (by linarith [hp.1])
      linarith [(pow_eq_zero_iff two_ne_zero).1 h0]
    · rintro rfl
      exact ⟨hmem, hv⟩

end Alt.Factorization

end NyushiMath.TUS.Y2025.SciCommon.Problem01
