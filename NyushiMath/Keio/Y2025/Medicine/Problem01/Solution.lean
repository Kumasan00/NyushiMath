module

public import Mathlib
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.Irrational
import NyushiMath.Lib.RiemannSum
import NyushiMath.Lib.Trigonometric

/-!
# 慶應義塾大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Medicine/Problem01/README.md)

確率変数の確率は，その分布（`ℝ` 上の確率測度）で表す。(1) の表の値は，小数第5位を四捨五入した値とみる。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Medicine.Problem01

open Filter MeasureTheory ProbabilityTheory Real

/-- (1) の p(u)：標準正規分布 N(0, 1) に従う確率変数 Z が 0 ≦ Z ≦ u となる確率。 -/
noncomputable def p (u : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Icc 0 u)

/-- (1) の表の1列：p(u) の小数第5位を四捨五入した値が m / 10000 である。 -/
def TableEntry (u : ℝ) (m : ℤ) : Prop := round (10000 * p u) = m

/-- (1) の表：u = 0.67，1.00，1.64，1.80，2.00，2.50 に対する p(u) の値。 -/
def Table : Prop :=
  TableEntry 0.67 2486 ∧ TableEntry 1.00 3413 ∧ TableEntry 1.64 4495 ∧
    TableEntry 1.80 4641 ∧ TableEntry 2.00 4772 ∧ TableEntry 2.50 4938

/-- (1) の身長（cm）の分布：平均 158，標準偏差 5（分散 5²）の正規分布。 -/
noncomputable def heightDist : Measure ℝ := gaussianReal 158 (5 ^ 2)

/-- (1) の表の値は正しい（主定理 `part1` の仮定 `Table` は満たされる）。 -/
theorem table : Table := by
  sorry

/-- (1) 身長が x cm の生徒は，身長が低い方から 2.5% の中に入る：身長が x cm 以下の生徒の割合が 2.5% 以下
である。 -/
def InLowest (x : ℝ) : Prop := 100 * heightDist.real (Set.Iic x) ≤ 2.5

/-- 標準化：Z が標準正規分布 N(0, 1) に従うとき，X = 158 + 5Z は身長の分布に従う。 -/
theorem heightDist_eq_map : heightDist = (gaussianReal 0 1).map (fun z ↦ 158 + 5 * z) := by
  have h : (fun z : ℝ ↦ 158 + 5 * z) = (158 + ·) ∘ (5 * ·) := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, heightDist]
  congr 1
  · ring
  · ext
    simp

/-- 標準化：a ≦ (X - 158)/5 ≦ b となる確率は a ≦ Z ≦ b となる確率に等しい。 -/
theorem heightDist_Icc (a b : ℝ) :
    heightDist.real (Set.Icc (158 + 5 * a) (158 + 5 * b)) =
      (gaussianReal 0 1).real (Set.Icc a b) := by
  rw [heightDist_eq_map, map_measureReal_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext z
  simp

/-- 標準化：(X - 158)/5 ≦ a となる確率は Z ≦ a となる確率に等しい。 -/
theorem heightDist_Iic (a : ℝ) :
    heightDist.real (Set.Iic (158 + 5 * a)) = (gaussianReal 0 1).real (Set.Iic a) := by
  rw [heightDist_eq_map, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext z
  simp

/-- 標準正規分布の対称性：Z が集合 s に入る確率は，-Z が s に入る確率に等しい。 -/
theorem gaussian_neg {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussianReal 0 1).real ((fun z ↦ -z) ⁻¹' s) = (gaussianReal 0 1).real s := by
  rw [← map_measureReal_apply (by fun_prop) hs, gaussianReal_map_neg, neg_zero]

/-- 対称性により，-u ≦ Z ≦ 0 となる確率は p(u)。 -/
theorem gaussian_Icc_neg_zero (u : ℝ) : (gaussianReal 0 1).real (Set.Icc (-u) 0) = p u := by
  rw [p, ← gaussian_neg measurableSet_Icc]
  congr 1
  ext z
  simp [and_comm]

/-- 標準正規分布では，1点の値をとる確率は 0。 -/
theorem gaussian_singleton (x : ℝ) : (gaussianReal 0 1).real {x} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  simp [measureReal_def]

/-- 0 をはさむ区間の確率：u，v ≧ 0 のとき，-u ≦ Z ≦ v となる確率は p(u) + p(v)。 -/
theorem gaussian_Icc_neg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (gaussianReal 0 1).real (Set.Icc (-u) v) = p u + p v := by
  have hU : Set.Icc (-u) 0 ∪ Set.Icc 0 v = Set.Icc (-u) v :=
    Set.Icc_union_Icc_eq_Icc (by linarith) hv
  have hI : Set.Icc (-u) 0 ∩ Set.Icc 0 v = {0} :=
    Set.Icc_inter_Icc_eq_singleton (by linarith) hv
  have h := measureReal_union_add_inter (μ := gaussianReal 0 1) (s := Set.Icc (-u) 0)
    (measurableSet_Icc (a := (0 : ℝ)) (b := v))
  rwa [hU, hI, gaussian_singleton, add_zero, gaussian_Icc_neg_zero] at h

/-- 対称性により，Z ≦ 0 となる確率は 1/2。 -/
theorem gaussian_Iic_zero : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  have hneg : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Iic 0) := by
    rw [← gaussian_neg measurableSet_Iic]
    congr 1
    ext z
    simp
  have h := measureReal_union_add_inter (μ := gaussianReal 0 1) (s := Set.Iic 0)
    (measurableSet_Ici (a := (0 : ℝ)))
  rw [Set.Iic_union_Ici, Set.Iic_inter_Ici, Set.Icc_self, gaussian_singleton, hneg,
    probReal_univ] at h
  linarith

/-- u ≧ 0 のとき，Z ≦ -u となる確率は 0.5 - p(u)。 -/
theorem gaussian_Iic_neg {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real (Set.Iic (-u)) = 1 / 2 - p u := by
  have hU : Set.Iic (-u) ∪ Set.Icc (-u) 0 = Set.Iic 0 := Set.Iic_union_Icc_eq_Iic (by linarith)
  have hI : Set.Iic (-u) ∩ Set.Icc (-u) 0 = {-u} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff]
    exact ⟨fun h ↦ le_antisymm h.1 h.2.1, fun h ↦ ⟨h.le, h.ge, by linarith⟩⟩
  have h := measureReal_union_add_inter (μ := gaussianReal 0 1) (s := Set.Iic (-u))
    (measurableSet_Icc (a := -u) (b := (0 : ℝ)))
  rw [hU, hI, gaussian_singleton, gaussian_Icc_neg_zero, gaussian_Iic_zero] at h
  linarith

/-- (1) (あ) 身長が 153 cm 以上 170.5 cm 以下の生徒の割合は p(1.00) + p(2.50)。 -/
theorem height_middle : heightDist.real (Set.Icc 153 170.5) = p 1.00 + p 2.50 := by
  rw [← gaussian_Icc_neg (by norm_num) (by norm_num), ← heightDist_Icc]
  norm_num

/-- (1) (い) 身長が 148 cm 以下の生徒の割合は 0.5 - p(2.00)。 -/
theorem height_le_148 : heightDist.real (Set.Iic 148) = 1 / 2 - p 2.00 := by
  rw [← gaussian_Iic_neg (by norm_num), ← heightDist_Iic]
  norm_num

/-- (1) (い) 身長が 149 cm 以下の生徒の割合は 0.5 - p(1.80)。 -/
theorem height_le_149 : heightDist.real (Set.Iic 149) = 1 / 2 - p 1.80 := by
  rw [← gaussian_Iic_neg (by norm_num), ← heightDist_Iic]
  norm_num

/-- 表の値 m/10000 と p(u) の誤差は 0.00005 以下。 -/
theorem TableEntry.bounds {u : ℝ} {m : ℤ} (h : TableEntry u m) :
    (m - 1 / 2) / 10000 ≤ p u ∧ p u < (m + 1 / 2) / 10000 := by
  have := round_eq_iff.1 h
  constructor <;> linarith [this.1, this.2]

/-- (1) (あ) 身長が 153 cm 以上 170.5 cm 以下の生徒の割合（%）は，小数第1位を四捨五入すると 84。
(い) 「身長が n cm 以下の生徒は，低い方から 2.5% の中に入る」が成り立つ最も大きい整数 n は 148
（逆向きの「2.5% の中に入る生徒の身長は n cm 以下」と読むと，最も大きい n は存在しない）。 -/
theorem part1 (h : Table) :
    round (100 * heightDist.real (Set.Icc 153 170.5)) = 84 ∧
      IsGreatest {n : ℤ | ∀ x : ℝ, x ≤ n → InLowest x} 148 := by
  obtain ⟨-, h1, -, h18, h2, h25⟩ := h
  have b1 := h1.bounds
  have b18 := h18.bounds
  have b2 := h2.bounds
  have b25 := h25.bounds
  push_cast at b1 b18 b2 b25
  refine ⟨?_, ?_, ?_⟩
  -- (あ) p(1.00) + p(2.50) は 0.8351（誤差 0.0001 以下）。
  · rw [height_middle, round_eq_iff]
    push_cast
    constructor <;> linarith [b1.1, b1.2, b25.1, b25.2]
  -- (い) 148 cm 以下の割合は 0.5 - p(2.00) = 0.0228 で，2.5% 以下。
  · intro x hx
    have hmono : heightDist.real (Set.Iic x) ≤ heightDist.real (Set.Iic 148) := by
      have : IsProbabilityMeasure heightDist := by unfold heightDist; infer_instance
      exact measureReal_mono (Set.Iic_subset_Iic.2 (by exact_mod_cast hx))
    rw [height_le_148] at hmono
    unfold InLowest
    norm_num
    linarith [b2.1]
  -- 149 cm 以下の割合は 0.5 - p(1.80) = 0.0359 で，2.5% を超える。
  · intro n hn
    by_contra! hlt
    have h149 : InLowest 149 := hn 149 (by exact_mod_cast (by omega : (149 : ℤ) ≤ n))
    rw [InLowest, height_le_149] at h149
    norm_num at h149
    linarith [b18.2]

/-- (2) の条件：f は，とりうる値の範囲が a ≦ X ≦ b である連続型確率変数 X の確率密度関数である
（a ≦ x ≦ b で f(x) ≧ 0，全確率 ∫ₐᵇ f(x) dx は 1）。 -/
def IsDensity (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc a b, 0 ≤ f x) ∧ ∫ x in a..b, f x = 1

/-- (2) 部分積分により ∫₁ᵉ x log x dx = (e² + 1)/4。 -/
theorem integral_mul_log : ∫ x in (1 : ℝ)..exp 1, x * log x = (exp 1 ^ 2 + 1) / 4 := by
  have he : (1 : ℝ) ≤ exp 1 := one_le_exp zero_le_one
  have hpos : ∀ x ∈ Set.uIcc 1 (exp 1), 0 < x := fun x hx ↦ by
    rw [Set.uIcc_of_le he] at hx
    linarith [hx.1]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1) (b := exp 1)
    (u := log) (u' := fun x ↦ x⁻¹) (v := fun x ↦ x ^ 2 / 2) (v' := fun x ↦ x)
    (fun x hx ↦ hasDerivAt_log (hpos x hx).ne')
    (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).div_const 2)
    (ContinuousOn.intervalIntegrable fun x hx ↦
      (continuousAt_inv₀ (hpos x hx).ne').continuousWithinAt)
    (continuous_id'.intervalIntegrable _ _)
  have hrest : ∫ x in (1 : ℝ)..exp 1, x⁻¹ * (x ^ 2 / 2) = (exp 1 ^ 2 - 1) / 4 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ x / 2) fun x hx ↦ by
      have := (hpos x hx).ne'
      field_simp]
    rw [intervalIntegral.integral_div, integral_id]
    ring
  simp_rw [mul_comm _ (log _)]
  rw [hparts, hrest, log_exp, log_one]
  ring

/-- (2) (う) f(x) = rx log x（1 ≦ x ≦ e）が確率密度関数になるのは r = 4/(e² + 1) のとき。 -/
theorem part2 (r : ℝ) :
    IsDensity 1 (exp 1) (fun x ↦ r * x * log x) ↔ r = 4 / (exp 1 ^ 2 + 1) := by
  have hE : (0 : ℝ) < exp 1 ^ 2 + 1 := by positivity
  have hint : ∫ x in (1 : ℝ)..exp 1, r * x * log x = r * ((exp 1 ^ 2 + 1) / 4) := by
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_mul_log]
  rw [IsDensity, hint, eq_div_iff hE.ne']
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    refine ⟨fun x hx ↦ ?_, by linarith⟩
    have hr : 0 < r := pos_of_mul_pos_left (by rw [h]; norm_num) hE.le
    exact mul_nonneg (mul_nonneg hr.le (by linarith [hx.1])) (log_nonneg hx.1)

/-- (3) 区分求積法：求める極限は ∫₀¹ sin³(πx/2) dx。 -/
theorem tendsto_sum_sin_pow_three :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, sin (k * π / (2 * n)) ^ 3)
      atTop (nhds (∫ x in (0 : ℝ)..1, sin (π / 2 * x) ^ 3)) := by
  have h := NyushiMath.tendsto_sum_Icc_div (f := fun x ↦ sin (π / 2 * x) ^ 3)
    (by fun_prop)
  refine h.congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_mul_div_comm, mul_comm π]

/-- (3) t = πx/2 とおくと ∫₀¹ sin³(πx/2) dx = (2/π)∫₀^{π/2} sin³ t dt = 4/(3π)。 -/
theorem integral_sin_pow_three_half_pi :
    ∫ x in (0 : ℝ)..1, sin (π / 2 * x) ^ 3 = 4 / (3 * π) := by
  have hπ := pi_pos.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun t ↦ sin t ^ 3) (by positivity),
    integral_sin_pow_three, mul_zero, mul_one, cos_zero, cos_pi_div_two, smul_eq_mul]
  field_simp
  norm_num

/-- (3) (え) (1/n) Σ_{k=1}^{n} sin³(kπ/(2n)) の極限は 4/(3π)。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, sin (k * π / (2 * n)) ^ 3)
      atTop (nhds (4 / (3 * π))) := by
  rw [← integral_sin_pow_three_half_pi]
  exact tendsto_sum_sin_pow_three

/-- (4) の条件：α，β，γ は方程式 z³ = 12(1 + √3 i) の異なる3つの解である。 -/
def IsRoots (α β γ : ℂ) : Prop :=
  α ≠ β ∧ β ≠ γ ∧ γ ≠ α ∧ ∀ z ∈ ({α, β, γ} : Set ℂ), z ^ 3 = 12 * (1 + √3 * Complex.I)

/-- (4) の解の絶対値 2·3^{1/3}（3乗すると 24）。 -/
noncomputable def radius : ℝ := 2 * 3 ^ (1 / 3 : ℝ)

/-- (4) の解の絶対値は正。 -/
theorem radius_pos : 0 < radius := by
  unfold radius
  positivity

/-- (4) 絶対値の3乗：(2·3^{1/3})³ = 24。 -/
theorem radius_pow_three : radius ^ 3 = 24 := by
  rw [radius, mul_pow, ← rpow_natCast (3 ^ (1 / 3 : ℝ)), ← rpow_mul (by norm_num)]
  norm_num

/-- (4) の方程式の解を極形式で表したもの：絶対値が 2·3^{1/3}，偏角が π/9 + 2kπ/3。 -/
noncomputable def root (k : ℕ) : ℂ :=
  radius * (cos (π / 9 + 2 * k * π / 3) + sin (π / 9 + 2 * k * π / 3) * Complex.I)

/-- (4) 右辺の極形式：12(1 + √3 i) = 24(cos(π/3) + i sin(π/3))。 -/
theorem rhs_eq_polar :
    (12 * (1 + √3 * Complex.I) : ℂ) =
      (24 : ℝ) * (cos (π / 3) + sin (π / 3) * Complex.I) := by
  rw [cos_pi_div_three, sin_pi_div_three]
  push_cast
  ring

/-- (4) ド・モアブルの定理により，`root k` は方程式の解である。 -/
theorem root_pow_three (k : ℕ) : root k ^ 3 = 12 * (1 + √3 * Complex.I) := by
  have hθ : ((3 : ℕ) : ℝ) * (π / 9 + 2 * k * π / 3) = π / 3 + k * (2 * π) := by
    push_cast
    ring
  rw [root, NyushiMath.polar_pow, hθ, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi,
    radius_pow_three, rhs_eq_polar]

/-- (4) 絶対値と偏角を比べると，方程式の解は偏角が π/9，7π/9，13π/9 の3つに限る。 -/
theorem eq_root {z : ℂ} (hz : z ^ 3 = 12 * (1 + √3 * Complex.I)) :
    z = root 0 ∨ z = root 1 ∨ z = root 2 := by
  obtain ⟨θ, hθ₀, hθ, hzθ⟩ := NyushiMath.exists_eq_polar_zero z
  -- 絶対値：|z|³ = 24
  have hr : ‖z‖ = radius := by
    refine (pow_left_inj₀ (norm_nonneg z) radius_pos.le three_ne_zero).1 ?_
    rw [← norm_pow, hz, rhs_eq_polar, NyushiMath.norm_polar (by norm_num), radius_pow_three]
  -- 偏角：3θ = π/3 + 2nπ
  have h3 : (24 : ℝ) * (cos ((3 : ℕ) * θ) + sin ((3 : ℕ) * θ) * Complex.I) =
      (24 : ℝ) * (cos (π / 3) + sin (π / 3) * Complex.I : ℂ) := by
    rw [← rhs_eq_polar, ← hz, ← radius_pow_three, ← NyushiMath.polar_pow, ← hr, ← hzθ]
  have h3' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num)) h3
  have hc := congrArg Complex.re h3'
  have hs := congrArg Complex.im h3'
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at hc hs
  obtain ⟨n, hn⟩ := NyushiMath.cos_eq_cos_and_sin_eq_sin_iff.1 ⟨hc.symm, hs.symm⟩
  push_cast at hn
  have hθn : θ = π / 9 + 2 * n * π / 3 := by linarith
  -- 0 ≦ θ < 2π より n = 0，1，2
  have hn0 : 0 ≤ n := by
    have : (-1 : ℝ) < n := by nlinarith [pi_pos]
    have : -1 < n := by exact_mod_cast this
    omega
  have hn3 : n < 3 := by
    have : (n : ℝ) < 3 := by nlinarith [pi_pos]
    exact_mod_cast this
  have key : z = root n.toNat := by
    have : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn0
    rw [root, this, ← hθn, ← hr]
    exact hzθ
  obtain h | h | h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · exact Or.inl (by simpa [h] using key)
  · exact Or.inr (Or.inl (by simpa [h] using key))
  · exact Or.inr (Or.inr (by simpa [h] using key))

/-- (4) 偏角の異なる解は異なる：`root 0`，`root 1`，`root 2` の番号は値で決まる。 -/
theorem root_injOn {j k : ℕ} (hj : j < 3) (hk : k < 3) (h : root j = root k) : j = k := by
  have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hj
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hk
  have := (NyushiMath.polar_unique_zero radius_pos radius_pos (by positivity)
    (by nlinarith [pi_pos]) (by positivity) (by nlinarith [pi_pos]) h).2
  have : (j : ℝ) * π = k * π := by linarith
  exact_mod_cast mul_right_cancel₀ pi_pos.ne' this

/-- (4) の方程式は異なる3つの解をもつ。 -/
theorem exists_isRoots : ∃ α β γ, IsRoots α β γ := by
  refine ⟨root 0, root 1, root 2, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · exact absurd (root_injOn (by norm_num) (by norm_num) h) (by norm_num)
  · exact absurd (root_injOn (by norm_num) (by norm_num) h) (by norm_num)
  · exact absurd (root_injOn (by norm_num) (by norm_num) h) (by norm_num)
  · rintro z (rfl | rfl | rfl) <;> exact root_pow_three _

/-- (4) の複素数平面上の △ABC の面積。頂点は A(α)，B(β)，C(γ)。 -/
noncomputable def area (α β γ : ℂ) : ℝ := (volume (convexHull ℝ {α, β, γ})).toReal

/-- (4) 方程式の異なる3つの解は，全体として `root 0`，`root 1`，`root 2` に一致する。 -/
theorem IsRoots.set_eq {α β γ : ℂ} (h : IsRoots α β γ) :
    ({α, β, γ} : Set ℂ) = {root 0, root 1, root 2} := by
  obtain ⟨hαβ, hβγ, hγα, hz⟩ := h
  refine Set.eq_of_subset_of_ncard_le (fun z hmem ↦ eq_root (hz z hmem)) ?_ (Set.toFinite _)
  rw [Set.ncard_eq_three.2 ⟨α, β, γ, hαβ, hγα.symm, hβγ, rfl⟩]
  calc ({root 0, root 1, root 2} : Set ℂ).ncard
      ≤ ({root 1, root 2} : Set ℂ).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ 3 := by linarith [Set.ncard_insert_le (root 1) {root 2}, Set.ncard_singleton (root 2)]

/-- (4) 絶対値が r で偏角が θ，θ + 2π/3，θ + 4π/3 の3点を頂点とする三角形（外心が原点の正三角形）の面積は
3·½r² sin(2π/3) = (3√3/4)r²。 -/
theorem area_equilateral (r θ : ℝ) :
    area (r * (cos θ + sin θ * Complex.I))
      (r * (cos (θ + 2 * π / 3) + sin (θ + 2 * π / 3) * Complex.I))
      (r * (cos (θ + 4 * π / 3) + sin (θ + 4 * π / 3) * Complex.I)) = 3 * √3 / 4 * r ^ 2 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h1 := sin_sq_add_cos_sq θ
  rw [area, NyushiMath.area_triangle_complex, cos_add, sin_add, cos_add, sin_add,
    NyushiMath.cos_two_pi_div_three, NyushiMath.sin_two_pi_div_three,
    NyushiMath.cos_four_pi_div_three, NyushiMath.sin_four_pi_div_three]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  rw [show ∀ x : ℝ, |x| / 2 = 3 * √3 / 4 * r ^ 2 ↔ |x| = 3 * √3 / 2 * r ^ 2 from
    fun x ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  rw [← abs_of_nonneg (by positivity : 0 ≤ 3 * √3 / 2 * r ^ 2)]
  congr 1
  linear_combination (3 * √3 / 2 * r ^ 2) * h1

/-- (4) (3√3/4)(2·3^{1/3})² = 3^{13/6}。 -/
theorem area_value : 3 * √3 / 4 * radius ^ 2 = (3 : ℝ) ^ (13 / 6 : ℝ) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [radius, mul_pow, ← rpow_natCast (3 ^ (1 / 3 : ℝ)), ← rpow_mul h3.le, sqrt_eq_rpow,
    show (13 / 6 : ℝ) = 1 + 1 / 2 + 1 / 3 * (2 : ℕ) by norm_num, rpow_add h3, rpow_add h3, rpow_one]
  ring

/-- (4) △ABC の面積は 3^{13/6}。 -/
theorem area_eq {α β γ : ℂ} (h : IsRoots α β γ) : area α β γ = 3 ^ (13 / 6 : ℝ) := by
  have h' := area_equilateral radius (π / 9)
  rw [area_value] at h'
  rw [← h', area, h.set_eq, area, root, root, root]
  congr 6 <;> (push_cast; ring_nf)

/-- (4) 3ˢ = 3ᵗ となるのは s = t のとき。 -/
theorem three_rpow_inj (s t : ℝ) : (3 : ℝ) ^ s = 3 ^ t ↔ s = t :=
  (strictMono_rpow_of_base_gt_one (by norm_num)).injective.eq_iff

/-- (4) (お) △ABC の面積を 3ˢ と表すと，s = 13/6。 -/
theorem part4 {α β γ : ℂ} (h : IsRoots α β γ) (s : ℝ) :
    area α β γ = 3 ^ s ↔ s = 13 / 6 := by
  rw [area_eq h, three_rpow_inj, eq_comm]

/-- (5) の条件：c ≠ 0 または d ≠ 0，a ≧ 0，b ≧ 0，(a√2 + b)/(c√2 + d) = 2√2，ad + bc = 18。 -/
def Admissible (a b c d : ℤ) : Prop :=
  (c ≠ 0 ∨ d ≠ 0) ∧ 0 ≤ a ∧ 0 ≤ b ∧ (a * √2 + b) / (c * √2 + d) = 2 * √2 ∧ a * d + b * c = 18

/-- (5) 無理数の相等：√2 が無理数であることから，整数 a，b，c，d について a√2 + b = 2√2(c√2 + d) と
なるのは a = 2d，b = 4c のとき。 -/
theorem eq_iff_coeff (a b c d : ℤ) :
    (a * √2 + b : ℝ) = 2 * √2 * (c * √2 + d) ↔ a = 2 * d ∧ b = 4 * c := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  constructor
  · intro h
    have := NyushiMath.eq_of_add_mul_irrational irrational_sqrt_two (p := b) (q := a)
      (p' := 4 * c) (q' := 2 * d) (by
        push_cast
        linear_combination h + 2 * c * h2)
    exact ⟨by exact_mod_cast this.2, by exact_mod_cast this.1⟩
  · rintro ⟨rfl, rfl⟩
    push_cast
    linear_combination (-2 * c) * h2

/-- (5) c ≠ 0 または d ≠ 0 のとき，√2 が無理数であることから，分母 c√2 + d は 0 でない。 -/
theorem denom_ne_zero {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) : (c * √2 + d : ℝ) ≠ 0 := by
  intro h0
  have := NyushiMath.eq_zero_of_add_mul_irrational irrational_sqrt_two (p := d) (q := c) (by
    push_cast
    linear_combination h0)
  have hd : d = 0 := by exact_mod_cast this.1
  have hc : c = 0 := by exact_mod_cast this.2
  exact h.elim (· hc) (· hd)

/-- (5) 2c² + d² = 9 を満たす 0 以上の整数 c，d の組は (0, 3)，(2, 1)（c = 0，1，2 を調べる）。 -/
theorem eq_of_sq_add_sq {c d : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : 2 * c ^ 2 + d ^ 2 = 9) :
    c = 0 ∧ d = 3 ∨ c = 2 ∧ d = 1 := by
  have hc2 : c ≤ 2 := by nlinarith [sq_nonneg d]
  have hd3 : d ≤ 3 := by nlinarith [sq_nonneg c]
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  · exact Or.inl ⟨rfl, by nlinarith⟩
  -- c = 1 のとき d² = 7 となる整数 d はない。
  · obtain h' | h' : d ≤ 2 ∨ d = 3 := by omega
    · nlinarith
    · subst h'
      norm_num at h
  · exact Or.inr ⟨rfl, by nlinarith⟩

/-- (5) 条件を満たす整数の組 (a, b, c, d) は (6, 0, 0, 3)，(2, 8, 2, 1)。 -/
theorem part5 :
    {(a, b, c, d) : ℤ × ℤ × ℤ × ℤ | Admissible a b c d} = {(6, 0, 0, 3), (2, 8, 2, 1)} := by
  ext ⟨a, b, c, d⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hcd, ha, hb, hq, h18⟩
    rw [div_eq_iff (denom_ne_zero hcd), eq_iff_coeff] at hq
    obtain ⟨rfl, rfl⟩ := hq
    rcases eq_of_sq_add_sq (c := c) (d := d) (by omega) (by omega) (by linarith) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · have hmem {a b c d : ℤ} (hcd : c ≠ 0 ∨ d ≠ 0) (hq : a = 2 * d ∧ b = 4 * c) :
        (a * √2 + b : ℝ) / (c * √2 + d) = 2 * √2 := by
      rw [div_eq_iff (denom_ne_zero hcd), eq_iff_coeff]
      exact hq
    rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact ⟨by norm_num, by norm_num, by norm_num, hmem (by norm_num) (by norm_num), by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, hmem (by norm_num) (by norm_num), by norm_num⟩

namespace Alt.TripleAngle

/-- 3倍角の公式により sin³ t = (3 sin t - sin 3t)/4 と次数を下げて積分すると，
∫₀¹ sin³(πx/2) dx = 4/(3π)。 -/
theorem integral_sin_pow_three_half_pi :
    ∫ x in (0 : ℝ)..1, sin (π / 2 * x) ^ 3 = 4 / (3 * π) := by
  have hπ := pi_pos.ne'
  have hred (x : ℝ) : sin (π / 2 * x) ^ 3 =
      3 / 4 * sin (π / 2 * x) - 1 / 4 * sin (3 * π / 2 * x) := by
    rw [show 3 * π / 2 * x = 3 * (π / 2 * x) by ring, sin_three_mul]
    ring
  simp_rw [hred]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left sin (by positivity),
    intervalIntegral.integral_comp_mul_left sin (by positivity), integral_sin, integral_sin,
    mul_zero, mul_zero, mul_one, mul_one, cos_zero, cos_pi_div_two,
    NyushiMath.cos_three_pi_div_two, smul_eq_mul, smul_eq_mul]
  field_simp
  norm_num

/-- (3) 別解（3倍角の公式）：(え) (1/n) Σ_{k=1}^{n} sin³(kπ/(2n)) の極限は 4/(3π)。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, sin (k * π / (2 * n)) ^ 3)
      atTop (nhds (4 / (3 * π))) := by
  rw [← integral_sin_pow_three_half_pi]
  exact tendsto_sum_sin_pow_three

end Alt.TripleAngle

namespace Alt.CubeRoot

/-- 3乗が等しい異なる2数の関係：α³ = β³，α ≠ β ならば α² + αβ + β² = 0。 -/
theorem sq_add_mul_add_sq {α β : ℂ} (hne : α ≠ β) (h : α ^ 3 = β ^ 3) :
    α ^ 2 + α * β + β ^ 2 = 0 := by
  refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hne)
  linear_combination h

/-- 方程式 z³ = k の異なる3つの解の和は 0（β，γ は x² + αx + α² = 0 の2解）。 -/
theorem sum_eq_zero {α β γ : ℂ} (h : IsRoots α β γ) : α + β + γ = 0 := by
  obtain ⟨hαβ, hβγ, hγα, hz⟩ := h
  have hα := hz α (by simp)
  have hβ := hz β (by simp)
  have hγ := hz γ (by simp)
  have h1 := sq_add_mul_add_sq hαβ (hα.trans hβ.symm)
  have h2 := sq_add_mul_add_sq hγα.symm (hα.trans hγ.symm)
  refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hβγ)
  linear_combination h1 - h2

/-- 1 の虚数立方根 w（w² + w + 1 = 0）の実部は -1/2，虚部の2乗は 3/4。 -/
theorem re_im_of_sq_add_self_add_one {w : ℂ} (h : w ^ 2 + w + 1 = 0) :
    w.re = -1 / 2 ∧ w.im ^ 2 = 3 / 4 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, Complex.add_im,
    Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
  have hne : w.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg (w.re + 1 / 2)]
  have hr : w.re = -1 / 2 := by
    have : w.im * (2 * w.re + 1) = 0 := by linear_combination him
    linarith [(mul_eq_zero.1 this).resolve_left hne]
  refine ⟨hr, ?_⟩
  rw [hr] at hre
  linarith

/-- △ABC の面積は (3√3/4)|α|²（β = wα，γ = -α - β を面積の公式に代入する）。 -/
theorem area_eq_normSq {α β γ : ℂ} (h : IsRoots α β γ) :
    area α β γ = 3 * √3 / 4 * ‖α‖ ^ 2 := by
  have hsum := sum_eq_zero h
  obtain ⟨hαβ, -, -, hz⟩ := h
  have hα := hz α (by simp)
  have hβ := hz β (by simp)
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := congrArg Complex.re hα
    norm_num at this
  obtain ⟨w, rfl⟩ : ∃ w, β = w * α := ⟨β / α, (div_mul_cancel₀ β hα0).symm⟩
  have hw : w ^ 2 + w + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 hα0)
    linear_combination sq_add_mul_add_sq hαβ (hα.trans hβ.symm)
  obtain ⟨hre, him⟩ := re_im_of_sq_add_self_add_one hw
  obtain rfl : γ = -α - w * α := by linear_combination hsum
  -- conj(β - α)(γ - α) の虚部は 3 Im(w)|α|²
  have him3 : ((starRingEnd ℂ) (w * α - α) * (-α - w * α - α)).im = 3 * w.im * ‖α‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im]
    ring
  have habs : |w.im| = √3 / 2 := by
    rw [← sqrt_sq_eq_abs, him, sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [area, NyushiMath.area_triangle_complex, him3, abs_mul, abs_mul, habs,
    abs_of_nonneg (sq_nonneg ‖α‖)]
  norm_num
  ring

/-- (4) 別解（1 の虚数立方根）：(お) △ABC の面積を 3ˢ と表すと，s = 13/6。 -/
theorem part4 {α β γ : ℂ} (h : IsRoots α β γ) (s : ℝ) :
    area α β γ = 3 ^ s ↔ s = 13 / 6 := by
  have hr : ‖α‖ = radius := by
    refine (pow_left_inj₀ (norm_nonneg α) radius_pos.le three_ne_zero).1 ?_
    rw [← norm_pow, h.2.2.2 α (by simp), rhs_eq_polar, NyushiMath.norm_polar (by norm_num),
      radius_pow_three]
  rw [area_eq_normSq h, hr, area_value, three_rpow_inj, eq_comm]

end Alt.CubeRoot

end NyushiMath.Keio.Y2025.Medicine.Problem01
