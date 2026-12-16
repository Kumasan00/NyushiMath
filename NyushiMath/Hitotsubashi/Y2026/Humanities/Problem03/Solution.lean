module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 一橋大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/Humanities/Problem03/README.md)

3次関数 f(x) は次数がちょうど 3 の `ℝ[X]` の元とし，x の関数としては `f.eval` で表す。
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.Humanities.Problem03

open Polynomial

/-- 条件 (i)(ii)(iii)：f(x) は3次関数で 3 次の項の係数は 1，f(x) は x = α と x = β において
極値をとり，-2 ≤ α ≤ -1 かつ 1 ≤ β ≤ 2。 -/
def Cond (f : ℝ[X]) (α β : ℝ) : Prop :=
  f.natDegree = 3 ∧ f.coeff 3 = 1 ∧
    IsLocalExtr f.eval α ∧ IsLocalExtr f.eval β ∧
    -2 ≤ α ∧ α ≤ -1 ∧ 1 ≤ β ∧ β ≤ 2

/-- 3 次の項の係数が 1 の3次関数は f(x) = x³ + a x² + b x + c（a, b, c は f の係数）と書ける。 -/
theorem eval_eq {f : ℝ[X]} (hdeg : f.natDegree = 3) (hc : f.coeff 3 = 1) (x : ℝ) :
    f.eval x = x ^ 3 + f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 := by
  rw [eval_eq_sum_range, hdeg]
  simp [Finset.sum_range_succ, hc]
  ring

/-- f(x) = x³ + a x² + b x + c が x = t で極値をとるならば f'(t) = 3t² + 2at + b = 0。 -/
theorem deriv_eq_zero {f : ℝ[X]} (hdeg : f.natDegree = 3) (hc : f.coeff 3 = 1) {t : ℝ}
    (h : IsLocalExtr f.eval t) : 3 * t ^ 2 + 2 * f.coeff 2 * t + f.coeff 1 = 0 := by
  have hf : f.eval = fun x ↦ x ^ 3 + f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 :=
    funext (eval_eq hdeg hc)
  rw [hf] at h
  have hd : HasDerivAt (fun x ↦ x ^ 3 + f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0)
      (3 * t ^ 2 + 2 * f.coeff 2 * t + f.coeff 1) t := by
    have := ((((hasDerivAt_pow 3 t).add ((hasDerivAt_pow 2 t).const_mul (f.coeff 2))).add
      ((hasDerivAt_id t).const_mul (f.coeff 1))).add_const (f.coeff 0))
    convert this using 1
    · simp
    · ring
  exact h.hasDerivAt_eq_zero hd

/-- f'(α) = f'(β) = 0（α ≠ β）より f'(x) = 3(x - α)(x - β)，すなわち a = -3(α + β)/2，b = 3αβ。 -/
theorem coeff_eq {a b α β : ℝ} (hne : α ≠ β) (hα : 3 * α ^ 2 + 2 * a * α + b = 0)
    (hβ : 3 * β ^ 2 + 2 * a * β + b = 0) : a = -3 * (α + β) / 2 ∧ b = 3 * α * β := by
  have h : (β - α) * (3 * (α + β) + 2 * a) = 0 := by linear_combination hβ - hα
  have ha := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne.symm)
  constructor
  · linarith
  · have : a = -3 * (α + β) / 2 := by linarith
    subst this
    linear_combination hα

/-- 条件を満たすとき，傾き k は -(β - α)²/2 に等しい。 -/
theorem slope_eq {f : ℝ[X]} {α β : ℝ} (h : Cond f α β) :
    (f.eval β - f.eval α) / (β - α) = -(β - α) ^ 2 / 2 := by
  obtain ⟨hdeg, hc, hα, hβ, -, hα₂, hβ₁, -⟩ := h
  have hne : β - α ≠ 0 := by linarith
  obtain ⟨ha, hb⟩ := coeff_eq (by linarith) (deriv_eq_zero hdeg hc hα) (deriv_eq_zero hdeg hc hβ)
  rw [eval_eq hdeg hc, eval_eq hdeg hc, ha, hb]
  field_simp
  ring

/-- 1 ≤ β ≤ 2 のとき，f(x) = x³ - 3β²x と α = -β は条件を満たす（x = -β で極大，x = β で極小）。 -/
theorem cond_of_mem {β : ℝ} (h₁ : 1 ≤ β) (h₂ : β ≤ 2) :
    Cond (X ^ 3 - C (3 * β ^ 2) * X) (-β) β := by
  have hf (x : ℝ) : (X ^ 3 - C (3 * β ^ 2) * X : ℝ[X]).eval x = x ^ 3 - 3 * β ^ 2 * x := by
    simp
  refine ⟨by compute_degree!, by rw [coeff_sub, coeff_X_pow, coeff_C_mul_X]; norm_num, ?_, ?_,
    by linarith, by linarith, h₁, h₂⟩
  · refine IsMaxFilter.isExtrFilter ?_
    filter_upwards [Iio_mem_nhds (by linarith : -β < 2 * β)] with x hx
    rw [hf, hf]
    nlinarith [mul_nonneg (sq_nonneg (x + β)) (by linarith [Set.mem_Iio.1 hx] : 0 ≤ 2 * β - x)]
  · refine IsMinFilter.isExtrFilter ?_
    filter_upwards [Ioi_mem_nhds (by linarith : -2 * β < β)] with x hx
    rw [hf, hf]
    nlinarith [mul_nonneg (sq_nonneg (x - β)) (by linarith [Set.mem_Ioi.1 hx] : 0 ≤ x + 2 * β)]


/-- 2点 (α, f(α)), (β, f(β)) を通る直線の傾き k のとり得る値の範囲は -8 ≤ k ≤ -2 である。 -/
theorem main (k : ℝ) :
    (∃ (f : ℝ[X]) (α β : ℝ), Cond f α β ∧ (f.eval β - f.eval α) / (β - α) = k) ↔
      k ∈ Set.Icc (-8) (-2) := by
  constructor
  · rintro ⟨f, α, β, h, rfl⟩
    rw [slope_eq h]
    obtain ⟨-, -, -, -, h₁, h₂, h₃, h₄⟩ := h
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ -k / 2)
    have hnn := Real.sqrt_nonneg (-k / 2)
    have hβ₁ : 1 ≤ Real.sqrt (-k / 2) := by nlinarith
    have hβ₂ : Real.sqrt (-k / 2) ≤ 2 := by nlinarith
    refine ⟨_, _, _, cond_of_mem hβ₁ hβ₂, ?_⟩
    rw [slope_eq (cond_of_mem hβ₁ hβ₂)]
    linear_combination (-2 : ℝ) * hsq

namespace Alt.Integral

/-- 条件を満たすとき，f'(x) = 3(x - α)(x - β)（f'(x) は 2 次の係数が 3 で x = α, β を解にもつ）。 -/
theorem hasDerivAt_eval {f : ℝ[X]} {α β : ℝ} (h : Cond f α β) (x : ℝ) :
    HasDerivAt f.eval (3 * ((x - α) * (x - β))) x := by
  obtain ⟨hdeg, hc, hα, hβ, -, hα₂, hβ₁, -⟩ := h
  obtain ⟨ha, hb⟩ := coeff_eq (by linarith) (deriv_eq_zero hdeg hc hα) (deriv_eq_zero hdeg hc hβ)
  have hf : f.eval = fun x ↦ x ^ 3 + f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 :=
    funext (eval_eq hdeg hc)
  rw [hf]
  have := ((((hasDerivAt_pow 3 x).add ((hasDerivAt_pow 2 x).const_mul (f.coeff 2))).add
    ((hasDerivAt_id x).const_mul (f.coeff 1))).add_const (f.coeff 0))
  convert this using 1
  · simp
  · rw [ha, hb]
    simp
    ring

/-- 条件を満たすとき，f(β) - f(α) = ∫_α^β f'(x) dx = 3∫_α^β (x - α)(x - β) dx = -(β - α)³/2
（1/6公式）。 -/
theorem eval_sub_eval {f : ℝ[X]} {α β : ℝ} (h : Cond f α β) :
    f.eval β - f.eval α = -(β - α) ^ 3 / 2 := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_eval h x)
    ((by fun_prop : Continuous fun x : ℝ ↦ 3 * ((x - α) * (x - β))).intervalIntegrable α β),
    intervalIntegral.integral_const_mul, NyushiMath.integral_sub_mul_sub]
  ring

/-- 条件を満たすとき，傾き k は (f(β) - f(α))/(β - α) = -(β - α)²/2 に等しい。 -/
theorem slope_eq_neg_sq_div_two {f : ℝ[X]} {α β : ℝ} (h : Cond f α β) :
    (f.eval β - f.eval α) / (β - α) = -(β - α) ^ 2 / 2 := by
  have hne : β - α ≠ 0 := by
    obtain ⟨-, -, -, -, -, hα₂, hβ₁, -⟩ := h
    linarith
  rw [eval_sub_eval h, div_eq_iff hne]
  ring

/-- 別解（導関数の積分）：2点 (α, f(α)), (β, f(β)) を通る直線の傾き k のとり得る値の範囲は
-8 ≤ k ≤ -2 である。 -/
theorem main (k : ℝ) :
    (∃ (f : ℝ[X]) (α β : ℝ), Cond f α β ∧ (f.eval β - f.eval α) / (β - α) = k) ↔
      k ∈ Set.Icc (-8) (-2) := by
  constructor
  · rintro ⟨f, α, β, h, rfl⟩
    rw [slope_eq_neg_sq_div_two h]
    obtain ⟨-, -, -, -, h₁, h₂, h₃, h₄⟩ := h
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ -k / 2)
    have hnn := Real.sqrt_nonneg (-k / 2)
    have hβ₁ : 1 ≤ Real.sqrt (-k / 2) := by nlinarith
    have hβ₂ : Real.sqrt (-k / 2) ≤ 2 := by nlinarith
    refine ⟨_, _, _, cond_of_mem hβ₁ hβ₂, ?_⟩
    rw [slope_eq_neg_sq_div_two (cond_of_mem hβ₁ hβ₂)]
    linear_combination (-2 : ℝ) * hsq

end Alt.Integral

namespace Alt.CoefficientRegion

/-- 条件を満たすとき，a = f の x² の係数，b = f の x の係数は ab 平面の領域 D
（b ≥ 4a - 12，b ≤ 2a - 3，b ≤ -2a - 3，b ≥ -4a - 12）にある。f'(x) = 3(x - α)(x - β) より
f'(-2) ≥ 0，f'(-1) ≤ 0，f'(1) ≤ 0，f'(2) ≥ 0 となることによる。 -/
theorem mem_region {f : ℝ[X]} {α β : ℝ} (h : Cond f α β) :
    4 * f.coeff 2 - 12 ≤ f.coeff 1 ∧ f.coeff 1 ≤ 2 * f.coeff 2 - 3 ∧
      f.coeff 1 ≤ -2 * f.coeff 2 - 3 ∧ -4 * f.coeff 2 - 12 ≤ f.coeff 1 := by
  obtain ⟨hdeg, hc, hα, hβ, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨ha, hb⟩ := coeff_eq (by linarith) (deriv_eq_zero hdeg hc hα) (deriv_eq_zero hdeg hc hβ)
  rw [ha, hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (by linarith : 0 ≤ α + 2) (by linarith : 0 ≤ β + 2)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ -1 - α) (by linarith : 0 ≤ β + 1)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - α) (by linarith : 0 ≤ β - 1)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - α) (by linarith : 0 ≤ 2 - β)]

/-- f(x) = x³ + a x² + b x + c と α ≠ β について，
(f(β) - f(α))/(β - α) = (α² + αβ + β²) + a(α + β) + b。 -/
theorem slope_eq_sum {f : ℝ[X]} (hdeg : f.natDegree = 3) (hc : f.coeff 3 = 1) {α β : ℝ}
    (hne : α ≠ β) :
    (f.eval β - f.eval α) / (β - α) =
      (α ^ 2 + α * β + β ^ 2) + f.coeff 2 * (α + β) + f.coeff 1 := by
  rw [eval_eq hdeg hc, eval_eq hdeg hc, div_eq_iff (sub_ne_zero.2 hne.symm)]
  ring

/-- 解と係数の関係：条件を満たすとき，α + β = -2a/3，αβ = b/3。 -/
theorem vieta {f : ℝ[X]} {α β : ℝ} (h : Cond f α β) :
    α + β = -2 * f.coeff 2 / 3 ∧ α * β = f.coeff 1 / 3 := by
  obtain ⟨hdeg, hc, hα, hβ, -, hα₂, hβ₁, -⟩ := h
  obtain ⟨ha, hb⟩ := coeff_eq (by linarith) (deriv_eq_zero hdeg hc hα) (deriv_eq_zero hdeg hc hβ)
  constructor <;> linarith

/-- 条件を満たすとき，傾き k は k = -2a²/9 + 2b/3（a, b は f の x², x の係数）。 -/
theorem slope_eq_coeff {f : ℝ[X]} {α β : ℝ} (h : Cond f α β) :
    (f.eval β - f.eval α) / (β - α) = -2 / 9 * f.coeff 2 ^ 2 + 2 / 3 * f.coeff 1 := by
  obtain ⟨hs, hp⟩ := vieta h
  obtain ⟨hdeg, hc, -, -, -, hα₂, hβ₁, -⟩ := h
  rw [slope_eq_sum hdeg hc (by linarith)]
  have : α ^ 2 + α * β + β ^ 2 = (α + β) ^ 2 - α * β := by ring
  rw [this, hs, hp]
  ring

/-- 領域 D 上で -2a²/9 + 2b/3 ≤ -2（等号は (a, b) = (0, -3)）。 -/
theorem le_neg_two {a b : ℝ} (h₂ : b ≤ 2 * a - 3) (h₃ : b ≤ -2 * a - 3) :
    -2 / 9 * a ^ 2 + 2 / 3 * b ≤ -2 := by
  nlinarith [sq_nonneg a]

/-- 領域 D 上で -2a²/9 + 2b/3 ≥ -8（等号は (a, b) = (0, -12)）。D 上では |a| ≤ 3/2 かつ
b ≥ 4|a| - 12 より，-2a²/9 + 2b/3 ≥ 2|a|(12 - |a|)/9 - 8 ≥ -8。 -/
theorem neg_eight_le {a b : ℝ} (h₁ : 4 * a - 12 ≤ b) (h₂ : b ≤ 2 * a - 3)
    (h₃ : b ≤ -2 * a - 3) (h₄ : -4 * a - 12 ≤ b) :
    -8 ≤ -2 / 9 * a ^ 2 + 2 / 3 * b := by
  rcases le_total 0 a with ha | ha
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 12 - a)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ -a) (by linarith : 0 ≤ 12 + a)]

/-- f'(-2) ≥ 0，f'(-1) ≤ 0 ならば，中間値の定理より f'(x) = 3x² + 2ax + b = 0 は
-2 ≤ x ≤ -1 に解をもつ。 -/
theorem exists_root_neg {a b : ℝ} (h₁ : 4 * a - 12 ≤ b) (h₂ : b ≤ 2 * a - 3) :
    ∃ α ∈ Set.Icc (-2 : ℝ) (-1), 3 * α ^ 2 + 2 * a * α + b = 0 :=
  intermediate_value_Icc' (by norm_num)
    (by fun_prop : Continuous fun x : ℝ ↦ 3 * x ^ 2 + 2 * a * x + b).continuousOn
    ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- f'(1) ≤ 0，f'(2) ≥ 0 ならば，中間値の定理より f'(x) = 3x² + 2ax + b = 0 は
1 ≤ x ≤ 2 に解をもつ。 -/
theorem exists_root_pos {a b : ℝ} (h₃ : b ≤ -2 * a - 3) (h₄ : -4 * a - 12 ≤ b) :
    ∃ β ∈ Set.Icc (1 : ℝ) 2, 3 * β ^ 2 + 2 * a * β + b = 0 :=
  intermediate_value_Icc (by norm_num)
    (by fun_prop : Continuous fun x : ℝ ↦ 3 * x ^ 2 + 2 * a * x + b).continuousOn
    ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- f(x) = x³ + a x² + b x の x² の係数は a，x の係数は b。 -/
theorem coeff_two_coeff_one (a b : ℝ) :
    (X ^ 3 + C a * X ^ 2 + C b * X : ℝ[X]).coeff 2 = a ∧
      (X ^ 3 + C a * X ^ 2 + C b * X : ℝ[X]).coeff 1 = b := by
  constructor <;> simp [coeff_X_pow, coeff_C_mul]

/-- f'(x) = 3x² + 2ax + b = 0 が -2 ≤ x ≤ -1，1 ≤ x ≤ 2 に解 α, β をもつならば，
f(x) = x³ + a x² + b x は x = α で極大，x = β で極小となり，条件を満たす。
f(x) - f(α) = (x - α)²(x - (3β - α)/2)，f(x) - f(β) = (x - β)²(x - (3α - β)/2) による。 -/
theorem cond_of_roots {a b α β : ℝ} (hα : 3 * α ^ 2 + 2 * a * α + b = 0)
    (hβ : 3 * β ^ 2 + 2 * a * β + b = 0) (h₁ : -2 ≤ α) (h₂ : α ≤ -1) (h₃ : 1 ≤ β)
    (h₄ : β ≤ 2) : Cond (X ^ 3 + C a * X ^ 2 + C b * X) α β := by
  obtain ⟨ha, hb⟩ := coeff_eq (by linarith) hα hβ
  have hf (x : ℝ) : (X ^ 3 + C a * X ^ 2 + C b * X : ℝ[X]).eval x = x ^ 3 + a * x ^ 2 + b * x := by
    simp
  refine ⟨by compute_degree!, by simp [coeff_X_pow, coeff_C_mul], ?_, ?_,
    h₁, h₂, h₃, h₄⟩
  · refine IsMaxFilter.isExtrFilter ?_
    filter_upwards [Iio_mem_nhds (by linarith : α < (3 * β - α) / 2)] with x hx
    rw [hf, hf, ha, hb]
    nlinarith [mul_nonneg (sq_nonneg (x - α))
      (by linarith [Set.mem_Iio.1 hx] : 0 ≤ (3 * β - α) / 2 - x)]
  · refine IsMinFilter.isExtrFilter ?_
    filter_upwards [Ioi_mem_nhds (by linarith : (3 * α - β) / 2 < β)] with x hx
    rw [hf, hf, ha, hb]
    nlinarith [mul_nonneg (sq_nonneg (x - β))
      (by linarith [Set.mem_Ioi.1 hx] : 0 ≤ x - (3 * α - β) / 2)]

/-- (a, b) が領域 D にあれば，f(x) = x³ + a x² + b x は条件を満たす（α, β は中間値の定理で
とれる f'(x) = 0 の解）。 -/
theorem exists_cond_of_mem_region {a b : ℝ} (h₁ : 4 * a - 12 ≤ b) (h₂ : b ≤ 2 * a - 3)
    (h₃ : b ≤ -2 * a - 3) (h₄ : -4 * a - 12 ≤ b) :
    ∃ α β, Cond (X ^ 3 + C a * X ^ 2 + C b * X) α β := by
  obtain ⟨α, ⟨hα₁, hα₂⟩, hα⟩ := exists_root_neg h₁ h₂
  obtain ⟨β, ⟨hβ₁, hβ₂⟩, hβ⟩ := exists_root_pos h₃ h₄
  exact ⟨α, β, cond_of_roots hα hβ hα₁ hα₂ hβ₁ hβ₂⟩

/-- 別解（係数の存在範囲）：2点 (α, f(α)), (β, f(β)) を通る直線の傾き k のとり得る値の範囲は
-8 ≤ k ≤ -2 である。 -/
theorem main (k : ℝ) :
    (∃ (f : ℝ[X]) (α β : ℝ), Cond f α β ∧ (f.eval β - f.eval α) / (β - α) = k) ↔
      k ∈ Set.Icc (-8) (-2) := by
  constructor
  · rintro ⟨f, α, β, h, rfl⟩
    rw [slope_eq_coeff h]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_region h
    exact ⟨neg_eight_le h₁ h₂ h₃ h₄, le_neg_two h₂ h₃⟩
  · rintro ⟨h₁, h₂⟩
    -- 放物線 b = a²/3 + 3k/2 の頂点 (0, 3k/2) が D にある
    obtain ⟨α, β, h⟩ := exists_cond_of_mem_region (a := 0) (b := 3 * k / 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨_, α, β, h, ?_⟩
    obtain ⟨ha, hb⟩ := coeff_two_coeff_one 0 (3 * k / 2)
    rw [slope_eq_coeff h, ha, hb]
    ring

end Alt.CoefficientRegion

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem03
