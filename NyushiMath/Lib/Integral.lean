module

public import Mathlib

/-!
# 面積と定積分

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 2曲線で挟まれた図形の面積は「上 - 下」の定積分（Mathlib の `regionBetween` は開区間版）。
  y で積分する「右 - 左」の形も置く。
- 1/6公式，1/3公式。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set

/-- 縦線集合 {(x, y) | x ∈ s, f(x) ≤ y ≤ g(x)} の面積は ∫_s max(g(x) - f(x), 0) dx。 -/
theorem volume_between_cc {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {s : Set ℝ}
    (hs : MeasurableSet s) :
    volume {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} =
      ∫⁻ x in s, ENNReal.ofReal (g x - f x) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_region_between_cc hf hg hs),
    ← lintegral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s
  · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} = Icc (f x) (g x) := by
      ext y
      simp [hx]
    rw [this, Real.volume_Icc, indicator_of_mem hx]
  · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} = ∅ := by
      ext y
      simp [hx]
    rw [this, measure_empty, indicator_of_notMem hx]

/-- a ≤ b で，a ≤ x ≤ b において f(x) ≤ g(x) のとき，2曲線 y = f(x), y = g(x) と
2直線 x = a, x = b で囲まれた図形の面積は ∫_a^b (g(x) - f(x)) dx。 -/
theorem area_between {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {a b : ℝ}
    (hab : a ≤ b) (hfi : IntegrableOn f (Icc a b)) (hgi : IntegrableOn g (Icc a b))
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    (volume {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (f p.1) (g p.1)}).toReal =
      ∫ x in a..b, (g x - f x) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun x ↦ g x - f x :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ sub_nonneg.2 (hfg x hx)
  rw [volume_between_cc hf hg measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ g x - f x) (hgi.sub hfi) hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- c ≤ d で，c ≤ y ≤ d において f(y) ≤ g(y) のとき，2曲線 x = f(y), x = g(y) と
2直線 y = c, y = d で囲まれた図形の面積は ∫_c^d (g(y) - f(y)) dy（y で積分する面積）。 -/
theorem area_between_y {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {c d : ℝ}
    (hcd : c ≤ d) (hfi : IntegrableOn f (Icc c d)) (hgi : IntegrableOn g (Icc c d))
    (hfg : ∀ y ∈ Icc c d, f y ≤ g y) :
    (volume {p : ℝ × ℝ | p.2 ∈ Icc c d ∧ p.1 ∈ Icc (f p.2) (g p.2)}).toReal =
      ∫ y in c..d, (g y - f y) := by
  have hswap : {p : ℝ × ℝ | p.2 ∈ Icc c d ∧ p.1 ∈ Icc (f p.2) (g p.2)} =
      Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc c d ∧ p.2 ∈ Icc (f p.1) (g p.1)} := rfl
  rw [hswap, ← area_between hf hg hcd hfi hgi hfg, Measure.volume_eq_prod,
    (Measure.measurePreserving_swap).measure_preimage
      (measurableSet_region_between_cc hf hg measurableSet_Icc).nullMeasurableSet]

/-- 1/6公式：∫_α^β (x - α)(x - β) dx = -(β - α)³/6。 -/
theorem integral_sub_mul_sub (α β : ℝ) :
    ∫ x in α..β, (x - α) * (x - β) = -(β - α) ^ 3 / 6 := by
  let F := fun x : ℝ ↦ (x - α) ^ 3 / 3 - (β - α) * (x - α) ^ 2 / 2
  have hd (x : ℝ) : HasDerivAt F ((x - α) * (x - β)) x := by
    have h := (hasDerivAt_id x).sub_const α
    convert ((h.pow 3).div_const 3).sub (((h.pow 2).const_mul (β - α)).div_const 2) using 1
    · rfl
    · simp only [id_eq]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun x : ℝ ↦ (x - α) * (x - β)).intervalIntegrable _ _)]
  dsimp [F]
  ring

/-- 1/3公式：∫_α^β (x - α)² dx = (β - α)³/3。 -/
theorem integral_sub_left_sq (α β : ℝ) :
    ∫ x in α..β, (x - α) ^ 2 = (β - α) ^ 3 / 3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ 2), integral_pow]
  ring

/-- 1/3公式：∫_α^β (x - β)² dx = (β - α)³/3。 -/
theorem integral_sub_right_sq (α β : ℝ) :
    ∫ x in α..β, (x - β) ^ 2 = (β - α) ^ 3 / 3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ 2), integral_pow]
  ring

end NyushiMath
