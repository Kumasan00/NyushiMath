module

public import Mathlib

/-!
# 回転体の体積

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 極形式：x² + y² = t² ならば (x, y) = (t cos θ, t sin θ) と書ける。
- 円環（円板）の面積 π(r₂² - r₁²)（Mathlib の `ℝ × ℝ` の `Metric.ball` は max ノルムの球）。
- 回転体の体積 V = π∫_a^b (f(x)² - g(x)²) dx。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set Real

/-- 極形式：x² + y² = t² ならば，ある θ で (x, y) = (t cos θ, t sin θ) と書ける。 -/
theorem exists_polar {x y t : ℝ} (h : x ^ 2 + y ^ 2 = t ^ 2) :
    ∃ θ : ℝ, x = t * cos θ ∧ y = t * sin θ := by
  set w : ℂ := ⟨x, y⟩
  have hw : ‖w‖ = |t| := by
    have h1 : ‖w‖ ^ 2 = |t| ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk, sq_abs, ← h]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h1
  have hc := Complex.norm_mul_cos_arg w
  have hs := Complex.norm_mul_sin_arg w
  rw [hw] at hc hs
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hc hs
    exact ⟨Complex.arg w, hc.symm, hs.symm⟩
  · rw [abs_of_neg ht] at hc hs
    refine ⟨Complex.arg w + π, ?_, ?_⟩
    · rw [cos_add_pi]
      simpa [w] using hc.symm
    · rw [sin_add_pi]
      simpa [w] using hs.symm

/-- 0 ≤ r₁ ≤ r₂ のとき，円環 r₁² ≤ y² + z² ≤ r₂² の面積は π(r₂² - r₁²)。 -/
theorem volume_annulus {r₁ r₂ : ℝ} (h₀ : 0 ≤ r₁) (h₁ : r₁ ≤ r₂) :
    volume {w : ℝ × ℝ | r₁ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 ≤ r₂ ^ 2} =
      ENNReal.ofReal (π * (r₂ ^ 2 - r₁ ^ 2)) := by
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  have hset : Complex.measurableEquivRealProd ⁻¹'
      {w : ℝ × ℝ | r₁ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 ≤ r₂ ^ 2} =
      Metric.closedBall 0 r₂ \ Metric.ball 0 r₁ := by
    ext z
    have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_ofPred_eq, mem_sdiff,
      Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt, hz]
    rw [sq_le_sq₀ h₀ (norm_nonneg z), sq_le_sq₀ (norm_nonneg z) (h₀.trans h₁), and_comm]
  rw [hset, measure_sdiff
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall h₁))
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Complex.volume_closedBall, Complex.volume_ball, ← ENNReal.ofReal_pow (h₀.trans h₁),
    ← ENNReal.ofReal_pow h₀, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  ring

/-- 回転体の体積：a ≤ b で，a ≤ x ≤ b において 0 ≤ g(x) ≤ f(x) のとき，
a ≤ x ≤ b で x 軸からの距離が g(x) 以上 f(x) 以下の点全体（2曲線 y = f(x), y = g(x) の間を
x 軸のまわりに1回転してできる立体）の体積は π∫_a^b (f(x)² - g(x)²) dx。 -/
theorem volume_solid_of_revolution {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) (hg₀ : ∀ x ∈ Icc a b, 0 ≤ g x) (hgf : ∀ x ∈ Icc a b, g x ≤ f x) :
    (volume {q : ℝ × ℝ × ℝ | q.1 ∈ Icc a b ∧
        g q.1 ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ f q.1 ^ 2}).toReal =
      π * ∫ x in a..b, (f x ^ 2 - g x ^ 2) := by
  set F : ℝ → ℝ := fun x ↦ π * (f x ^ 2 - g x ^ 2)
  have hF : Continuous F := by fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] F :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
      mul_nonneg pi_pos.le (sub_nonneg.2 (pow_le_pow_left₀ (hg₀ x hx) (hgf x hx) 2))
  have hs : Continuous fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
  have hr₁ : Continuous fun q : ℝ × ℝ × ℝ ↦ g q.1 ^ 2 := by fun_prop
  have hr₂ : Continuous fun q : ℝ × ℝ × ℝ ↦ f q.1 ^ 2 := by fun_prop
  have hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ∈ Icc a b ∧
      g q.1 ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ f q.1 ^ 2} :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le hr₁.measurable hs.measurable).inter
        (measurableSet_le hs.measurable hr₂.measurable))
  have hvol : volume {q : ℝ × ℝ × ℝ | q.1 ∈ Icc a b ∧
      g q.1 ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ f q.1 ^ 2} =
      ∫⁻ x in Icc a b, ENNReal.ofReal (F x) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hmeas, ← lintegral_indicator measurableSet_Icc]
    congr 1
    funext x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, ← volume_annulus (hg₀ x hx) (hgf x hx)]
      congr 1
      ext w
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    · rw [indicator_of_notMem hx]
      convert measure_empty (μ := (volume : Measure (ℝ × ℝ)))
      ext w
      exact ⟨fun h ↦ absurd h.1 hx, fun h ↦ h.elim⟩
  rw [hvol, ← ofReal_integral_eq_lintegral_ofReal hF.integrableOn_Icc hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]

end NyushiMath
