module

public import Mathlib

/-!
# 回転体の体積

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 極形式：x² + y² = t² ならば (x, y) = (t cos θ, t sin θ) と書ける。
- 円環（円板）の面積 π(r₂² - r₁²)（Mathlib の `ℝ × ℝ` の `Metric.ball` は max ノルムの球）。
- 回転体の体積 V = π∫_a^b (f(x)² - g(x)²) dx。
- 体積 = 断面積の積分 V = ∫_a^b S(x) dx。
  座標空間 `EuclideanSpace ℝ (Fin 3)` の立体に使うため，`ℝ × ℝ × ℝ` との同一視で体積が変わらないことも示す。
- バウムクーヘン積分 V = 2π∫_a^b x(f(x) - g(x)) dx。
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

/-- 体積 = 断面積の積分：有界な立体 S が a ≤ x ≤ b の範囲にあるとき，S の体積は
平面 x = t による断面 {(y, z) | (t, y, z) ∈ S} の面積 S(t) の積分 ∫_a^b S(t) dt。 -/
theorem volume_eq_integral_slice {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S)
    (hSb : Bornology.IsBounded S) {a b : ℝ} (hab : a ≤ b) (hSx : ∀ q ∈ S, q.1 ∈ Icc a b) :
    (volume S).toReal = ∫ x in a..b, (volume {w : ℝ × ℝ | (x, w) ∈ S}).toReal := by
  have hm : Measurable fun x : ℝ ↦ volume {w : ℝ × ℝ | (x, w) ∈ S} :=
    measurable_measure_prodMk_left hS
  have hsupp : Function.support (fun x : ℝ ↦ volume {w : ℝ × ℝ | (x, w) ∈ S}) ⊆ Icc a b := by
    intro x hx
    obtain ⟨w, hw⟩ := nonempty_of_measure_ne_zero hx
    exact hSx _ hw
  have hvol : volume S = ∫⁻ x in Icc a b, volume {w : ℝ × ℝ | (x, w) ∈ S} := by
    rw [setLIntegral_eq_of_support_subset hsupp, Measure.volume_eq_prod, Measure.prod_apply hS]
    rfl
  have hfin : ∀ᵐ x ∂(volume.restrict (Icc a b)), volume {w : ℝ × ℝ | (x, w) ∈ S} < ⊤ :=
    ae_lt_top hm (by rw [← hvol]; exact hSb.measure_lt_top.ne)
  rw [hvol, ← integral_toReal hm.aemeasurable hfin, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- 座標空間の点 (x, y, z) を `ℝ × ℝ × ℝ` の元 (x, (y, z)) と同一視しても体積は変わらない
（平面 x = t で切る）。 -/
theorem volume_preimage_toLp_fin_three (S : Set (EuclideanSpace ℝ (Fin 3))) :
    volume ((fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹' S) =
      volume S := by
  let e : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow.symm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have he : MeasurePreserving e := by
    refine ((PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm)).comp ?_
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm
  have hfun : (e : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) = fun q ↦ !₂[q.1, q.2.1, q.2.2] := by
    funext q
    ext i
    fin_cases i <;> rfl
  rw [← hfun]
  exact he.measure_preimage_equiv S

/-- 座標空間の点 (x, y, z) を `ℝ × ℝ × ℝ` の元 (z, (x, y)) と同一視しても体積は変わらない
（平面 z = t で切る）。 -/
theorem volume_preimage_toLp_fin_three_rotate (S : Set (EuclideanSpace ℝ (Fin 3))) :
    volume ((fun q : ℝ × ℝ × ℝ ↦ (!₂[q.2.1, q.2.2, q.1] : EuclideanSpace ℝ (Fin 3))) ⁻¹' S) =
      volume S := by
  let e : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow.symm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have he : MeasurePreserving e := by
    refine ((PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm)).comp ?_
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm
  have hfun : (e : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) = fun q ↦ !₂[q.2.1, q.2.2, q.1] := by
    funext q
    ext i
    fin_cases i <;> rfl
  rw [← hfun]
  exact he.measure_preimage_equiv S

/-- バウムクーヘン積分：0 ≤ a ≤ b で，a ≤ x ≤ b において g(x) ≤ f(x) のとき，
領域 a ≤ x ≤ b，g(x) ≤ y ≤ f(x) を y 軸のまわりに1回転してできる立体（y 軸からの距離
r = √(x² + z²) が a ≤ r ≤ b で，g(r) ≤ y ≤ f(r) である点 (x, y, z) 全体）の体積は
2π∫_a^b x(f(x) - g(x)) dx。 -/
theorem volume_shell {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hgf : ∀ x ∈ Icc a b, g x ≤ f x) :
    (volume {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc a b ∧
        q.2.1 ∈ Icc (g √(q.1 ^ 2 + q.2.2 ^ 2)) (f √(q.1 ^ 2 + q.2.2 ^ 2))}).toReal =
      2 * π * ∫ x in a..b, x * (f x - g x) := by
  set S := {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc a b ∧
    q.2.1 ∈ Icc (g √(q.1 ^ 2 + q.2.2 ^ 2)) (f √(q.1 ^ 2 + q.2.2 ^ 2))} with hSdef
  -- 軸からの距離が r の円筒面上での高さ f(r) - g(r)（a ≤ r ≤ b の外では 0）
  set H : ℝ → ENNReal := (Icc a b).indicator fun r ↦ ENNReal.ofReal (f r - g r) with hH
  have hHm : Measurable H := (hf.sub hg).measurable.ennreal_ofReal.indicator measurableSet_Icc
  have hr : Continuous fun p : ℝ × ℝ ↦ √(p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have hS : MeasurableSet S := by
    have hr₃ : Continuous fun q : ℝ × ℝ × ℝ ↦ √(q.1 ^ 2 + q.2.2 ^ 2) := by fun_prop
    exact (measurableSet_Icc.preimage hr₃.measurable).inter
      ((measurableSet_le (hg.comp hr₃).measurable measurable_snd.fst).inter
        (measurableSet_le measurable_snd.fst (hf.comp hr₃).measurable))
  -- (x, z) を固定したときの y 方向の断面は区間 [g(r), f(r)]
  have hslice (x z : ℝ) : volume {y : ℝ | (x, y, z) ∈ S} = H √(x ^ 2 + z ^ 2) := by
    by_cases hx : √(x ^ 2 + z ^ 2) ∈ Icc a b
    · rw [hH, indicator_of_mem hx, ← Real.volume_Icc]
      congr 1
      ext y
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    · have he : {y : ℝ | (x, y, z) ∈ S} = ∅ :=
        eq_empty_of_forall_notMem fun y (h : (x, y, z) ∈ S) ↦ hx h.1
      rw [hH, indicator_of_notMem hx, he, measure_empty]
  have hvol : volume S = ∫⁻ p : ℝ × ℝ, H √(p.1 ^ 2 + p.2 ^ 2) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ), Measure.prod_apply hS,
      Measure.volume_eq_prod (α := ℝ) (β := ℝ),
      lintegral_prod (fun p : ℝ × ℝ ↦ H √(p.1 ^ 2 + p.2 ^ 2)) (hHm.comp hr.measurable).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [Measure.prod_apply_symm (measurable_prodMk_left hS)]
    exact lintegral_congr fun z ↦ hslice x z
  -- 極座標に変換
  have hpt (p : ℝ × ℝ) : ENNReal.ofReal p.1 •
      H √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
      ENNReal.ofReal p.1 * H p.1 * 1 := by
    have e : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * sin_sq_add_cos_sq p.2
    rw [polarCoord_symm_apply, smul_eq_mul, mul_one, e, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 p.1 with h | h
    · rw [abs_of_nonneg h]
    · rw [ENNReal.ofReal_of_nonpos h.le, zero_mul, zero_mul]
  have hpolar : ∫⁻ p : ℝ × ℝ, H √(p.1 ^ 2 + p.2 ^ 2) =
      (∫⁻ r in Ioi 0, ENNReal.ofReal r * H r) * ENNReal.ofReal (2 * π) := by
    calc ∫⁻ p : ℝ × ℝ, H √(p.1 ^ 2 + p.2 ^ 2)
        = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
            H √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) :=
          (lintegral_comp_polarCoord_symm _).symm
      _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 * H p.1 * 1
            ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π))) := by
          rw [polarCoord_target, Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact lintegral_congr hpt
      _ = (∫⁻ r in Ioi 0, ENNReal.ofReal r * H r) * ∫⁻ _ in Ioo (-π) π, 1 :=
          lintegral_prod_mul (measurable_id.ennreal_ofReal.mul hHm).aemeasurable
            aemeasurable_const
      _ = _ := by
          rw [setLIntegral_one, Real.volume_Ioo]
          ring_nf
  -- 動径方向の積分
  have hrad : ∫⁻ r in Ioi 0, ENNReal.ofReal r * H r =
      ∫⁻ r in Icc a b, ENNReal.ofReal (r * (f r - g r)) := by
    have hpt' (r : ℝ) : ENNReal.ofReal r * H r =
        (Icc a b).indicator (fun r ↦ ENNReal.ofReal (r * (f r - g r))) r := by
      by_cases hr : r ∈ Icc a b
      · rw [hH, indicator_of_mem hr, indicator_of_mem hr, ENNReal.ofReal_mul (ha.trans hr.1)]
      · rw [hH, indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]
    rw [setLIntegral_congr Ioi_ae_eq_Ici, lintegral_congr hpt',
      setLIntegral_indicator measurableSet_Icc,
      inter_eq_left.2 fun r (hr : r ∈ Icc a b) ↦ mem_Ici.2 (ha.trans hr.1)]
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun r ↦ r * (f r - g r) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
      mul_nonneg (ha.trans hr.1) (sub_nonneg.2 (hgf r hr))
  have hint : IntegrableOn (fun r ↦ r * (f r - g r)) (Icc a b) :=
    (by fun_prop : Continuous fun r ↦ r * (f r - g r)).integrableOn_Icc
  rw [hvol, hpolar, hrad, ← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ENNReal.toReal_ofReal (by positivity),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  ring

end NyushiMath
