module

public import Mathlib
import NyushiMath.Lib.ArcLength
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Triangle

/-!
# 日本医科大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/Medicine/Problem04/README.md)

f の定義域は 0 ≦ x < a なので，f' は区間 `Ico 0 a` の中での微分係数 `derivWithin f (Ico 0 a)`
（x = 0 では右側微分係数）で表す。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.Medicine.Problem04

open Filter MeasureTheory Real Set Topology

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 関数 f の条件：区間 0 ≦ x < a で微分可能で，(i) 0 ≦ t < a のとき曲線 y = f(x) の区間
0 ≦ x ≦ t における長さが a log((a + t)/(a - t)) - t に等しく，(ii) 0 ≦ x < a で f'(x) ≦ 0，
(iii) f(a/2) = 0。 -/
def IsF (a : ℝ) (f : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ f (Ico 0 a) ∧
    (∀ t ∈ Ico 0 a, arcLength (fun x ↦ (!₂[x, f x] : Plane)) 0 t =
      ENNReal.ofReal (a * log ((a + t) / (a - t)) - t)) ∧
    (∀ x ∈ Ico 0 a, derivWithin f (Ico 0 a) x ≤ 0) ∧
    f (a / 2) = 0

/-- 曲線 C：y = f(x)（0 ≦ x < a）。 -/
def C (a : ℝ) (f : ℝ → ℝ) : Set Plane := {p | p 0 ∈ Ico 0 a ∧ p 1 = f (p 0)}

/-- x 軸。 -/
def xAxis : Set Plane := {p | p 1 = 0}

/-- y 軸。 -/
def yAxis : Set Plane := {p | p 0 = 0}

/-- 曲線 C と x 軸および y 軸によって囲まれた部分：C，x 軸，y 軸のどの上にもない点のうち，
これらを横切らずに行ける範囲（C，x 軸，y 軸の和集合の補集合の連結成分）が有界であるもの全体の
閉包（囲まれた部分は境界を含む）。 -/
def region (a : ℝ) (f : ℝ → ℝ) : Set Plane :=
  closure {p | p ∉ C a f ∪ xAxis ∪ yAxis ∧
    Bornology.IsBounded (connectedComponentIn (C a f ∪ xAxis ∪ yAxis)ᶜ p)}

/-- 囲まれた部分の面積 S₁(a)。 -/
noncomputable def S₁ (a : ℝ) (f : ℝ → ℝ) : ℝ := (volume (region a f)).toReal

/-- 点 P(a/2, 0)。 -/
noncomputable def P (a : ℝ) : Plane := !₂[a / 2, 0]

/-- C 上の点 P における接線 L：点 P を通り，傾きが微分係数 f'(a/2) の直線。 -/
noncomputable def L (a : ℝ) (f : ℝ → ℝ) : Set Plane :=
  {p | p 1 - P a 1 = derivWithin f (Ico 0 a) (a / 2) * (p 0 - P a 0)}

/-- 点 Q は接線 L と y 軸との交点。 -/
def IsQ (a : ℝ) (f : ℝ → ℝ) (Q : Plane) : Prop := L a f ∩ yAxis = {Q}

/-- 線分 PQ を (2 - a) : (1 + a) に内分する点 R。 -/
noncomputable def R (a : ℝ) (Q : Plane) : Plane :=
  AffineMap.lineMap (P a) Q ((2 - a) / ((2 - a) + (1 + a)))

/-- 三角形 OPR の面積 S₂(a)。 -/
noncomputable def S₂ (a : ℝ) (Q : Plane) : ℝ := (volume (convexHull ℝ {0, P a, R a Q})).toReal

/-- 曲線の長さの式の微分：0 ≦ t < a のとき
(a log((a + t)/(a - t)) - t)' = (a² + t²)/(a² - t²)。 -/
theorem hasDerivAt_length {a t : ℝ} (ht : t ∈ Ico 0 a) :
    HasDerivAt (fun t ↦ a * log ((a + t) / (a - t)) - t)
      ((a ^ 2 + t ^ 2) / (a ^ 2 - t ^ 2)) t := by
  obtain ⟨h0, h1⟩ := ht
  have h2 : a - t ≠ 0 := by linarith
  have h3 : a + t ≠ 0 := by linarith
  have h4 : a ^ 2 - t ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero h3 h2
  have h := (((((hasDerivAt_id t).const_add a).div ((hasDerivAt_id t).const_sub a) h2).log
    (div_ne_zero h3 h2)).const_mul a).sub (hasDerivAt_id t)
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.div_apply]
  field_simp
  ring

/-- 真数は正：0 ≦ x < a のとき 4(a² - x²)/(3a²) > 0。 -/
theorem antilog_pos {a x : ℝ} (hx : x ∈ Ico 0 a) : 0 < 4 * (a ^ 2 - x ^ 2) / (3 * a ^ 2) := by
  have h : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have ha : 0 < a := hx.1.trans_lt hx.2
  positivity

/-- 0 ≦ x < a のとき (a log(4(a² - x²)/(3a²)))' = -2ax/(a² - x²)。 -/
theorem hasDerivAt_formula {a x : ℝ} (hx : x ∈ Ico 0 a) :
    HasDerivAt (fun x ↦ a * log (4 * (a ^ 2 - x ^ 2) / (3 * a ^ 2)))
      (-(2 * a * x / (a ^ 2 - x ^ 2))) x := by
  have h : a ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have ha : a ≠ 0 := (hx.1.trans_lt hx.2).ne'
  refine ((((((hasDerivAt_pow 2 x).const_sub (a ^ 2)).const_mul 4).div_const (3 * a ^ 2)).log
    (antilog_pos hx).ne').const_mul a).congr_deriv ?_
  field_simp
  ring

/-- 0 ≦ x < a のとき √(1 + (2ax/(a² - x²))²) = (a² + x²)/(a² - x²)。 -/
theorem sqrt_one_add_sq {a x : ℝ} (hx : x ∈ Ico 0 a) :
    √(1 + (-(2 * a * x / (a ^ 2 - x ^ 2))) ^ 2) = (a ^ 2 + x ^ 2) / (a ^ 2 - x ^ 2) := by
  have h : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  field_simp
  ring

/-- 0 ≦ x ≦ t（t < a）で (a² + x²)/(a² - x²) は連続。 -/
theorem continuousOn_speed {a t : ℝ} (ht : t < a) :
    ContinuousOn (fun x ↦ (a ^ 2 + x ^ 2) / (a ^ 2 - x ^ 2)) (Icc 0 t) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  nlinarith [hx.1, hx.2]

/-- 0 ≦ x ≦ t（t < a）で -2ax/(a² - x²) は連続。 -/
theorem continuousOn_slope {a t : ℝ} (ht : t < a) :
    ContinuousOn (fun x ↦ -(2 * a * x / (a ^ 2 - x ^ 2))) (Icc 0 t) := by
  refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_).neg
  nlinarith [hx.1, hx.2]

/-- (a² + x²)/(a² - x²) の 0 から t までの積分は，曲線の長さの式 a log((a + t)/(a - t)) - t。 -/
theorem integral_speed {a t : ℝ} (ht : t ∈ Ico 0 a) :
    ∫ x in 0..t, (a ^ 2 + x ^ 2) / (a ^ 2 - x ^ 2) = a * log ((a + t) / (a - t)) - t := by
  have ha : a ≠ 0 := (ht.1.trans_lt ht.2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ a * log ((a + t) / (a - t)) - t)
    (fun x hx ↦ ?_) ((continuousOn_speed ht.2).intervalIntegrable_of_Icc ht.1)]
  · simp [ha]
  · rw [uIcc_of_le ht.1] at hx
    exact hasDerivAt_length ⟨hx.1, hx.2.trans_lt ht.2⟩

/-- a > 0 のとき，条件を満たす関数 f が存在する。 -/
theorem exists_isF {a : ℝ} (ha : 0 < a) : ∃ f, IsF a f := by
  refine ⟨fun x ↦ a * log (4 * (a ^ 2 - x ^ 2) / (3 * a ^ 2)),
    fun x hx ↦ (hasDerivAt_formula hx).differentiableAt.differentiableWithinAt,
    fun t ht ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have hsub : ∀ x ∈ Icc 0 t, x ∈ Ico 0 a := fun x hx ↦ ⟨hx.1, hx.2.trans_lt ht.2⟩
    rw [NyushiMath.arcLength_graph_eq_integral_sqrt ht.1
      (fun x hx ↦ hasDerivAt_formula (hsub x hx)) (continuousOn_slope ht.2), ← integral_speed ht]
    congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ht.1] at hx
    exact sqrt_one_add_sq (hsub x hx)
  · rw [(hasDerivAt_formula hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 a x hx),
      neg_nonpos]
    have h : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have := hx.1
    positivity
  · have : 4 * (a ^ 2 - (a / 2) ^ 2) / (3 * a ^ 2) = 1 := by
      field_simp
      ring
    simp only [this, log_one, mul_zero]

/-- 点 P は C 上にある。 -/
theorem P_mem_C {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : IsF a f) : P a ∈ C a f :=
  ⟨⟨by simp only [P, Matrix.cons_val_zero]; linarith,
    by simp only [P, Matrix.cons_val_zero]; linarith⟩, by simp [P, hf.2.2.2]⟩

/-- 接線 L と y 軸との交点 Q が存在する。 -/
theorem exists_isQ (a : ℝ) (f : ℝ → ℝ) : ∃ Q, IsQ a f Q := by
  refine ⟨!₂[0, derivWithin f (Ico 0 a) (a / 2) * (0 - a / 2)], ?_⟩
  ext p
  simp only [L, yAxis, P, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero]
  constructor
  · rintro ⟨h1, h0⟩
    ext i
    fin_cases i
    · exact h0
    · simpa [h0] using h1
  · rintro rfl
    simp

/-- 弦の長さは弧の長さ以下：0 ≦ x ≦ y < a のとき，C 上の2点 (x, f(x))，(y, f(y)) の距離は，
条件 (i) の式の差以下。 -/
theorem norm_chord_le {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y < a) :
    ‖(!₂[y, f y] : Plane) - !₂[x, f x]‖ ≤
      (a * log ((a + y) / (a - y)) - y) - (a * log ((a + x) / (a - x)) - x) := by
  have hnn : ∀ t ∈ Ico 0 a, 0 ≤ a * log ((a + t) / (a - t)) - t := fun t ht ↦ by
    rw [← integral_speed ht]
    refine intervalIntegral.integral_nonneg ht.1 fun x hx ↦ ?_
    have : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2, ht.2]
    positivity
  have hx' : x ∈ Ico 0 a := ⟨hx, hxy.trans_lt hy⟩
  have hy' : y ∈ Ico 0 a := ⟨hx.trans hxy, hy⟩
  have hadd := arcLength_add_arcLength (fun x ↦ (!₂[x, f x] : Plane)) hx hxy
  have hed := edist_le_arcLength (fun x ↦ (!₂[x, f x] : Plane)) hxy
  rw [hf.2.1 x hx', hf.2.1 y hy'] at hadd
  have h : ENNReal.ofReal (a * log ((a + x) / (a - x)) - x) +
      ENNReal.ofReal ‖(!₂[y, f y] : Plane) - !₂[x, f x]‖ ≤
        ENNReal.ofReal (a * log ((a + y) / (a - y)) - y) := by
    rw [← hadd, ← dist_eq_norm, ← edist_dist, edist_comm]
    gcongr
  rw [← ENNReal.ofReal_add (hnn x hx') (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (hnn y hy')] at h
  linarith

/-- 0 < x < a での f の微分係数。 -/
theorem hasDerivAt_f {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {x : ℝ} (hx : x ∈ Ioo 0 a) :
    HasDerivAt f (deriv f x) x :=
  (hf.1.differentiableAt (Ico_mem_nhds hx.1 hx.2)).hasDerivAt

/-- 曲線 C を動く点 (x, f(x)) の x についての微分は (1, f'(x))（0 < x < a）。 -/
theorem hasDerivAt_graph {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {x : ℝ} (hx : x ∈ Ioo 0 a) :
    HasDerivAt (fun x ↦ (!₂[x, f x] : Plane)) !₂[1, deriv f x] x := by
  have hpi : HasDerivAt (fun x ↦ ![x, f x]) ![1, deriv f x] x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_id' x
    · simpa using hasDerivAt_f hf hx
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt x hpi

/-- (1, m) の大きさは √(1 + m²)。 -/
theorem norm_one_slope (m : ℝ) : ‖(!₂[1, m] : Plane)‖ = √(1 + m ^ 2) := by
  simp [EuclideanSpace.norm_eq]

/-- 条件 (i) の両辺を微分したもののうち「≦」：0 < x < a のとき
√(1 + f'(x)²) ≦ (a² + x²)/(a² - x²)。弦の長さ ≦ 弧の長さの両辺を y - x で割り，y → x とする
（f' の連続性は仮定されていないので，等号はまだ言えない）。 -/
theorem sqrt_one_add_deriv_sq_le {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {x : ℝ} (hx : x ∈ Ioo 0 a) :
    √(1 + deriv f x ^ 2) ≤ (a ^ 2 + x ^ 2) / (a ^ 2 - x ^ 2) := by
  rw [← norm_one_slope]
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_graph hf hx)).mono_left
    (nhdsGT_le_nhdsNE x) |>.norm
  have h2 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_length ⟨hx.1.le, hx.2⟩)).mono_left
    (nhdsGT_le_nhdsNE x)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  have hpos : 0 < y - x := sub_pos.2 hy.1
  rw [slope_def_module, slope_def_field, norm_smul, norm_inv, norm_of_nonneg hpos.le,
    inv_mul_eq_div]
  gcongr
  exact norm_chord_le hf hx.1.le hy.1.le hy.2

/-- (1, f'(x)) は 0 ≦ x < a に含まれる閉区間で積分できる（大きさ √(1 + f'(x)²) が
(a² + x²)/(a² - x²) 以下だから）。 -/
theorem intervalIntegrable_graph {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y < a) :
    IntervalIntegrable (fun x ↦ (!₂[1, deriv f x] : Plane)) volume x y := by
  have hv : IntervalIntegrable (fun x ↦ (a ^ 2 + x ^ 2) / (a ^ 2 - x ^ 2)) volume x y :=
    ((continuousOn_speed hy).mono (Icc_subset_Icc_left hx)).intervalIntegrable_of_Icc hxy
  have hm : Measurable fun x ↦ (!₂[1, deriv f x] : Plane) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.2 fun i ↦ ?_)
    fin_cases i
    · exact measurable_const
    · exact measurable_deriv f
  refine hv.mono_fun hm.aestronglyMeasurable ?_
  rw [uIoc_of_le hxy, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [norm_one_slope]
  exact (sqrt_one_add_deriv_sq_le hf ⟨hx.trans_lt hz.1, hz.2.trans hy⟩).trans (le_abs_self _)

/-- 曲線 C の長さは √(1 + f'(x)²) の積分以下：0 ≦ t < a のとき
a log((a + t)/(a - t)) - t ≦ ∫_0^t √(1 + f'(x)²) dx。 -/
theorem length_le_integral {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {t : ℝ} (ht : t ∈ Ico 0 a) :
    a * log ((a + t) / (a - t)) - t ≤ ∫ x in 0..t, √(1 + deriv f x ^ 2) := by
  have hcont : ContinuousOn (fun x ↦ (!₂[x, f x] : Plane)) (Ico 0 a) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.2 fun i ↦ ?_)
    fin_cases i
    · exact continuousOn_id
    · exact hf.1.continuousOn
  set G : ℝ → ℝ := fun y ↦ ∫ x in 0..y, √(1 + deriv f x ^ 2) with hG
  have hint : ∀ {x y}, 0 ≤ x → x ≤ y → y < a →
      IntervalIntegrable (fun x ↦ √(1 + deriv f x ^ 2)) volume x y := fun hx hxy hy ↦ by
    simpa only [norm_one_slope] using (intervalIntegrable_graph hf hx hxy hy).norm
  have hd : ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t, x ≤ y →
      dist (!₂[y, f y] : Plane) !₂[x, f x] ≤ G y - G x := by
    intro x hx y hy hxy
    have hya : y < a := hy.2.trans_lt ht.2
    rw [hG, intervalIntegral.integral_interval_sub_left (hint le_rfl hy.1 hya)
      (hint le_rfl hx.1 (hxy.trans_lt hya)), dist_eq_norm,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        (hcont.mono fun z hz ↦ ⟨hx.1.trans hz.1, hz.2.trans_lt hya⟩)
        (fun z hz ↦ hasDerivAt_graph hf ⟨hx.1.trans_lt hz.1, hz.2.trans hya⟩)
        (intervalIntegrable_graph hf hx.1 hxy hya)]
    simpa only [norm_one_slope] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun x ↦ (!₂[1, deriv f x] : Plane)) (μ := volume) hxy
  have hmono : MonotoneOn G (Icc 0 t) := fun x hx y hy hxy ↦
    sub_nonneg.1 (dist_nonneg.trans (hd x hx y hy hxy))
  have hle : arcLength (fun x ↦ (!₂[x, f x] : Plane)) 0 t ≤ ENNReal.ofReal (G t) := by
    calc eVariationOn (fun x ↦ (!₂[x, f x] : Plane)) (Icc 0 t) ≤ eVariationOn G (Icc 0 t) := by
          refine iSup_le ?_
          rintro ⟨n, u, hu, us⟩
          refine le_trans ?_ (eVariationOn.sum_le (f := G) (n := n) hu us)
          dsimp only
          gcongr with i
          have hle := hu (Nat.le_succ i)
          rw [edist_dist, edist_dist, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.2 (hmono (us i) (us (i + 1)) hle))]
          exact ENNReal.ofReal_le_ofReal (hd _ (us i) _ (us (i + 1)) hle)
      _ = ENNReal.ofReal (G t - G 0) := by
          simpa using hmono.eVariationOn_eq (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
      _ = _ := by simp [G]
  rw [hf.2.1 t ht] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sqrt_nonneg _)).1 hle

/-- 条件 (i) から √(1 + f'(x)²) = (a² + x²)/(a² - x²)，条件 (ii) から f'(x) ≦ 0 なので，
f'(x) = -2ax/(a² - x²)。f' の連続性は仮定されていないので，ここではほとんどすべての x について示す
（積分するにはこれで足りる）。 -/
theorem deriv_f_ae {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {t : ℝ} (ht : t ∈ Ico 0 a) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 t), deriv f x = -(2 * a * x / (a ^ 2 - x ^ 2)) := by
  have hmem : ∀ᵐ x ∂volume.restrict (Ioc 0 t), x ∈ Ioo 0 a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact ⟨hx.1, hx.2.trans_lt ht.2⟩
  have hi₁ := (continuousOn_speed ht.2).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hi₂ : IntervalIntegrable (fun x ↦ √(1 + deriv f x ^ 2)) volume 0 t := by
    simpa only [norm_one_slope] using (intervalIntegrable_graph hf le_rfl ht.1 ht.2).norm
  -- 差 (a² + x²)/(a² - x²) - √(1 + f'(x)²) は 0 以上で，積分は 0 以下。
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)]
      fun x ↦ (a ^ 2 + x ^ 2) / (a ^ 2 - x ^ 2) - √(1 + deriv f x ^ 2) := by
    filter_upwards [hmem] with x hx
    exact sub_nonneg.2 (sqrt_one_add_deriv_sq_le hf hx)
  have hzero : ∫ x in Ioc 0 t, ((a ^ 2 + x ^ 2) / (a ^ 2 - x ^ 2) - √(1 + deriv f x ^ 2)) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_sub hi₁ hi₂,
      integral_speed ht]
    exact sub_nonpos.2 (length_le_integral hf ht)
  filter_upwards [hmem, (setIntegral_eq_zero_iff_of_nonneg_ae hnn
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1 (hi₁.sub hi₂))).1 hzero] with x hx h
  have hx' : x ∈ Ico 0 a := ⟨hx.1.le, hx.2⟩
  have hpos : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have ha : 0 < a := hx.1.trans hx.2
  have hx0 : 0 < x := hx.1
  have hneg : deriv f x ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Ico_mem_nhds hx.1 hx.2)]
    exact hf.2.2.1 x hx'
  have h' : √(1 + deriv f x ^ 2) = √(1 + (-(2 * a * x / (a ^ 2 - x ^ 2))) ^ 2) := by
    rw [sqrt_one_add_sq hx']
    exact (sub_eq_zero.1 h).symm
  have hsq := (sqrt_inj (by positivity) (by positivity)).1 h'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_left_cancel hsq) with h | h
  · exact h
  · have : 0 < 2 * a * x / (a ^ 2 - x ^ 2) := by positivity
    linarith

/-- f'(x) = -2ax/(a² - x²) を積分する：0 ≦ t < a のとき
f(t) = a log(4(a² - t²)/(3a²)) + C（C = f(0) - a log(4/3)）。 -/
theorem f_sub_f_zero {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {t : ℝ} (ht : t ∈ Ico 0 a) :
    f t - f 0 = a * log (4 * (a ^ 2 - t ^ 2) / (3 * a ^ 2)) -
      a * log (4 * (a ^ 2 - 0 ^ 2) / (3 * a ^ 2)) := by
  have hsub : Icc 0 t ⊆ Ico 0 a := fun x hx ↦ ⟨hx.1, hx.2.trans_lt ht.2⟩
  have hi := (continuousOn_slope ht.2).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hae := deriv_f_ae hf ht
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hf.1.continuousOn.mono hsub)
    (fun x hx ↦ hasDerivAt_f hf ⟨hx.1, hx.2.trans ht.2⟩)
    (hi.congr_ae (by rw [uIoc_of_le ht.1]; filter_upwards [hae] with x hx using hx.symm)),
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ a * log (4 * (a ^ 2 - x ^ 2) / (3 * a ^ 2)))
      (fun x hx ↦ hasDerivAt_formula (hsub (by rwa [uIcc_of_le ht.1] at hx))) hi]
  exact intervalIntegral.integral_congr_ae_restrict (by rwa [uIoc_of_le ht.1])

/-- 条件 (iii) から積分定数が決まり，f(x) = a log(4(a² - x²)/(3a²))（0 ≦ x < a）。 -/
theorem f_eq {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {x : ℝ} (hx : x ∈ Ico 0 a) :
    f x = a * log (4 * (a ^ 2 - x ^ 2) / (3 * a ^ 2)) := by
  have ha : 0 < a := hx.1.trans_lt hx.2
  have h1 := f_sub_f_zero hf hx
  have h2 := f_sub_f_zero hf (t := a / 2) ⟨by linarith, by linarith⟩
  have h3 : 4 * (a ^ 2 - (a / 2) ^ 2) / (3 * a ^ 2) = 1 := by
    field_simp
    ring
  rw [h3, log_one, hf.2.2.2] at h2
  linarith

/-- 端点 x = 0 も含めて f'(x) = -2ax/(a² - x²)（0 ≦ x < a）。 -/
theorem hasDerivWithinAt_f {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {x : ℝ} (hx : x ∈ Ico 0 a) :
    HasDerivWithinAt f (-(2 * a * x / (a ^ 2 - x ^ 2))) (Ico 0 a) x :=
  (hasDerivAt_formula hx).hasDerivWithinAt.congr (fun _ hy ↦ f_eq hf hy) (f_eq hf hx)

/-- 0 < x < a のとき f'(x) = -2ax/(a² - x²)。 -/
theorem deriv_f {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) {x : ℝ} (hx : x ∈ Ioo 0 a) :
    deriv f x = -(2 * a * x / (a ^ 2 - x ^ 2)) :=
  ((hasDerivWithinAt_f hf ⟨hx.1.le, hx.2⟩).hasDerivAt (Ico_mem_nhds hx.1 hx.2)).deriv

/-- f'(x) < 0（0 < x < a）なので，f は 0 ≦ x < a で減少する。 -/
theorem strictAntiOn_f {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) : StrictAntiOn f (Ico 0 a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 a) hf.1.continuousOn fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have h : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hx0 : 0 < x := hx.1
  have ha : 0 < a := hx.1.trans hx.2
  rw [deriv_f hf hx, neg_neg_iff_pos]
  positivity

/-- f''(x) = -2a(a² + x²)/(a² - x²)² < 0（0 < x < a）なので，f は 0 ≦ x < a で上に凸。 -/
theorem strictConcaveOn_f {a : ℝ} {f : ℝ → ℝ} (hf : IsF a f) :
    StrictConcaveOn ℝ (Ico 0 a) f := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ico 0 a) hf.1.continuousOn fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have h : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have ha : 0 < a := hx.1.trans hx.2
  have hd : HasDerivAt (fun x ↦ -(2 * a * x / (a ^ 2 - x ^ 2)))
      (-(2 * a * (a ^ 2 + x ^ 2) / (a ^ 2 - x ^ 2) ^ 2)) x := by
    refine ((((hasDerivAt_id x).const_mul (2 * a)).div ((hasDerivAt_pow 2 x).const_sub (a ^ 2))
      h.ne').neg).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hev : deriv f =ᶠ[𝓝 x] fun x ↦ -(2 * a * x / (a ^ 2 - x ^ 2)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using deriv_f hf hy
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hev.deriv_eq, hd.deriv,
    neg_neg_iff_pos]
  positivity

/-- x → a - 0 のとき f(x) → -∞。 -/
theorem tendsto_f {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : IsF a f) :
    Tendsto f (𝓝[<] a) atBot := by
  have hmem : ∀ᶠ x in 𝓝[<] a, x ∈ Ico 0 a := by
    filter_upwards [Ioo_mem_nhdsLT ha] with x hx using ⟨hx.1.le, hx.2⟩
  have h0 : Tendsto (fun x ↦ 4 * (a ^ 2 - x ^ 2) / (3 * a ^ 2)) (𝓝[<] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun x hx ↦ antilog_pos hx⟩
    have : Continuous fun x : ℝ ↦ 4 * (a ^ 2 - x ^ 2) / (3 * a ^ 2) := by fun_prop
    simpa using (this.tendsto a).mono_left nhdsWithin_le_nhds
  exact ((tendsto_log_nhdsGT_zero.comp h0).const_mul_atBot ha).congr'
    (hmem.mono fun x hx ↦ (f_eq hf hx).symm)

/-- 問1 f(x) = a log(4(a² - x²)/(3a²))（0 ≦ x < a）。グラフは x = 0 で y = a log(4/3) から水平な
接線で始まり，減少し，上に凸で，x 軸と点 (a/2, 0) だけで交わり，x → a - 0 で -∞ に発散する。 -/
theorem part1 {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : IsF a f) :
    (∀ x ∈ Ico 0 a, f x = a * log (4 * (a ^ 2 - x ^ 2) / (3 * a ^ 2))) ∧
      f 0 = a * log (4 / 3) ∧ derivWithin f (Ico 0 a) 0 = 0 ∧
      StrictAntiOn f (Ico 0 a) ∧ StrictConcaveOn ℝ (Ico 0 a) f ∧
      {x ∈ Ico 0 a | f x = 0} = {a / 2} ∧
      Tendsto f (𝓝[<] a) atBot := by
  have h0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, ha⟩
  have h2 : a / 2 ∈ Ico 0 a := ⟨by linarith, by linarith⟩
  refine ⟨fun x hx ↦ f_eq hf hx, ?_, ?_, strictAntiOn_f hf, strictConcaveOn_f hf, ?_,
    tendsto_f ha hf⟩
  · rw [f_eq hf h0]
    congr 2
    field_simp
    ring
  · rw [(hasDerivWithinAt_f hf h0).derivWithin (uniqueDiffOn_Ico 0 a 0 h0)]
    simp
  · ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hx, h⟩ ↦ (strictAntiOn_f hf).injOn hx h2 (h.trans hf.2.2.2.symm), ?_⟩
    rintro rfl
    exact ⟨h2, hf.2.2.2⟩

/-- 曲線 C と x 軸，y 軸で囲まれた部分は 0 ≦ x ≦ a/2，0 ≦ y ≦ f(x) の部分なので，
S₁(a) = ∫_0^{a/2} f(x) dx。 -/
theorem S₁_eq_integral {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : IsF a f) :
    S₁ a f = ∫ x in 0..a / 2, f x := by
  have hanti := strictAntiOn_f hf
  have hsub : ∀ {x}, x ∈ Icc 0 (a / 2) → x ∈ Ico 0 a := fun hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have h2 : a / 2 ∈ Ico 0 a := hsub ⟨by linarith, le_rfl⟩
  have hpos : ∀ x ∈ Icc 0 (a / 2), 0 ≤ f x := fun x hx ↦
    hf.2.2.2 ▸ hanti.antitoneOn (hsub hx) h2 hx.2
  rw [S₁, region, ← NyushiMath.volume_preimage_toLp_fin_two,
    NyushiMath.preimage_toLp_fin_two_closure_enclosed]
  set S := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' (C a f ∪ xAxis ∪ yAxis) with hSdef
  have hS : ∀ q : ℝ × ℝ, q ∈ S ↔ ((q.1 ∈ Ico 0 a ∧ q.2 = f q.1) ∨ q.2 = 0) ∨ q.1 = 0 := by
    intro q
    simp [S, C, xAxis, yAxis]
  rw [NyushiMath.area_closure_enclosed (u := fun _ ↦ 0) (v := f) (a := 0) (b := a / 2)
    continuousOn_const (hf.1.continuousOn.mono fun x hx ↦ hsub hx) (by linarith) hpos]
  · simp
  · -- 0 < x < a/2，0 < y < f(x) の部分は C，x 軸，y 軸のどれとも交わらない。
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hq
    simp only [mem_Ioo] at hx hy
    rcases (hS _).1 hq with (⟨-, h⟩ | h) | h <;> dsimp only at h <;> linarith
  · -- 境界は C，x 軸，y 軸の上にある。
    rintro ⟨x, y⟩ hx hy hq
    have hq' := fun h ↦ hq ((hS (x, y)).2 h)
    dsimp only at hx hy hq'
    have hy0 : y ≠ 0 := fun h ↦ hq' (.inl (.inr h))
    have hyf : y ≠ f x := fun h ↦ hq' (.inl (.inl ⟨hsub hx, h⟩))
    have hx0 : x ≠ 0 := fun h ↦ hq' (.inr h)
    have hy0' : 0 < y := hy.1.lt_of_ne hy0.symm
    have hyf' : y < f x := hy.2.lt_of_ne hyf
    refine ⟨⟨hx.1.lt_of_ne hx0.symm, hx.2.lt_of_ne ?_⟩, hy0', hyf'⟩
    rintro rfl
    rw [hf.2.2.2] at hyf'
    linarith
  · -- それ以外の点は，左・右・下のいずれかに C，x 軸，y 軸と交わらずにどこまでも進める。
    rintro ⟨x, y⟩ hq hR
    have hq' := fun h ↦ hq ((hS (x, y)).2 h)
    dsimp only at hq'
    have hy0 : y ≠ 0 := fun h ↦ hq' (.inl (.inr h))
    have hx0 : x ≠ 0 := fun h ↦ hq' (.inr h)
    rcases hx0.lt_or_gt with hx | hx
    · refine NyushiMath.not_isBounded_connectedComponentIn_of_left fun q hqS hqy ↦ ?_
      dsimp only at hqy ⊢
      rcases (hS q).1 hqS with (⟨h, -⟩ | h) | h
      · exact hx.trans_le h.1
      · exact absurd (hqy.symm.trans h) hy0
      · rwa [h]
    by_cases hright : a ≤ x ∨ f x < y
    · refine NyushiMath.not_isBounded_connectedComponentIn_of_right fun q hqS hqy ↦ ?_
      dsimp only at hqy ⊢
      rcases (hS q).1 hqS with (⟨h, hfq⟩ | h) | h
      · rcases lt_or_ge x a with hxa | hxa
        · have hlt : f x < f q.1 := by
            rw [← hfq, hqy]
            exact hright.resolve_left hxa.not_ge
          exact (hanti.lt_iff_gt ⟨hx.le, hxa⟩ h).1 hlt
        · exact h.2.trans_le hxa
      · exact absurd (hqy.symm.trans h) hy0
      · rwa [h]
    · push Not at hright
      obtain ⟨hxa, hyf⟩ := hright
      have hyf' : y < f x := hyf.lt_of_ne fun h ↦ hq' (.inl (.inl ⟨⟨hx.le, hxa⟩, h⟩))
      have hyneg : y < 0 := by
        refine hy0.lt_or_gt.resolve_right fun hy ↦ hR ⟨⟨hx, ?_⟩, hy, hyf'⟩
        refine (hanti.lt_iff_gt h2 ⟨hx.le, hxa⟩).1 ?_
        rw [hf.2.2.2]
        exact hy.trans hyf'
      refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hqS hqx ↦ ?_
      dsimp only at hqx ⊢
      rcases (hS q).1 hqS with (⟨-, h⟩ | h) | h
      · rwa [h, hqx]
      · rwa [h]
      · exact absurd (hqx.symm.trans h) hx0

/-- S₁(a) = a²(log 3 - 1)。 -/
theorem S₁_eq {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : IsF a f) :
    S₁ a f = a ^ 2 * (log 3 - 1) := by
  have hle : (0 : ℝ) ≤ a / 2 := by linarith
  have hsub : ∀ x ∈ uIcc 0 (a / 2), x ∈ Ico 0 a := fun x hx ↦ by
    rw [uIcc_of_le hle] at hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  -- f(x) = a{log(a + x) + log(a - x) - log(3a²/4)}
  have hfx : ∀ x ∈ uIcc 0 (a / 2),
      f x = a * (log (a + x) + log (a - x) - log (3 * a ^ 2 / 4)) := fun x hx ↦ by
    have h1 : 0 < a + x := by linarith [(hsub x hx).1]
    have h2 : 0 < a - x := by linarith [(hsub x hx).2]
    rw [f_eq hf (hsub x hx), ← log_mul h1.ne' h2.ne', ← log_div (by positivity) (by positivity)]
    congr 2
    field_simp
    ring
  have hd : ∀ x ∈ uIcc 0 (a / 2), HasDerivAt
      (fun x ↦ a * ((a + x) * log (a + x) - x - ((a - x) * log (a - x) + x) -
        x * log (3 * a ^ 2 / 4)))
      (a * (log (a + x) + log (a - x) - log (3 * a ^ 2 / 4))) x := fun x hx ↦ by
    have h1 : a + x ≠ 0 := by linarith [(hsub x hx).1]
    have h2 : a - x ≠ 0 := by linarith [(hsub x hx).2]
    have e1 := (hasDerivAt_id x).const_add a
    have e2 := (hasDerivAt_id x).const_sub a
    refine (((((e1.mul (e1.log h1)).sub (hasDerivAt_id x)).sub
      ((e2.mul (e2.log h2)).add (hasDerivAt_id x))).sub
        ((hasDerivAt_id x).mul_const _)).const_mul a).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hcont : ContinuousOn (fun x ↦ a * (log (a + x) + log (a - x) - log (3 * a ^ 2 / 4)))
      (uIcc 0 (a / 2)) := by
    refine continuousOn_const.mul (((ContinuousOn.log (by fun_prop) fun x hx ↦ ?_).add
      (ContinuousOn.log (by fun_prop) fun x hx ↦ ?_)).sub continuousOn_const)
    · linarith [(hsub x hx).1]
    · linarith [(hsub x hx).2]
  rw [S₁_eq_integral ha hf, intervalIntegral.integral_congr hfx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have e1 : log (a + a / 2) = log 3 + log a - log 2 := by
    rw [← log_mul (by norm_num) ha.ne', ← log_div (by positivity) (by norm_num)]
    congr 1
    ring
  have e2 : log (a - a / 2) = log a - log 2 := by
    rw [← log_div ha.ne' (by norm_num)]
    congr 1
    ring
  have e3 : log (3 * a ^ 2 / 4) = log 3 + 2 * log a - 2 * log 2 := by
    rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) (by positivity), log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [e1, e2, e3]
  ring_nf

/-- L の傾きは f'(a/2) = -4/3 なので，L：y = -(4/3)x + (2/3)a で，Q(0, 2a/3)。 -/
theorem Q_eq {a : ℝ} {f : ℝ → ℝ} {Q : Plane} (ha : 0 < a) (hf : IsF a f) (hQ : IsQ a f Q) :
    Q 0 = 0 ∧ Q 1 = 2 * a / 3 := by
  have h2 : a / 2 ∈ Ico 0 a := ⟨by linarith, by linarith⟩
  have hslope : derivWithin f (Ico 0 a) (a / 2) = -(4 / 3) := by
    rw [(hasDerivWithinAt_f hf h2).derivWithin (uniqueDiffOn_Ico 0 a _ h2)]
    have : a ^ 2 - (a / 2) ^ 2 = 3 * a ^ 2 / 4 := by ring
    rw [this]
    field_simp
  obtain ⟨hL, h0⟩ : Q ∈ L a f ∩ yAxis := hQ ▸ mem_singleton Q
  simp only [L, yAxis, P, mem_ofPred_eq, hslope, Matrix.cons_val_zero, Matrix.cons_val_one] at hL h0
  rw [h0] at hL
  exact ⟨h0, by linarith⟩

/-- S₂(a) = a²(2 - a)/18。 -/
theorem S₂_eq {a : ℝ} {f : ℝ → ℝ} {Q : Plane} (ha : a ∈ Ioo 0 1) (hf : IsF a f)
    (hQ : IsQ a f Q) : S₂ a Q = a ^ 2 * (2 - a) / 18 := by
  obtain ⟨-, h1⟩ := Q_eq ha.1 hf hQ
  have hR : R a Q 1 = (2 - a) / 3 * (2 * a / 3) := by
    simp only [R, P, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, h1, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring
  have hP0 : P a 0 = a / 2 := by simp [P]
  have hP1 : P a 1 = 0 := by simp [P]
  have h2 : 0 < 2 - a := by linarith [ha.2]
  have ha0 := ha.1
  rw [S₂, NyushiMath.area_triangle_origin_fin_two, hP0, hP1, hR, mul_zero, sub_zero,
    abs_of_pos (by positivity)]
  ring

/-- 問2 0 < a < 1 のとき，S₁(a) と S₂(a) の大小は a = 20 - 18 log 3（0 と 1 の間の数）を境に
入れかわる：S₁(a) < S₂(a) となるのは a < 20 - 18 log 3，S₁(a) = S₂(a) となるのは
a = 20 - 18 log 3，S₁(a) > S₂(a) となるのは a > 20 - 18 log 3 のとき。 -/
theorem part2 {a : ℝ} {f : ℝ → ℝ} {Q : Plane} (ha : a ∈ Ioo 0 1) (hf : IsF a f)
    (hQ : IsQ a f Q) :
    20 - 18 * log 3 ∈ Ioo 0 1 ∧
      (S₁ a f < S₂ a Q ↔ a < 20 - 18 * log 3) ∧
      (S₁ a f = S₂ a Q ↔ a = 20 - 18 * log 3) ∧
      (S₂ a Q < S₁ a f ↔ 20 - 18 * log 3 < a) := by
  have hlo : 1.09 < log 3 := by linarith [log_three_gt_d9]
  have hhi : log 3 < 1.10 := by linarith [log_three_lt_d9]
  -- S₁(a) - S₂(a) = a²{a - (20 - 18 log 3)}/18
  have hdiff : S₁ a f - S₂ a Q = a ^ 2 / 18 * (a - (20 - 18 * log 3)) := by
    rw [S₁_eq ha.1 hf, S₂_eq ha hf hQ]
    ring
  have hpos : 0 < a ^ 2 / 18 := by
    have := ha.1
    positivity
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · rw [← sub_neg, hdiff, ← mul_zero (a ^ 2 / 18), mul_lt_mul_iff_right₀ hpos, sub_neg]
  · rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero]
  · rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hpos, sub_pos]

namespace Alt.IntegrationByParts

/-- 部分積分の後の被積分関数の積分：2ax²/(a² - x²) = a{(a² + x²)/(a² - x²) - 1} で，第1項の積分は
条件 (i) の曲線の長さなので，∫_0^{a/2} 2ax²/(a² - x²) dx = a{(a log 3 - a/2) - a/2}
= a²(log 3 - 1)。 -/
theorem integral_eq_length {a : ℝ} (ha : 0 < a) :
    ∫ x in 0..a / 2, x * (2 * a * x / (a ^ 2 - x ^ 2)) = a ^ 2 * (log 3 - 1) := by
  have h2 : a / 2 ∈ Ico 0 a := ⟨by linarith, by linarith⟩
  have h3 : (a + a / 2) / (a - a / 2) = 3 := by
    rw [div_eq_iff (by linarith)]
    ring
  have hcongr : ∀ x ∈ uIcc 0 (a / 2), x * (2 * a * x / (a ^ 2 - x ^ 2)) =
      a * ((a ^ 2 + x ^ 2) / (a ^ 2 - x ^ 2) - 1) := fun x hx ↦ by
    rw [uIcc_of_le h2.1] at hx
    have : a ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((continuousOn_speed h2.2).intervalIntegrable_of_Icc h2.1)
      (by simp), integral_speed h2, h3, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- S₁(a) = [x f(x)]_0^{a/2} - ∫_0^{a/2} x f'(x) dx = ∫_0^{a/2} 2ax²/(a² - x²) dx = a²(log 3 - 1)。
f(a/2) = 0 なので，部分積分の端の項は両端で消える。 -/
theorem S₁_eq {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : IsF a f) :
    S₁ a f = a ^ 2 * (log 3 - 1) := by
  have h2 : a / 2 ∈ Ico 0 a := ⟨by linarith, by linarith⟩
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f) (v := fun x ↦ x) (u' := fun x ↦ -(2 * a * x / (a ^ 2 - x ^ 2))) (v' := fun _ ↦ 1)
    (a := 0) (b := a / 2)
    (by
      rw [uIcc_of_le h2.1]
      exact hf.1.continuousOn.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt h2.2⟩)
    continuousOn_id
    (fun x hx ↦ by
      rw [min_eq_left h2.1, max_eq_right h2.1] at hx
      exact (hasDerivWithinAt_f hf ⟨hx.1.le, hx.2.trans h2.2⟩).hasDerivAt
        (Ico_mem_nhds hx.1 (hx.2.trans h2.2)))
    (fun x _ ↦ hasDerivAt_id' x)
    ((continuousOn_slope h2.2).intervalIntegrable_of_Icc h2.1) (by simp)
  simp only [mul_one, hf.2.2.2, zero_mul, mul_zero, sub_zero, zero_sub] at hparts
  rw [S₁_eq_integral ha hf, hparts, ← integral_eq_length ha, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- 問2 別解（部分積分）：0 < a < 1 のとき，S₁(a) と S₂(a) の大小は a = 20 - 18 log 3（0 と 1 の間の
数）を境に入れかわる：S₁(a) < S₂(a) となるのは a < 20 - 18 log 3，S₁(a) = S₂(a) となるのは
a = 20 - 18 log 3，S₁(a) > S₂(a) となるのは a > 20 - 18 log 3 のとき。 -/
theorem part2 {a : ℝ} {f : ℝ → ℝ} {Q : Plane} (ha : a ∈ Ioo 0 1) (hf : IsF a f)
    (hQ : IsQ a f Q) :
    20 - 18 * log 3 ∈ Ioo 0 1 ∧
      (S₁ a f < S₂ a Q ↔ a < 20 - 18 * log 3) ∧
      (S₁ a f = S₂ a Q ↔ a = 20 - 18 * log 3) ∧
      (S₂ a Q < S₁ a f ↔ 20 - 18 * log 3 < a) := by
  have hlo : 1.09 < log 3 := by linarith [log_three_gt_d9]
  have hhi : log 3 < 1.10 := by linarith [log_three_lt_d9]
  -- S₁(a) - S₂(a) = a²{a - (20 - 18 log 3)}/18
  have hdiff : S₁ a f - S₂ a Q = a ^ 2 / 18 * (a - (20 - 18 * log 3)) := by
    rw [S₁_eq ha.1 hf, S₂_eq ha hf hQ]
    ring
  have hpos : 0 < a ^ 2 / 18 := by
    have := ha.1
    positivity
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · rw [← sub_neg, hdiff, ← mul_zero (a ^ 2 / 18), mul_lt_mul_iff_right₀ hpos, sub_neg]
  · rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero]
  · rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hpos, sub_pos]

end Alt.IntegrationByParts

end NyushiMath.NMS.Y2026.Medicine.Problem04
