module

public import Mathlib

/-!
# 2026年度入試 理科 第5問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2026.Science.Problem05

/-- P(z) が単位円 C 上を動くときの Q(w)，w = (z - α)³ の軌跡 D。 -/
def D (α : ℂ) : Set ℂ := {w | ∃ z : ℂ, ‖z‖ = 1 ∧ w = (z - α) ^ 3}

/-! ### (1)

偏角の分岐を避けるため `sin (arg w) = Im w / |w|` を使う。u = z + 3，σ = Im u / |u|
（u の偏角の正弦）とおくと sin θ = 3σ - 4σ³ であり，σ は [-1/3, 1/3] 全体を動く。 -/

/-- 3倍角の公式：sin(arg u³) = 3σ - 4σ³（σ = Im u / |u|）。 -/
theorem sin_arg_cube {u : ℂ} (hu : u ≠ 0) :
    Real.sin (Complex.arg (u ^ 3)) = 3 * (u.im / ‖u‖) - 4 * (u.im / ‖u‖) ^ 3 := by
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hr2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him : (u ^ 3).im = 3 * u.re ^ 2 * u.im - u.im ^ 3 := by
    simp [pow_succ]
    ring
  rw [Complex.sin_arg, Complex.norm_pow, him,
    show 3 * (u.im / ‖u‖) - 4 * (u.im / ‖u‖) ^ 3 = (3 * u.im * ‖u‖ ^ 2 - 4 * u.im ^ 3) / ‖u‖ ^ 3 by
      field_simp, hr2]
  ring

/-- |z| = 1 なら σ = Im(z + 3)/|z + 3| は |σ| ≤ 1/3 を満たす。 -/
theorem abs_sigma_le {z : ℂ} (hz : ‖z‖ = 1) : |(z + 3).im / ‖z + 3‖| ≤ 1 / 3 := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    linear_combination -h
  have hpos : 0 < ‖z + 3‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg Complex.re h
    simp at this
    nlinarith
  have hn2 : ‖z + 3‖ ^ 2 = (z.re + 3) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have him : (z + 3).im = z.im := by simp
  rw [him, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  -- 9 Im² ≤ |z + 3|² ⟺ (3 Re z + 1)² ≥ 0
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.elim (fun h₁ h₂ ↦ abs_le.2 ⟨h₁, h₂⟩)
  nlinarith [sq_nonneg (3 * z.re + 1)]

/-- |σ| ≤ 1/3 なら |3σ - 4σ³| ≤ 23/27。 -/
theorem abs_triple_le {σ : ℝ} (h : |σ| ≤ 1 / 3) : |3 * σ - 4 * σ ^ 3| ≤ 23 / 27 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₁),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₂)) (sub_nonneg.2 h₁),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₁)) (sub_nonneg.2 h₂)]

/-- |σ| ≤ 1/3 なる σ に対し，|z| = 1 で Im(z + 3)/|z + 3| = σ となる z がある。 -/
theorem exists_sigma {σ : ℝ} (h : |σ| ≤ 1 / 3) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z + 3 ≠ 0 ∧ (z + 3).im / ‖z + 3‖ = σ := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  -- z + 3 = ρ (c + σ i)，c = √(1 - σ²)，ρ = 3c + √(1 - 9σ²)
  set c := √(1 - σ ^ 2)
  have hc : c ^ 2 = 1 - σ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  set e := √(1 - 9 * σ ^ 2)
  have he : e ^ 2 = 1 - 9 * σ ^ 2 := Real.sq_sqrt (by nlinarith)
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  set ρ := 3 * c + e
  have hρ : 0 < ρ := by positivity
  set u : ℂ := ⟨ρ * c, ρ * σ⟩
  have hu : ‖u‖ = ρ := by
    rw [← abs_of_pos hρ, ← Real.sqrt_sq_eq_abs, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [u]
    linear_combination ρ ^ 2 * hc
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ hρ.ne')
  refine ⟨u - 3, ?_, by simpa using hu0, by simp [hu, u, hρ.ne']⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
  simp only [u, Complex.sub_re, Complex.sub_im]
  norm_num
  -- |ρ(c + σi) - 3|² = ρ²(c² + σ²) - 6ρc + 9 = e² - 9c² + 9 = 1
  linear_combination (ρ ^ 2 - 9) * hc + he

/-- (1) α = -3 のとき，sin θ（θ は w の偏角）のとりうる値の範囲は [-23/27, 23/27]。 -/
theorem part1 (s : ℝ) :
    (∃ z : ℂ, ‖z‖ = 1 ∧ Real.sin (Complex.arg ((z - (-3)) ^ 3)) = s) ↔
      s ∈ Set.Icc (-23 / 27) (23 / 27) := by
  simp only [sub_neg_eq_add]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h0 : z + 3 ≠ 0 := by
      intro h
      have := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left h)
      simp [hz] at this
    have h := abs_le.1 (abs_triple_le (abs_sigma_le hz))
    rw [sin_arg_cube h0, Set.mem_Icc]
    constructor <;> linarith [h.1, h.2]
  · intro hs
    -- 中間値の定理で 3σ - 4σ³ = s となる σ ∈ [-1/3, 1/3] をとる
    have hcont : ContinuousOn (fun σ : ℝ ↦ 3 * σ - 4 * σ ^ 3) (Set.Icc (-1 / 3) (1 / 3)) := by
      fun_prop
    have hs' : s ∈ Set.Icc ((fun σ : ℝ ↦ 3 * σ - 4 * σ ^ 3) (-1 / 3))
        ((fun σ : ℝ ↦ 3 * σ - 4 * σ ^ 3) (1 / 3)) := by
      rw [Set.mem_Icc] at hs ⊢
      norm_num
      constructor <;> linarith [hs.1, hs.2]
    obtain ⟨σ, hσ, hσs⟩ := intermediate_value_Icc (by norm_num) hcont hs'
    obtain ⟨z, hz, h0, hσz⟩ := exists_sigma (abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩)
    exact ⟨z, hz, by rw [sin_arg_cube h0, hσz, ← hσs]⟩

/-- 条件：D は実軸の正の部分および負の部分の両方と共有点を持つ。 -/
def Cond (α : ℂ) : Prop :=
  (∃ w ∈ D α, w.im = 0 ∧ 0 < w.re) ∧ (∃ w ∈ D α, w.im = 0 ∧ w.re < 0)

/-! ### (2) 星形の面積

R(α) の動く範囲は，2つの正三角形
`T₊ = {y ≥ -1, √3|x| + y ≤ 2}` と `T₋ = {y ≤ 1, √3|x| - y ≤ 2}` の和集合（六芒星）である。
面積は y を固定した切り口 `{x | √3|x| ≤ h(y)}` の長さ `2h(y)/√3` を積分して求める。 -/

open MeasureTheory Set

/-- 六芒星 T₊ ∪ T₋（xy 座標）。 -/
def Star : Set (ℝ × ℝ) :=
  {p | -1 ≤ p.2 ∧ √3 * |p.1| + p.2 ≤ 2} ∪ {p | p.2 ≤ 1 ∧ √3 * |p.1| - p.2 ≤ 2}

/-- 六芒星は閉集合。 -/
theorem isClosed_star : IsClosed Star := by
  apply IsClosed.union
  · simp only [Set.ofPred_and]
    exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (by fun_prop) continuous_const)
  · simp only [Set.ofPred_and]
    exact (isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)

/-- 高さ y での切り口の半幅の √3 倍：|y| ≤ 1 なら 2 + |y|，そうでなければ 2 - |y|。 -/
noncomputable def h (y : ℝ) : ℝ := if |y| ≤ 1 then 2 + |y| else 2 - |y|

/-- 高さ y での切り口は区間 [-h(y)/√3, h(y)/√3]。 -/
theorem slice_star (y : ℝ) :
    (fun x ↦ (x, y)) ⁻¹' Star = Icc (-(h y / √3)) (h y / √3) := by
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  ext x
  simp only [Star, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc]
  rw [← abs_le, le_div_iff₀ hs, mul_comm |x|, h]
  split_ifs with hy
  · rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy ⊢
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith
      · intro h; exact Or.inr ⟨hy, by linarith⟩
    · rw [abs_of_nonpos h0] at hy ⊢
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith
      · intro h; exact Or.inl ⟨by linarith, by linarith⟩
  · rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy ⊢
      constructor
      · rintro (⟨_, h⟩ | ⟨h1, _⟩)
        · linarith
        · exact absurd h1 hy
      · intro h; exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos h0] at hy ⊢
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h⟩)
        · exact absurd h1 (by linarith)
        · linarith
      · intro h; exact Or.inr ⟨by linarith, by linarith⟩

/-- 連続関数 f ≥ 0 の [a, b] 上の積分（端点の有無は問わない）。 -/
theorem lintegral_piece {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (hpos : ∀ y ∈ Icc a b, 0 ≤ f y) {s : Set ℝ} (hs : s =ᵐ[volume] Ioc a b) :
    ∫⁻ y in s, ENNReal.ofReal (f y) = ENNReal.ofReal (∫ y in a..b, f y) := by
  rw [setLIntegral_congr hs, intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hpos y (Ioc_subset_Icc_self hy))]

/-- ∫ₐᵇ (c + d y) dy = c(b - a) + d(b² - a²)/2。 -/
theorem integral_affine (a b c d : ℝ) :
    ∫ y in a..b, (c + d * y) = c * (b - a) + d * (b ^ 2 - a ^ 2) / 2 := by
  have hd (y : ℝ) : HasDerivAt (fun y ↦ c * y + d * y ^ 2 / 2) (c + d * y) y := by
    have := ((hasDerivAt_id' y).const_mul c).add (((hasDerivAt_pow 2 y).const_mul d).div_const 2)
    convert this using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
    ((by fun_prop : Continuous fun y : ℝ ↦ c + d * y).intervalIntegrable _ _)]
  ring

/-- 高さ y での切り口の長さ（ENNReal 値）。 -/
noncomputable def sliceLen (y : ℝ) : ENNReal := ENNReal.ofReal (h y / √3 - -(h y / √3))

/-- 切り口が空でないのは -2 < y < 2 のときのみ。 -/
theorem support_sliceLen :
    Function.support sliceLen ⊆ Ioo (-2) (-1) ∪ Icc (-1) 0 ∪ Ioc 0 1 ∪ Ioc 1 2 := by
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  intro y hy
  simp only [Function.mem_support, sliceLen, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hy
  have hy' : 0 < h y := (div_pos_iff_of_pos_right hs).1 (by linarith)
  simp only [h] at hy'
  simp only [mem_union, mem_Ioo, mem_Icc, mem_Ioc]
  split_ifs at hy' with h1
  · rcases le_total 0 y with h0 | h0
    · rcases eq_or_lt_of_le h0 with h0 | h0
      · exact Or.inl (Or.inl (Or.inr ⟨by linarith, h0.symm.le⟩))
      · exact Or.inl (Or.inr ⟨h0, (abs_le.1 h1).2⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨(abs_le.1 h1).1, h0⟩))
  · rw [not_le] at h1
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at h1 hy'
      exact Or.inr ⟨h1, by linarith⟩
    · rw [abs_of_nonpos h0] at h1 hy'
      exact Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith⟩))

/-- 集合 s（a.e. で (a, b]）上で h(y) = p + qy のとき，切り口の長さの積分は
(2/√3) ∫ₐᵇ (p + qy) dy。 -/
theorem lintegral_sliceLen (s : Set ℝ) (a b p q : ℝ) (hab : a ≤ b) (hms : MeasurableSet s)
    (hse : s =ᵐ[volume] Ioc a b) (hF : ∀ y ∈ s, h y = p + q * y)
    (hpos : ∀ y ∈ Icc a b, 0 ≤ p + q * y) :
    ∫⁻ y in s, sliceLen y = ENNReal.ofReal (2 / √3 * (p * (b - a) + q * (b ^ 2 - a ^ 2) / 2)) := by
  rw [setLIntegral_congr_fun hms (g := fun y ↦ ENNReal.ofReal (2 / √3 * (p + q * y)))
      (fun y hy ↦ by simp only [sliceLen]; rw [hF y hy]; congr 1; ring),
    lintegral_piece hab (by fun_prop) (fun y hy ↦ mul_nonneg (by positivity) (hpos y hy)) hse,
    intervalIntegral.integral_const_mul, integral_affine]

/-- 4つの区間 (-2, -1), [-1, 0], (0, 1], (1, 2] での切り口の長さの積分は
それぞれ 1/√3, 5/√3, 5/√3, 1/√3。 -/
theorem lintegral_sliceLen_pieces :
    ∫⁻ y in Ioo (-2) (-1), sliceLen y = ENNReal.ofReal (1 / √3) ∧
      ∫⁻ y in Icc (-1) 0, sliceLen y = ENNReal.ofReal (5 / √3) ∧
      ∫⁻ y in Ioc 0 1, sliceLen y = ENNReal.ofReal (5 / √3) ∧
      ∫⁻ y in Ioc 1 2, sliceLen y = ENNReal.ofReal (1 / √3) := by
  have hIoc {a b : ℝ} : Ioc a b =ᵐ[volume] Ioc a b := Ioc_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lintegral_sliceLen (Ioo (-2) (-1)) (-2) (-1) 2 1 (by norm_num) measurableSet_Ioo
      Ioo_ae_eq_Ioc (fun y hy ↦ by
        have hy0 : y < 0 := by linarith [hy.2]
        have : ¬ |y| ≤ 1 := by rw [abs_of_neg hy0]; linarith [hy.2]
        simp only [h, this, ↓reduceIte]; rw [abs_of_neg hy0]; ring) (fun y hy ↦ by linarith [hy.1])]
    congr 1; ring
  · rw [lintegral_sliceLen (Icc (-1) 0) (-1) 0 2 (-1) (by norm_num) measurableSet_Icc
      Ioc_ae_eq_Icc.symm (fun y hy ↦ by
        simp only [h, abs_le.2 ⟨hy.1, by linarith [hy.2]⟩, ↓reduceIte]
        rw [abs_of_nonpos hy.2]; ring) (fun y hy ↦ by linarith [hy.2])]
    congr 1; ring
  · rw [lintegral_sliceLen (Ioc 0 1) 0 1 2 1 (by norm_num) measurableSet_Ioc hIoc (fun y hy ↦ by
        simp only [h, abs_le.2 ⟨by linarith [hy.1], hy.2⟩, ↓reduceIte]
        rw [abs_of_pos hy.1]; ring) (fun y hy ↦ by linarith [hy.1])]
    congr 1; ring
  · rw [lintegral_sliceLen (Ioc 1 2) 1 2 2 (-1) (by norm_num) measurableSet_Ioc hIoc (fun y hy ↦ by
        have hy0 : 0 < y := by linarith [hy.1]
        have : ¬ |y| ≤ 1 := by rw [abs_of_pos hy0]; linarith [hy.1]
        simp only [h, this, ↓reduceIte]; rw [abs_of_pos hy0]; ring) (fun y hy ↦ by linarith [hy.2])]
    congr 1; ring

/-- 六芒星の面積は 4√3。切り口の長さを積分する（Fubini）。 -/
theorem volume_star : volume Star = ENNReal.ofReal (4 * √3) := by
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm isClosed_star.measurableSet]
  simp only [slice_star, Real.volume_Icc]
  change ∫⁻ y, sliceLen y = _
  obtain ⟨e₁, e₂, e₃, e₄⟩ := lintegral_sliceLen_pieces
  rw [← setLIntegral_eq_of_support_subset support_sliceLen,
    lintegral_union measurableSet_Ioc (Set.disjoint_left.2 fun y h1 h2 ↦ by
      rcases h1 with (h1 | h1) | h1 <;> linarith [h1.2, h2.1]),
    lintegral_union measurableSet_Ioc (Set.disjoint_left.2 fun y h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> linarith [h1.2, h2.1]),
    lintegral_union measurableSet_Icc (Set.disjoint_left.2 fun y h1 h2 ↦ by
      linarith [h1.2, h2.1]),
    e₁, e₂, e₃, e₄, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  linarith

/-! ### (2) 条件の言い換え

w = v³（v = z - α）が正の実数 ⟺ v は 1, ω, ω̄ の正の実数倍（ω = (-1 + √3 i)/2）。
よって条件は「円 |z| = 1 が α から出る3本の半直線 α + r·{1, ω, ω̄}（r > 0）のどれかと交わり，
かつ α - r·{1, ω, ω̄} のどれかとも交わる」となる。半直線 α + rω' と円が交わる条件は
`NearRay`（α が単位円の内部にあるか，-α が半直線 rω' から距離 1 以内の帯にある）。
xy 座標 (x, y) = (√3 u, y) で書くと各条件は u, y の1次不等式になり，六芒星と一致する。 -/

/-- 1 の虚立方根 ω = (-1 + √3 i)/2。 -/
noncomputable def ω : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- ω の実部は -1/2。 -/
@[simp] theorem ω_re : ω.re = -1 / 2 := rfl

/-- ω の虚部は √3/2。 -/
@[simp] theorem ω_im : ω.im = √3 / 2 := rfl

/-- √3 · √3 = 3。 -/
theorem sqrt_three_mul_self : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- v³ の実部と虚部。 -/
theorem cube_re_im (v : ℂ) :
    (v ^ 3).re = v.re ^ 3 - 3 * v.re * v.im ^ 2 ∧ (v ^ 3).im = 3 * v.re ^ 2 * v.im - v.im ^ 3 := by
  constructor <;> simp [pow_succ] <;> ring

/-- Im v = ±√3 Re v のとき Re v³ = -8 (Re v)³ なので，Re v³ > 0 なら Re v < 0。 -/
theorem re_neg_of_im_sq {v : ℂ} (him : v.im ^ 2 = 3 * v.re ^ 2)
    (h : 0 < v.re ^ 3 - 3 * v.re * v.im ^ 2) : v.re < 0 := by
  rw [him] at h
  by_contra hc
  push Not at hc
  nlinarith [pow_nonneg hc 3]

/-- v³ が正の実数なら v は 1, ω, ω̄ のいずれかの正の実数倍。
Im v³ = Im v · (√3 Re v - Im v)(√3 Re v + Im v) = 0 で場合分けする。 -/
theorem cube_pos_imp {v : ℂ} (h : (v ^ 3).im = 0 ∧ 0 < (v ^ 3).re) :
    ∃ r : ℝ, 0 < r ∧ (v = r ∨ v = r * ω ∨ v = r * (starRingEnd ℂ) ω) := by
  have hs := sqrt_three_mul_self
  obtain ⟨hre, him⟩ := cube_re_im v
  rw [hre, him] at h
  obtain ⟨h1, h2⟩ := h
  have h : v.im * ((√3 * v.re - v.im) * (√3 * v.re + v.im)) = 0 := by
    linear_combination h1 + v.im * v.re ^ 2 * hs
  rcases mul_eq_zero.1 h with h | h
  · refine ⟨v.re, ?_, Or.inl (Complex.ext (by simp) (by simp [h]))⟩
    rw [h] at h2
    nlinarith [sq_nonneg v.re]
  rcases mul_eq_zero.1 h with h | h
  · have him' : v.im = √3 * v.re := by linarith
    have hr := re_neg_of_im_sq (by rw [him']; linear_combination v.re ^ 2 * hs) h2
    refine ⟨-2 * v.re, by linarith, Or.inr (Or.inr (Complex.ext ?_ ?_))⟩ <;> simp [ω, him'] <;>
      ring
  · have him' : v.im = -(√3 * v.re) := by linarith
    have hr := re_neg_of_im_sq (by rw [him']; linear_combination v.re ^ 2 * hs) h2
    refine ⟨-2 * v.re, by linarith, Or.inr (Or.inl (Complex.ext ?_ ?_))⟩ <;> simp [ω, him'] <;>
      ring

/-- 1, ω, ω̄ の正の実数倍の3乗は正の実数（ω³ = 1）。 -/
theorem cube_pos_of {v : ℂ} (h : ∃ r : ℝ, 0 < r ∧ (v = r ∨ v = r * ω ∨ v = r * (starRingEnd ℂ) ω)) :
    (v ^ 3).im = 0 ∧ 0 < (v ^ 3).re := by
  have hs := sqrt_three_mul_self
  obtain ⟨r, hr, rfl | rfl | rfl⟩ := h <;> rw [(cube_re_im _).1, (cube_re_im _).2]
  · simp only [Complex.ofReal_re, Complex.ofReal_im]
    constructor <;> nlinarith [pow_pos hr 3]
  · simp only [ω, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    constructor
    · linear_combination (-(r ^ 3 * √3) / 8) * hs
    · nlinarith [pow_pos hr 3]
  · simp only [ω, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    constructor
    · linear_combination (r ^ 3 * √3 / 8) * hs
    · nlinarith [pow_pos hr 3]

/-- v³ が正の実数 ⟺ v は 1, ω, ω̄ のいずれかの正の実数倍。 -/
theorem cube_pos_iff (v : ℂ) :
    ((v ^ 3).im = 0 ∧ 0 < (v ^ 3).re) ↔
      ∃ r : ℝ, 0 < r ∧ (v = r ∨ v = r * ω ∨ v = r * (starRingEnd ℂ) ω) :=
  ⟨cube_pos_imp, cube_pos_of⟩

/-- 半直線 α + rω'（r > 0）と単位円が交わる条件（座標 (x, y) = α，(a, b) = ω'）。 -/
def NearRay (x y a b : ℝ) : Prop :=
  x ^ 2 + y ^ 2 < 1 ∨ (x * a + y * b < 0 ∧ -1 ≤ x * b - y * a ∧ x * b - y * a ≤ 1)

/-- |z| = 1 ⟺ (Re z)² + (Im z)² = 1。 -/
theorem norm_eq_one_iff (z : ℂ) : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> linarith

/-- a² + b² = 1 のとき，r の2次方程式 x² + y² + 2rB + r² = 1（B = xa + yb）が正の解をもつ
⟺ `NearRay`。B² + C² = x² + y²（C = xb - ya）を使う。正の解は r = -B + √(B² + 1 - x² - y²)。 -/
theorem exists_pos_root_iff {x y a b : ℝ} (hω : a ^ 2 + b ^ 2 = 1) :
    (∃ r : ℝ, 0 < r ∧ x ^ 2 + y ^ 2 + 2 * r * (x * a + y * b) + r ^ 2 = 1) ↔
      NearRay x y a b := by
  have hBC : (x * a + y * b) ^ 2 + (x * b - y * a) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * hω
  rw [NearRay]
  set B := x * a + y * b
  set C := x * b - y * a
  constructor
  · rintro ⟨r, hr, h⟩
    by_cases hN : x ^ 2 + y ^ 2 < 1
    · exact Or.inl hN
    · push Not at hN
      have hB : B < 0 := by nlinarith
      have hC : C ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r + B)]
      exact Or.inr ⟨hB, by nlinarith, by nlinarith⟩
  · intro h
    have hD : 0 ≤ B ^ 2 + 1 - (x ^ 2 + y ^ 2) := by
      rcases h with h | ⟨_, h1, h2⟩
      · nlinarith [sq_nonneg B]
      · nlinarith
    set e := √(B ^ 2 + 1 - (x ^ 2 + y ^ 2))
    have he : e ^ 2 = B ^ 2 + 1 - (x ^ 2 + y ^ 2) := Real.sq_sqrt hD
    have he0 : 0 ≤ e := Real.sqrt_nonneg _
    refine ⟨-B + e, ?_, by linear_combination he⟩
    rcases h with h | ⟨h, -, -⟩
    · nlinarith
    · linarith

/-- |ω'| = 1 のとき，半直線 α + rω'（r > 0）が単位円と交わる ⟺ `NearRay`。
|α + rω'|² = |α|² + 2r⟨α, ω'⟩ + r² による。 -/
theorem exists_ray_iff (α ω' : ℂ) (hω : ω'.re ^ 2 + ω'.im ^ 2 = 1) :
    (∃ r : ℝ, 0 < r ∧ ‖α + r * ω'‖ = 1) ↔ NearRay α.re α.im ω'.re ω'.im := by
  have hn (r : ℝ) : ‖α + r * ω'‖ = 1 ↔
      α.re ^ 2 + α.im ^ 2 + 2 * r * (α.re * ω'.re + α.im * ω'.im) + r ^ 2 = 1 := by
    rw [norm_eq_one_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    constructor
    · intro h; linear_combination h - r ^ 2 * hω
    · intro h; linear_combination h + r ^ 2 * hω
  simp only [hn]
  exact exists_pos_root_iff hω

/-- 帯の条件：B < 0 かつ |C| ≤ 1。 -/
def Band (B C : ℝ) : Prop := B < 0 ∧ -1 ≤ C ∧ C ≤ 1

/-- `NearRay` を正の定数倍して書き換える。 -/
theorem nearRay_iff_of {x y a b k B C : ℝ} (hk : 0 < k) (hB : x * a + y * b = k * B)
    (hC : x * b - y * a = C) : NearRay x y a b ↔ x ^ 2 + y ^ 2 < 1 ∨ Band B C := by
  have hkB : k * B < 0 ↔ B < 0 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [NearRay, Band, hB, hC, hkB]

/-! 以下 x = √3 u とおいた (u, y) 座標で考える。 -/

/-- 実軸の正の部分と交わるための3本の帯（-α が半直線 r, rω, rω̄ の近くにある）。 -/
def PosBands (u y : ℝ) : Prop :=
  Band u (-y) ∨ Band (y - u) ((3 * u + y) / 2) ∨ Band (-u - y) ((-3 * u + y) / 2)

/-- 実軸の負の部分と交わるための3本の帯（-α が半直線 -r, -rω, -rω̄ の近くにある）。 -/
def NegBands (u y : ℝ) : Prop :=
  Band (-u) y ∨ Band (u - y) ((-3 * u - y) / 2) ∨ Band (u + y) ((3 * u - y) / 2)

/-- (u, y) 座標での六芒星。 -/
def StarUY (u y : ℝ) : Prop := (-1 ≤ y ∧ 3 * |u| + y ≤ 2) ∨ (y ≤ 1 ∧ 3 * |u| - y ≤ 2)

/-- 円板 3u² + y² < 1 は六芒星に含まれる。 -/
theorem disk_star {u y : ℝ} (h : 3 * u ^ 2 + y ^ 2 < 1) : StarUY u y := by
  refine Or.inl ⟨by nlinarith [sq_nonneg u], ?_⟩
  nlinarith [sq_nonneg (|u| - y), sq_abs u, abs_nonneg u]

/-- 正の側の帯と負の側の帯の共通部分は六芒星に含まれる（9通りの組合せはすべて1次不等式）。 -/
theorem bands_star {u y : ℝ} (hP : PosBands u y) (hN : NegBands u y) : StarUY u y := by
  unfold PosBands NegBands Band at *
  unfold StarUY
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    rcases hP with hP | hP | hP <;> rcases hN with hN | hN | hN <;>
      first
      | (exfalso; linarith [hP.1, hN.1])
      | (left; constructor <;> linarith [hP.1, hP.2.1, hP.2.2, hN.1, hN.2.1, hN.2.2])
      | (right; constructor <;> linarith [hP.1, hP.2.1, hP.2.2, hN.1, hN.2.1, hN.2.2])
  · rw [abs_of_nonpos hu]
    rcases hP with hP | hP | hP <;> rcases hN with hN | hN | hN <;>
      first
      | (exfalso; linarith [hP.1, hN.1])
      | (left; constructor <;> linarith [hP.1, hP.2.1, hP.2.2, hN.1, hN.2.1, hN.2.2])
      | (right; constructor <;> linarith [hP.1, hP.2.1, hP.2.2, hN.1, hN.2.1, hN.2.2])

/-- 単位円板の外にある六芒星の点は正の側の帯のどれかに入る（y = 0, y = ±3u で区切った扇形ごと）。 -/
theorem star_posBands {u y : ℝ} (hD : 1 ≤ 3 * u ^ 2 + y ^ 2) (hS : StarUY u y) :
    PosBands u y := by
  unfold StarUY at hS
  unfold PosBands Band
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at hS
    rcases le_total 0 y with hy | hy
    · exact Or.inr (Or.inr ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
        by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
    · exact Or.inr (Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
        by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
  · rw [abs_of_nonpos hu] at hS
    rcases le_total (-3 * u) y with h1 | h1
    · rcases le_total 0 y with h2 | h2
      · exact Or.inr (Or.inr ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
      · exact Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩
    · rcases le_total y (3 * u) with h2 | h2
      · exact Or.inr (Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
      · exact Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩

/-- 単位円板の外にある六芒星の点は負の側の帯のどれかに入る。 -/
theorem star_negBands {u y : ℝ} (hD : 1 ≤ 3 * u ^ 2 + y ^ 2) (hS : StarUY u y) :
    NegBands u y := by
  unfold StarUY at hS
  unfold NegBands Band
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at hS
    rcases le_total y (3 * u) with h1 | h1
    · rcases le_total (-3 * u) y with h2 | h2
      · exact Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩
      · exact Or.inr (Or.inr ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
    · exact Or.inr (Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
        by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
  · rw [abs_of_nonpos hu] at hS
    rcases le_total 0 y with hy | hy
    · exact Or.inr (Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
        by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
    · exact Or.inr (Or.inr ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
        by rcases hS with h | h <;> linarith [h.1, h.2]⟩)

/-- (u, y) 座標での主張：(円板 ∨ 正の側の帯) ∧ (円板 ∨ 負の側の帯) ⟺ 六芒星。 -/
theorem star_iff_bands (u y : ℝ) :
    (3 * u ^ 2 + y ^ 2 < 1 ∨ PosBands u y) ∧ (3 * u ^ 2 + y ^ 2 < 1 ∨ NegBands u y) ↔
      StarUY u y := by
  by_cases hD : 3 * u ^ 2 + y ^ 2 < 1
  · simp only [hD, true_or, and_self, true_iff]
    exact disk_star hD
  simp only [hD, false_or]
  push Not at hD
  exact ⟨fun h ↦ bands_star h.1 h.2, fun h ↦ ⟨star_posBands hD h, star_negBands hD h⟩⟩

/-- 選言の整理：(D ∨ A) ∨ (D ∨ B) ∨ (D ∨ C) ⟺ D ∨ (A ∨ B ∨ C)。 -/
theorem or_three (D A B C : Prop) : (D ∨ A) ∨ (D ∨ B) ∨ (D ∨ C) ↔ D ∨ (A ∨ B ∨ C) := by
  tauto

/-- D が実軸の正の部分と共有点をもつ ⟺ 半直線 α + r·{1, ω, ω̄}（r > 0）のどれかが単位円と交わる。 -/
theorem pos_iff (α : ℂ) :
    (∃ w ∈ D α, w.im = 0 ∧ 0 < w.re) ↔
      (∃ r : ℝ, 0 < r ∧ ‖α + r * 1‖ = 1) ∨ (∃ r : ℝ, 0 < r ∧ ‖α + r * ω‖ = 1) ∨
        (∃ r : ℝ, 0 < r ∧ ‖α + r * (starRingEnd ℂ) ω‖ = 1) := by
  constructor
  · rintro ⟨w, ⟨z, hz, rfl⟩, h1, h2⟩
    obtain ⟨r, hr, hv | hv | hv⟩ := (cube_pos_iff (z - α)).1 ⟨h1, h2⟩
    · exact Or.inl ⟨r, hr, by rw [mul_one, ← hv, add_sub_cancel]; exact hz⟩
    · exact Or.inr (Or.inl ⟨r, hr, by rw [← hv, add_sub_cancel]; exact hz⟩)
    · exact Or.inr (Or.inr ⟨r, hr, by rw [← hv, add_sub_cancel]; exact hz⟩)
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩) <;> refine ⟨_, ⟨_, h, rfl⟩, ?_⟩ <;>
      rw [add_sub_cancel_left] <;> exact (cube_pos_iff _).2 ⟨r, hr, by simp⟩

/-- D が実軸の負の部分と共有点をもつ ⟺ 半直線 α - r·{1, ω, ω̄}（r > 0）のどれかが単位円と交わる。 -/
theorem neg_iff (α : ℂ) :
    (∃ w ∈ D α, w.im = 0 ∧ w.re < 0) ↔
      (∃ r : ℝ, 0 < r ∧ ‖α + r * (-1)‖ = 1) ∨ (∃ r : ℝ, 0 < r ∧ ‖α + r * (-ω)‖ = 1) ∨
        (∃ r : ℝ, 0 < r ∧ ‖α + r * (-(starRingEnd ℂ) ω)‖ = 1) := by
  -- (α - z)³ = -(z - α)³ が正の実数となる条件に帰着
  have hneg (z : ℂ) : (α - z) ^ 3 = -(z - α) ^ 3 := by ring
  constructor
  · rintro ⟨w, ⟨z, hz, rfl⟩, h1, h2⟩
    have hc : ((α - z) ^ 3).im = 0 ∧ 0 < ((α - z) ^ 3).re := by
      rw [hneg]; simp only [Complex.neg_im, Complex.neg_re]; constructor <;> linarith
    obtain ⟨r, hr, hv | hv | hv⟩ := (cube_pos_iff (α - z)).1 hc
    · exact Or.inl ⟨r, hr, by rw [show α + r * -1 = z by rw [mul_neg_one, ← hv]; ring]; exact hz⟩
    · exact Or.inr (Or.inl ⟨r, hr, by
        rw [show α + r * -ω = z by rw [mul_neg, ← hv]; ring]; exact hz⟩)
    · exact Or.inr (Or.inr ⟨r, hr, by
        rw [show α + r * -(starRingEnd ℂ) ω = z by rw [mul_neg, ← hv]; ring]; exact hz⟩)
  · have key (z : ℂ) (hc : ((α - z) ^ 3).im = 0 ∧ 0 < ((α - z) ^ 3).re) :
        ((z - α) ^ 3).im = 0 ∧ ((z - α) ^ 3).re < 0 := by
      rw [hneg] at hc
      simp only [Complex.neg_im, Complex.neg_re] at hc
      constructor <;> linarith [hc.1, hc.2]
    rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact ⟨_, ⟨_, h, rfl⟩, key _ ((cube_pos_iff _).2 ⟨r, hr, Or.inl (by ring)⟩)⟩
    · exact ⟨_, ⟨_, h, rfl⟩, key _ ((cube_pos_iff _).2 ⟨r, hr, Or.inr (Or.inl (by ring))⟩)⟩
    · exact ⟨_, ⟨_, h, rfl⟩, key _ ((cube_pos_iff _).2 ⟨r, hr, Or.inr (Or.inr (by ring))⟩)⟩

/-- 条件 ⟺ R(α) は六芒星に属する。 -/
theorem cond_iff_star (α : ℂ) : Cond α ↔ (α.re, α.im) ∈ Star := by
  have hs := sqrt_three_mul_self
  have hs0 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hω₁ : (-1 / 2 : ℝ) ^ 2 + (√3 / 2) ^ 2 = 1 := by linear_combination hs / 4
  rw [Cond, pos_iff, neg_iff, exists_ray_iff _ _ (by simp), exists_ray_iff _ _ (by simpa using hω₁),
    exists_ray_iff _ _ (by simpa using hω₁), exists_ray_iff _ _ (by simp),
    exists_ray_iff _ _ (by simpa using hω₁), exists_ray_iff _ _ (by simpa using hω₁)]
  simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
    Complex.conj_im, ω_re, ω_im]
  -- x = √3 u とおく
  set u := α.re / √3
  set y := α.im
  have hx : α.re = √3 * u := by simp only [u]; field_simp
  have hd : (√3 * u) ^ 2 + y ^ 2 = 3 * u ^ 2 + y ^ 2 := by linear_combination u ^ 2 * hs
  rw [hx, nearRay_iff_of (k := √3) (B := u) (C := -y) hs0 (by ring) (by ring),
    nearRay_iff_of (k := √3 / 2) (B := y - u) (C := (3 * u + y) / 2) (by positivity) (by ring)
      (by linear_combination u / 2 * hs),
    nearRay_iff_of (k := √3 / 2) (B := -u - y) (C := (-3 * u + y) / 2) (by positivity) (by ring)
      (by linear_combination -u / 2 * hs),
    nearRay_iff_of (k := √3) (B := -u) (C := y) hs0 (by ring) (by ring),
    nearRay_iff_of (k := √3 / 2) (B := u - y) (C := (-3 * u - y) / 2) (by positivity) (by ring)
      (by linear_combination -u / 2 * hs),
    nearRay_iff_of (k := √3 / 2) (B := u + y) (C := (3 * u - y) / 2) (by positivity) (by ring)
      (by linear_combination u / 2 * hs), hd, or_three, or_three]
  refine (star_iff_bands u y).trans ?_
  have h3 : √3 * |√3 * u| = 3 * |u| := by rw [abs_mul, abs_of_pos hs0, ← mul_assoc, hs]
  simp only [StarUY, Star, Set.mem_union, Set.mem_ofPred_eq, h3]

/-- (2) R(α) が動きうる範囲の面積は 4√3。 -/
theorem part2 : (MeasureTheory.volume {α | Cond α}).toReal = 4 * √3 := by
  have hset : {α | Cond α} = Complex.measurableEquivRealProd ⁻¹' Star := by
    ext α
    exact cond_iff_star α
  rw [hset, Complex.volume_preserving_equiv_real_prod.measure_preimage
    isClosed_star.measurableSet.nullMeasurableSet, volume_star,
    ENNReal.toReal_ofReal (by positivity)]

end TodaiMath.Y2026.Science.Problem05
