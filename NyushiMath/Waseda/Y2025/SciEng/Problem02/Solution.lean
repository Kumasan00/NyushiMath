module

public import Mathlib
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 早稲田大学 2025年度入試 基幹・創造・先進理工学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SciEng.Problem02

open MeasureTheory

/-- 図形 D：連立不等式 0 < x ≦ 1，0 ≦ y ≦ log(1/x) で定まる領域と，y 軸の y ≧ 0 の部分を
合わせたもの。 -/
def D : Set (ℝ × ℝ) :=
  {p | (0 < p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.log (1 / p.1)} ∪ {p | p.1 = 0 ∧ 0 ≤ p.2}

/-- 三角形 PQR（3点 P，Q，R は一直線上にない）が D に含まれる：頂点だけでなく，
三角形の周と内部の全体が D に含まれる。 -/
def IsTriangleInD (P Q R : ℝ × ℝ) : Prop :=
  AffineIndependent ℝ ![P, Q, R] ∧ convexHull ℝ {P, Q, R} ⊆ D

/-- 三角形 PQR の面積。 -/
noncomputable def area (P Q R : ℝ × ℝ) : ℝ := (volume (convexHull ℝ {P, Q, R})).toReal

/-- D の点は x ≧ 0，y ≧ 0 を満たす。 -/
theorem nonneg_of_mem_D {p : ℝ × ℝ} (hp : p ∈ D) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  rcases hp with ⟨hx, hy, -⟩ | ⟨hx, hy⟩
  · exact ⟨hx.1.le, hy⟩
  · exact ⟨hx.ge, hy⟩

/-- D の点は，x > 0 ならば曲線 y = -log x の下側（曲線上を含む）にある：log x + y ≦ 0。 -/
theorem log_add_nonpos_of_mem_D {p : ℝ × ℝ} (hp : p ∈ D) (hx : 0 < p.1) :
    Real.log p.1 + p.2 ≤ 0 := by
  rcases hp with ⟨-, -, hy⟩ | ⟨hx', -⟩
  · rw [one_div, Real.log_inv] at hy
    linarith
  · exact absurd hx' hx.ne'

/-- 3点が一直線上にないので，D に含まれる三角形 PQR は x > 0 の点を含む（y 軸に含まれない）。 -/
theorem exists_pos_of_isTriangleInD {P Q R : ℝ × ℝ} (h : IsTriangleInD P Q R) :
    ∃ p ∈ convexHull ℝ {P, Q, R}, 0 < p.1 := by
  by_contra! hc
  have hx : ∀ p ∈ ({P, Q, R} : Set (ℝ × ℝ)), p.1 = 0 := fun p hp ↦
    have hp' := subset_convexHull ℝ _ hp
    (hc p hp').antisymm (nonneg_of_mem_D (h.2 hp')).1
  refine affineIndependent_iff_not_collinear_set.1 h.1
    ((collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨0, (0, 1), fun p hp ↦ ⟨p.2, ?_⟩⟩)
  ext <;> simp [hx p hp]

/-- D に含まれる三角形 T は，曲線 C：y = -log x（0 < x ≦ 1）のある点 (t, -log t) での接線の
下側にある：T を y 軸の正の向きに C と共有点をもつまで平行移動し，移動前に共有点であった
T の点を K(t, c) とする。K は T の点で log x + y，つまり x eʸ を最大にするから，K から T の点 (x, y) へ
向かうときの x eʸ の変化率は 0 以下で，(x - t)/t + (y - c) ≦ 0。c ≦ -log t と合わせればよい。 -/
theorem exists_tangent_above {P Q R : ℝ × ℝ} (h : IsTriangleInD P Q R) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧
      ∀ p ∈ convexHull ℝ {P, Q, R}, p.2 ≤ -(1 / t) * (p.1 - t) - Real.log t := by
  obtain ⟨p₀, hp₀, hp₀x⟩ := exists_pos_of_isTriangleInD h
  have hcpt : IsCompact (convexHull ℝ {P, Q, R}) :=
    (Set.toFinite {P, Q, R}).isCompact_convexHull ℝ
  obtain ⟨K, hK, hmax⟩ := hcpt.exists_isMaxOn ⟨p₀, hp₀⟩
    (f := fun p : ℝ × ℝ ↦ p.1 * Real.exp p.2) (by fun_prop)
  have hKx : 0 < K.1 := by
    have h₁ : p₀.1 * Real.exp p₀.2 ≤ K.1 * Real.exp K.2 := hmax hp₀
    exact pos_of_mul_pos_left ((mul_pos hp₀x (Real.exp_pos _)).trans_le h₁) (Real.exp_pos _).le
  have hKD := log_add_nonpos_of_mem_D (h.2 hK) hKx
  have hKy := (nonneg_of_mem_D (h.2 hK)).2
  refine ⟨K.1, hKx, (Real.log_nonpos_iff hKx.le).1 (by linarith), fun p hp ↦ ?_⟩
  -- K から p へ向かう方向の x eʸ の変化率
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * Real.exp q.2) _ K :=
    hasFDerivAt_fst.mul hasFDerivAt_snd.exp
  have hle := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_convexHull ℝ _).segment_subset hK hp))
  have hle' : (K.1 * (p.2 - K.2) + (p.1 - K.1)) * Real.exp K.2 ≤ 0 := by
    simp at hle
    linarith
  have hlin := nonpos_of_mul_nonpos_left hle' (Real.exp_pos _)
  have hdiv : p.2 - K.2 + 1 / K.1 * (p.1 - K.1) ≤ 0 := by
    have : p.2 - K.2 + 1 / K.1 * (p.1 - K.1) = (K.1 * (p.2 - K.2) + (p.1 - K.1)) / K.1 := by
      field_simp
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg hlin hKx.le
  linarith

/-- x 切片 tm，y 切片 m（t > 0，m > 0）の直線 y = -x/t + m と x 軸，y 軸で囲まれる三角形の面積は
tm²/2。 -/
theorem area_intercepts {t m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    area 0 (t * m, 0) (0, m) = t * m ^ 2 / 2 := by
  have h : (t * m - 0) * (m - 0) - (0 - 0) * (0 - 0) = t * m * m := by ring
  rw [area, NyushiMath.area_triangle]
  simp only [Prod.fst_zero, Prod.snd_zero]
  rw [h, abs_of_pos (by positivity)]
  ring

/-- x ≧ 0，y ≧ 0 の範囲で直線 y = -x/t + m（t > 0，m > 0）の下側にある三角形の面積は，直線と x 軸，
y 軸で囲まれる三角形の面積 tm²/2 以下。 -/
theorem area_le_of_below_line {P Q R : ℝ × ℝ} (h : IsTriangleInD P Q R) {t m : ℝ} (ht : 0 < t)
    (hm : 0 < m) (hle : ∀ p ∈ convexHull ℝ {P, Q, R}, p.2 ≤ -(1 / t) * p.1 + m) :
    area P Q R ≤ t * m ^ 2 / 2 := by
  rw [← area_intercepts ht hm]
  refine ENNReal.toReal_mono ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top.ne
    (measure_mono fun p hp ↦ ?_)
  obtain ⟨hx, hy⟩ := nonneg_of_mem_D (h.2 hp)
  refine NyushiMath.mem_convexHull_triangle_zero_iff.2
    ⟨p.1 / (t * m), p.2 / m, by positivity, by positivity, ?_, ?_⟩
  · have h₁ : p.1 / (t * m) + p.2 / m = (1 / t * p.1 + p.2) / m := by field_simp
    rw [h₁, div_le_one hm]
    linarith [hle p hp]
  · ext <;> simp <;> field_simp

/-- 接線と x 軸，y 軸で囲まれる三角形の面積 S(t) = t(1 - log t)²/2 の導関数は
S'(t) = (log t - 1)(log t + 1)/2。 -/
theorem hasDerivAt_tangentArea {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ t * (1 - Real.log t) ^ 2 / 2)
      ((Real.log t - 1) * (Real.log t + 1) / 2) t := by
  convert ((hasDerivAt_id' t).fun_mul
    (((Real.hasDerivAt_log ht.ne').const_sub 1).fun_pow 2)).div_const 2 using 1
  simp
  field_simp
  ring

/-- S(t) は 0 < t ≦ 1/e で増加，1/e ≦ t ≦ 1 で減少するから，S(t) ≦ S(1/e) = 2/e。 -/
theorem tangentArea_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t * (1 - Real.log t) ^ 2 / 2 ≤ 2 / Real.exp 1 := by
  have he : 0 < (Real.exp 1)⁻¹ := by positivity
  have hlog : Real.log (Real.exp 1)⁻¹ = -1 := by rw [Real.log_inv, Real.log_exp]
  have hval : (Real.exp 1)⁻¹ * (1 - Real.log (Real.exp 1)⁻¹) ^ 2 / 2 = 2 / Real.exp 1 := by
    rw [hlog]
    ring
  rw [← hval]
  rcases le_total t (Real.exp 1)⁻¹ with h | h
  · refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.exp 1)⁻¹)
      (fun x hx ↦ (hasDerivAt_tangentArea hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_tangentArea (interior_subset hx).1).differentiableAt
        |>.differentiableWithinAt) (fun x hx ↦ ?_) ⟨ht, h⟩ ⟨he, le_rfl⟩ h
    have hx' := interior_subset hx
    have := Real.log_le_log hx'.1 hx'.2
    rw [(hasDerivAt_tangentArea hx'.1).deriv]
    nlinarith
  · have hpos : ∀ x ∈ Set.Icc (Real.exp 1)⁻¹ 1, 0 < x := fun x hx ↦ he.trans_le hx.1
    refine antitoneOn_of_deriv_nonpos (convex_Icc (Real.exp 1)⁻¹ 1)
      (fun x hx ↦ (hasDerivAt_tangentArea (hpos x hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_tangentArea (hpos x (interior_subset hx))).differentiableAt
        |>.differentiableWithinAt) (fun x hx ↦ ?_) ⟨le_rfl, h.trans ht1⟩ ⟨h, ht1⟩ h
    have hx' := interior_subset hx
    have h₁ := Real.log_le_log he hx'.1
    have h₂ := Real.log_nonpos (hpos x hx').le hx'.2
    rw [(hasDerivAt_tangentArea (hpos x hx')).deriv]
    nlinarith

/-- 3点 (0, 0)，(2/e, 0)，(0, 2) は一直線上にない。 -/
theorem affineIndependent_vertices :
    AffineIndependent ℝ ![(0 : ℝ × ℝ), ((Real.exp 1)⁻¹ * 2, 0), (0, 2)] := by
  rw [NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub, LinearIndependent.pair_iff]
  intro a b h
  simpa using h

/-- 最大値をとる三角形：点 (1/e, 1) での C の接線 y = -ex + 2 と x 軸，y 軸で囲まれる三角形
（頂点は (0, 0)，(2/e, 0)，(0, 2)）は D に含まれる。C は下に凸で，接線は C の下側にあるから。 -/
theorem isTriangleInD_tangent :
    IsTriangleInD 0 ((Real.exp 1)⁻¹ * 2, 0) (0, 2) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨affineIndependent_vertices, fun p hp ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := NyushiMath.mem_convexHull_triangle_zero_iff.1 hp
  rcases ha.eq_or_lt with rfl | ha
  · exact Or.inr (by simpa using hb)
  · have hx : 0 < a * ((Real.exp 1)⁻¹ * 2) := by positivity
    -- 接線は C の下側：log(ex) ≦ ex - 1
    have hlog : Real.log (a * ((Real.exp 1)⁻¹ * 2)) ≤ 2 * a - 2 := by
      have h₁ := Real.log_le_sub_one_of_pos (show 0 < 2 * a by positivity)
      have h₂ : a * ((Real.exp 1)⁻¹ * 2) = 2 * a / Real.exp 1 := by ring
      rw [h₂, Real.log_div (by positivity) he.ne', Real.log_exp]
      linarith
    refine Or.inl ⟨⟨by simpa using hx, ?_⟩, by simpa using hb, ?_⟩
    · have := (Real.log_nonpos_iff hx.le).1 (by linarith)
      simpa using this
    · rw [one_div, Real.log_inv]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero,
        zero_add]
      linarith

/-- D に含まれる三角形の面積の最大値は 2/e である。 -/
theorem main :
    IsGreatest {S | ∃ P Q R, IsTriangleInD P Q R ∧ area P Q R = S} (2 / Real.exp 1) := by
  refine ⟨⟨_, _, _, isTriangleInD_tangent, ?_⟩, ?_⟩
  · rw [area_intercepts (by positivity) two_pos]
    ring
  · rintro _ ⟨P, Q, R, h, rfl⟩
    obtain ⟨t, ht, ht1, hle⟩ := exists_tangent_above h
    refine (area_le_of_below_line h ht (m := 1 - Real.log t) ?_ fun p hp ↦ ?_).trans
      (tangentArea_le ht ht1)
    · linarith [Real.log_nonpos ht.le ht1]
    · have : 1 / t * t = 1 := one_div_mul_cancel ht.ne'
      linarith [hle p hp]

namespace Alt.Separation

/-- C：y = -log x の上側（C 上を除く）{(x, y) | x > 0，-log x < y} は凸集合。 -/
theorem convex_above : Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Ioi 0 ∧ -Real.log p.1 < p.2} :=
  strictConcaveOn_log_Ioi.concaveOn.neg.convex_strict_epigraph

/-- C：y = -log x の上側（C 上を除く）は開集合。 -/
theorem isOpen_above : IsOpen {p : ℝ × ℝ | p.1 ∈ Set.Ioi 0 ∧ -Real.log p.1 < p.2} := by
  have h : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 + Real.log p.1) {p | 0 < p.1} :=
    continuousOn_snd.add (continuousOn_fst.log fun p hp ↦ ne_of_gt hp)
  convert h.isOpen_inter_preimage (isOpen_lt continuous_const continuous_fst)
    (isOpen_Ioi (a := (0 : ℝ))) using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_preimage]
  exact and_congr_right fun _ ↦ by constructor <;> intro <;> linarith

/-- 凸集合の分離定理：D に含まれる三角形 T と C の上側は交わらない凸集合だから，
直線 ax + by = c で分けられる（T は ax + by ≦ c，C の上側は ax + by > c の側）。 -/
theorem exists_separating {P Q R : ℝ × ℝ} (h : IsTriangleInD P Q R) :
    ∃ a b c : ℝ, (∀ x y, 0 < x → -Real.log x < y → c < a * x + b * y) ∧
      ∀ p ∈ convexHull ℝ {P, Q, R}, a * p.1 + b * p.2 ≤ c := by
  obtain ⟨f, u, h₁, h₂⟩ := geometric_hahn_banach_open convex_above isOpen_above
    (convex_convexHull ℝ {P, Q, R}) (Set.disjoint_left.2 fun p hp hpT ↦ by
      linarith [hp.2, log_add_nonpos_of_mem_D (h.2 hpT) hp.1])
  have hf : ∀ p : ℝ × ℝ, f p = f (1, 0) * p.1 + f (0, 1) * p.2 := fun p ↦ by
    have : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  refine ⟨-f (1, 0), -f (0, 1), -u, fun x y hx hy ↦ ?_, fun p hp ↦ ?_⟩
  · have := h₁ (x, y) ⟨hx, hy⟩
    rw [hf] at this
    linarith
  · have := h₂ p hp
    rw [hf] at this
    linarith

/-- 分離直線 ax + by = c の係数は a > 0，b > 0：T の点 (x₀, y₀)（x₀ > 0）から x 軸の正の向き，
y 軸の正の向きのどちらに進んでも C の上側に入るから。 -/
theorem coeff_pos {a b c x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (h₀ : a * x₀ + b * y₀ ≤ c)
    (h : ∀ x y, 0 < x → -Real.log x < y → c < a * x + b * y) : 0 < a ∧ 0 < b := by
  constructor
  · have hx : 1 < x₀ + 1 := by linarith
    have h₁ := h (x₀ + 1) y₀ (by linarith) (by linarith [Real.log_pos hx])
    linarith
  · have hy : y₀ < max y₀ (-Real.log x₀) + 1 := by linarith [le_max_left y₀ (-Real.log x₀)]
    have h₁ := h x₀ (max y₀ (-Real.log x₀) + 1) hx₀
      (by linarith [le_max_right y₀ (-Real.log x₀)])
    have h₂ : 0 < b * (max y₀ (-Real.log x₀) + 1 - y₀) := by linarith
    exact pos_of_mul_pos_left h₂ (by linarith)

/-- 傾き -1/t（t = b/a）の分離直線は，C 上の点 (t, -log t) より上側にはないから，その点での接線
y = -x/t + 1 - log t の下側にある（重なる場合を含む）。したがって T はこの接線の下側にある。 -/
theorem exists_tangent_above {P Q R : ℝ × ℝ} (h : IsTriangleInD P Q R) :
    ∃ t, 0 < t ∧ 0 < 1 - Real.log t ∧
      ∀ p ∈ convexHull ℝ {P, Q, R}, p.2 ≤ -(1 / t) * p.1 + (1 - Real.log t) := by
  obtain ⟨a, b, c, hC, hT⟩ := exists_separating h
  obtain ⟨p₀, hp₀, hx₀⟩ := exists_pos_of_isTriangleInD h
  have hy₀ := (nonneg_of_mem_D (h.2 hp₀)).2
  obtain ⟨ha, hb⟩ := coeff_pos hx₀ hy₀ (hT p₀ hp₀) hC
  have ht : 0 < b / a := div_pos hb ha
  have hat : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
  have hc : c ≤ b * (1 - Real.log (b / a)) := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have h₁ := hC (b / a) (-Real.log (b / a) + ε / b) ht (by linarith [div_pos hε hb])
    have h₂ : b * (ε / b) = ε := mul_div_cancel₀ ε hb.ne'
    linarith
  refine ⟨b / a, ht, ?_, fun p hp ↦ ?_⟩
  · have h₁ : 0 < a * p₀.1 := mul_pos ha hx₀
    have h₂ : 0 ≤ b * p₀.2 := mul_nonneg hb.le hy₀
    exact pos_of_mul_pos_right (by linarith [hT p₀ hp₀]) hb.le
  · refine le_of_mul_le_mul_left ?_ hb
    have h₁ : b * (-(1 / (b / a)) * p.1 + (1 - Real.log (b / a))) =
        b * (1 - Real.log (b / a)) - a * p.1 := by
      field_simp
      ring
    linarith [hT p hp]

/-- t(1 - log t)²/2 ≦ 2/e（t > 0，1 - log t > 0）：s = 1 - log t とおくと t = e^(1 - s) で，
eˣ ≧ x + 1 から s/2 ≦ e^(s/2 - 1)，2乗して s² ≦ 4e^(s - 2)。 -/
theorem tangentArea_le {t : ℝ} (ht : 0 < t) (hs : 0 < 1 - Real.log t) :
    t * (1 - Real.log t) ^ 2 / 2 ≤ 2 / Real.exp 1 := by
  have h₁ : (1 - Real.log t) / 2 ≤ Real.exp ((1 - Real.log t) / 2 - 1) := by
    linarith [Real.add_one_le_exp ((1 - Real.log t) / 2 - 1)]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : t * Real.exp ((1 - Real.log t) / 2 - 1) ^ 2 = 1 / Real.exp 1 := by
    nth_rw 1 [← Real.exp_log ht]
    rw [← Real.exp_natCast_mul, ← Real.exp_add, one_div, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have h₄ := mul_le_mul_of_nonneg_left h₂ ht.le
  rw [h₃] at h₄
  calc t * (1 - Real.log t) ^ 2 / 2 = 2 * (t * ((1 - Real.log t) / 2) ^ 2) := by ring
    _ ≤ 2 * (1 / Real.exp 1) := by linarith
    _ = 2 / Real.exp 1 := by ring

/-- 別解（凸集合の分離定理）：D に含まれる三角形の面積の最大値は 2/e である。三角形と曲線の上側を
分ける直線をとり，それに平行な接線で面積をおさえる。最大値は不等式 eˣ ≧ x + 1 から求める。 -/
theorem main :
    IsGreatest {S | ∃ P Q R, IsTriangleInD P Q R ∧ area P Q R = S} (2 / Real.exp 1) := by
  refine ⟨⟨_, _, _, isTriangleInD_tangent, ?_⟩, ?_⟩
  · rw [area_intercepts (by positivity) two_pos]
    ring
  · rintro _ ⟨P, Q, R, h, rfl⟩
    obtain ⟨t, ht, hs, hle⟩ := exists_tangent_above h
    exact (area_le_of_below_line h ht hs hle).trans (tangentArea_le ht hs)

end Alt.Separation

namespace Alt.Hyperbola

/-- 3点が一直線上にないので，D に含まれる三角形 PQR は y > 0 の点を含む（x 軸に含まれない）。 -/
theorem exists_snd_pos {P Q R : ℝ × ℝ} (h : IsTriangleInD P Q R) :
    ∃ p ∈ convexHull ℝ {P, Q, R}, 0 < p.2 := by
  by_contra! hc
  have hy : ∀ p ∈ ({P, Q, R} : Set (ℝ × ℝ)), p.2 = 0 := fun p hp ↦
    have hp' := subset_convexHull ℝ _ hp
    (hc p hp').antisymm (nonneg_of_mem_D (h.2 hp')).2
  refine affineIndependent_iff_not_collinear_set.1 h.1
    ((collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨0, (1, 0), fun p hp ↦ ⟨p.1, ?_⟩⟩)
  ext <;> simp [hy p hp]

/-- D に含まれる三角形 T は xy > 0 の点を含む：x > 0 の点と y > 0 の点の中点をとればよい。 -/
theorem exists_mul_pos {P Q R : ℝ × ℝ} (h : IsTriangleInD P Q R) :
    ∃ p ∈ convexHull ℝ {P, Q, R}, 0 < p.1 * p.2 := by
  obtain ⟨p, hp, hpx⟩ := exists_pos_of_isTriangleInD h
  obtain ⟨q, hq, hqy⟩ := exists_snd_pos h
  have hp₀ := nonneg_of_mem_D (h.2 hp)
  have hq₀ := nonneg_of_mem_D (h.2 hq)
  refine ⟨_, convex_convexHull ℝ _ hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num), ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact mul_pos (by linarith [hq₀.1]) (by linarith [hp₀.2])

/-- D に含まれる三角形 T 上で積 xy を最大にする点を K(p, q) とすると，p > 0，q > 0 で，T は双曲線
xy = pq の K における接線 x/p + y/q = 2 の下側にある：T は凸だから，K から T の点 (x, y) へ向かう
ときの xy の変化率 q(x - p) + p(y - q) は 0 以下。 -/
theorem exists_hyperbola_tangent {P Q R : ℝ × ℝ} (h : IsTriangleInD P Q R) :
    ∃ K ∈ convexHull ℝ {P, Q, R}, 0 < K.1 ∧ 0 < K.2 ∧
      ∀ p ∈ convexHull ℝ {P, Q, R}, K.2 * p.1 + K.1 * p.2 ≤ 2 * (K.1 * K.2) := by
  obtain ⟨p₀, hp₀, hpos⟩ := exists_mul_pos h
  obtain ⟨K, hK, hmax⟩ := ((Set.toFinite {P, Q, R}).isCompact_convexHull ℝ).exists_isMaxOn
    ⟨p₀, hp₀⟩ (f := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop)
  have hKpos : 0 < K.1 * K.2 := hpos.trans_le (hmax hp₀)
  have hK₀ := nonneg_of_mem_D (h.2 hK)
  refine ⟨K, hK, pos_of_mul_pos_left hKpos hK₀.2, pos_of_mul_pos_right hKpos hK₀.1,
    fun p hp ↦ ?_⟩
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.2) _ K :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := K)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := K))
  have hle := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_convexHull ℝ _).segment_subset hK hp))
  simp at hle
  linarith

/-- D の点 (p, q)（p > 0）では pq ≦ 1/e：p ≦ e^(-q) と q ≦ e^(q - 1) をかける。 -/
theorem mul_le_of_mem_D {p : ℝ × ℝ} (hp : p ∈ D) (hx : 0 < p.1) :
    p.1 * p.2 ≤ 1 / Real.exp 1 := by
  have h₁ : p.1 ≤ Real.exp (-p.2) :=
    (Real.log_le_iff_le_exp hx).1 (by linarith [log_add_nonpos_of_mem_D hp hx])
  have h₂ : p.2 ≤ Real.exp (p.2 - 1) := by linarith [Real.add_one_le_exp (p.2 - 1)]
  refine (mul_le_mul h₁ h₂ (nonneg_of_mem_D hp).2 (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, one_div, ← Real.exp_neg]
  congr 1
  ring

/-- 別解（双曲線 xy = 1/e）：D に含まれる三角形の面積の最大値は 2/e である。三角形上で xy を最大に
する点 K(p, q) をとると，双曲線 xy = pq の K における接線と両軸が作る三角形の面積は 2pq で，
pq ≦ 1/e。 -/
theorem main :
    IsGreatest {S | ∃ P Q R, IsTriangleInD P Q R ∧ area P Q R = S} (2 / Real.exp 1) := by
  refine ⟨⟨_, _, _, isTriangleInD_tangent, ?_⟩, ?_⟩
  · rw [area_intercepts (by positivity) two_pos]
    ring
  · rintro _ ⟨P, Q, R, h, rfl⟩
    obtain ⟨K, hK, hp, hq, hle⟩ := exists_hyperbola_tangent h
    calc area P Q R ≤ K.1 / K.2 * (2 * K.2) ^ 2 / 2 :=
          area_le_of_below_line h (div_pos hp hq) (by linarith) fun p hpT ↦ by
            rw [← sub_nonneg]
            have h₁ : -(1 / (K.1 / K.2)) * p.1 + 2 * K.2 - p.2 =
                (2 * (K.1 * K.2) - (K.2 * p.1 + K.1 * p.2)) / K.1 := by
              field_simp
              ring
            rw [h₁]
            exact div_nonneg (sub_nonneg.2 (hle p hpT)) hp.le
      _ = 2 * (K.1 * K.2) := by field_simp
      _ ≤ 2 * (1 / Real.exp 1) := by linarith [mul_le_of_mem_D (h.2 hK) hp]
      _ = 2 / Real.exp 1 := by ring

end Alt.Hyperbola

end NyushiMath.Waseda.Y2025.SciEng.Problem02
