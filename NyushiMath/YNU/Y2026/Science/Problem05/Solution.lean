module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Convexity
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.RegionBetween

/-!
# 横浜国立大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Science.Problem05

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = 5 log(x² + 1) + 3x（実数全体で定義。真数は x² + 1 > 0）。 -/
noncomputable def f (x : ℝ) : ℝ := 5 * log (x ^ 2 + 1) + 3 * x

/-- 曲線 C：y = f(x)。 -/
def curve : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 点 A の条件：A は C の変曲点のうち，x 座標が負であるもの。 -/
def IsA (A : ℝ × ℝ) : Prop := IsInflectionPoint f A ∧ A.1 < 0

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 直線 ℓ：y = -2x + 5 log 2 - 5（(2) の答えを代入）。 -/
noncomputable def ell : Set (ℝ × ℝ) := {X | X.2 = -2 * X.1 + 5 * log 2 - 5}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- C，ℓ および y 軸で囲まれた部分：C 上にも ℓ 上にも y 軸上にもない点のうち，C，ℓ，y 軸を
横切らずに行ける範囲（C，ℓ，y 軸の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve ∪ ell ∪ yAxis ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ ell ∪ yAxis)ᶜ p)}

/-- 囲まれた部分の面積。 -/
noncomputable def area : ℝ := (volume region).toReal

/-- 真数は正：x² + 1 > 0。 -/
theorem sq_add_one_pos (x : ℝ) : 0 < x ^ 2 + 1 := by positivity

/-- log(x² + 1) の微分：(log(x² + 1))' = 2x/(x² + 1)。 -/
theorem hasDerivAt_log_sq_add_one (x : ℝ) :
    HasDerivAt (fun y ↦ log (y ^ 2 + 1)) (2 * x / (x ^ 2 + 1)) x := by
  have h : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 1
  exact h.log (sq_add_one_pos x).ne'

/-- f'(x) = 5·2x/(x² + 1) + 3 = (3x + 1)(x + 3)/(x² + 1)。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f ((3 * x + 1) * (x + 3) / (x ^ 2 + 1)) x := by
  have hx := (sq_add_one_pos x).ne'
  have h := ((hasDerivAt_log_sq_add_one x).const_mul 5).add ((hasDerivAt_id' x).const_mul 3)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- f' の式：f'(x) = (3x + 1)(x + 3)/(x² + 1)。 -/
theorem deriv_f : deriv f = fun x ↦ (3 * x + 1) * (x + 3) / (x ^ 2 + 1) :=
  funext fun x ↦ (hasDerivAt_f x).deriv

/-- f' を微分して f''(x) = -10(x - 1)(x + 1)/(x² + 1)²。 -/
theorem hasDerivAt_deriv_f (x : ℝ) :
    HasDerivAt (deriv f) (-10 * (x - 1) * (x + 1) / (x ^ 2 + 1) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (3 * y + 1) * (y + 3)) (6 * x + 10) x := by
    have h := (((hasDerivAt_id' x).const_mul 3).add_const 1).mul ((hasDerivAt_id' x).add_const 3)
    convert h using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 1
  rw [deriv_f]
  refine (h1.div h2 (sq_add_one_pos x).ne').congr_deriv ?_
  ring

/-- f'' の式：f''(x) = -10(x - 1)(x + 1)/(x² + 1)²。 -/
theorem deriv2_f (x : ℝ) : deriv^[2] f x = -10 * (x - 1) * (x + 1) / (x ^ 2 + 1) ^ 2 := by
  rw [Function.iterate_succ_apply, Function.iterate_one]
  exact (hasDerivAt_deriv_f x).deriv

/-- f は連続。 -/
theorem continuous_f : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_f x).continuousAt

/-- f は x ≤ -3 で増加（x < -3 で 3x + 1 < 0，x + 3 < 0 より f'(x) > 0）。 -/
theorem strictMonoOn_Iic : StrictMonoOn f (Set.Iic (-3)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) continuous_f.continuousOn fun x hx ↦ by
    rw [interior_Iic] at hx
    rw [deriv_f]
    exact div_pos (mul_pos_of_neg_of_neg (by linarith [Set.mem_Iio.1 hx])
      (by linarith [Set.mem_Iio.1 hx])) (sq_add_one_pos x)

/-- f は -3 ≤ x ≤ -1/3 で減少（-3 < x < -1/3 で 3x + 1 < 0，x + 3 > 0 より f'(x) < 0）。 -/
theorem strictAntiOn_Icc : StrictAntiOn f (Set.Icc (-3) (-1 / 3)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_f.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    rw [deriv_f]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [hx.2])
      (by linarith [hx.1])) (sq_add_one_pos x)

/-- f は x ≥ -1/3 で増加（x > -1/3 で 3x + 1 > 0，x + 3 > 0 より f'(x) > 0）。 -/
theorem strictMonoOn_Ici : StrictMonoOn f (Set.Ici (-1 / 3)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) continuous_f.continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx
    rw [deriv_f]
    exact div_pos (mul_pos (by linarith [Set.mem_Ioi.1 hx]) (by linarith [Set.mem_Ioi.1 hx]))
      (sq_add_one_pos x)

/-- x = -3 で極大：左の区間 x ≤ -3 で増加，右の区間 [-3, -1/3] で減少。 -/
theorem isLocalMax_neg_three : IsLocalMax f (-3) := by
  filter_upwards [Iio_mem_nhds (by norm_num : (-3 : ℝ) < -1 / 3)] with y hy
  rcases le_total y (-3) with h | h
  · exact strictMonoOn_Iic.monotoneOn h (Set.mem_Iic.2 le_rfl) h
  · exact strictAntiOn_Icc.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨h, (Set.mem_Iio.1 hy).le⟩ h

/-- x = -1/3 で極小：左の区間 [-3, -1/3] で減少，右の区間 x ≥ -1/3 で増加。 -/
theorem isLocalMin_neg_one_third : IsLocalMin f (-1 / 3) := by
  filter_upwards [Ioi_mem_nhds (by norm_num : (-3 : ℝ) < -1 / 3)] with y hy
  rcases le_total y (-1 / 3) with h | h
  · exact strictAntiOn_Icc.antitoneOn ⟨(Set.mem_Ioi.1 hy).le, h⟩ ⟨by norm_num, le_rfl⟩ h
  · exact strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 le_rfl) h h

/-- x = -3 は極小でない：左側の x ≤ -3 で増加する。 -/
theorem not_isLocalMin_neg_three : ¬IsLocalMin f (-3) := by
  refine NyushiMath.not_isLocalMin_of_left ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact strictMonoOn_Iic (Set.mem_Iic.2 (Set.mem_Iio.1 hy).le) (Set.mem_Iic.2 le_rfl) hy

/-- x = -1/3 は極大でない：右側の x ≥ -1/3 で増加する。 -/
theorem not_isLocalMax_neg_one_third : ¬IsLocalMax f (-1 / 3) := by
  refine NyushiMath.not_isLocalMax_of_right ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact strictMonoOn_Ici (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (Set.mem_Ioi.1 hy).le) hy

/-- 極大となるのは x = -3 だけ（増減表より）。 -/
theorem localMax_set : {x | IsLocalMax f x} = {-3} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hm ↦ ?_, fun h ↦ h ▸ isLocalMax_neg_three⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact NyushiMath.not_isLocalMax_of_strictMonoOn (a := x - 1) ⟨by linarith, h⟩
      (strictMonoOn_Iic.mono Set.Icc_subset_Iic_self) hm
  rcases lt_trichotomy x (-1 / 3) with h' | rfl | h'
  · exact NyushiMath.not_isLocalMax_of_strictAntiOn ⟨h, h'⟩ strictAntiOn_Icc hm
  · exact not_isLocalMax_neg_one_third hm
  · exact NyushiMath.not_isLocalMax_of_strictMonoOn (b := x + 1) ⟨h', by linarith⟩
      (strictMonoOn_Ici.mono Set.Icc_subset_Ici_self) hm

/-- 極小となるのは x = -1/3 だけ（増減表より）。 -/
theorem localMin_set : {x | IsLocalMin f x} = {-1 / 3} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hm ↦ ?_, fun h ↦ h ▸ isLocalMin_neg_one_third⟩
  by_contra hne
  rcases lt_trichotomy x (-3) with h | rfl | h
  · exact NyushiMath.not_isLocalMin_of_strictMonoOn (a := x - 1) ⟨by linarith, h⟩
      (strictMonoOn_Iic.mono Set.Icc_subset_Iic_self) hm
  · exact not_isLocalMin_neg_three hm
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact NyushiMath.not_isLocalMin_of_strictAntiOn ⟨h, h'⟩ strictAntiOn_Icc hm
  · exact NyushiMath.not_isLocalMin_of_strictMonoOn (b := x + 1) ⟨h', by linarith⟩
      (strictMonoOn_Ici.mono Set.Icc_subset_Ici_self) hm

/-- 極大値：f(-3) = 5 log 10 - 9。 -/
theorem f_neg_three : f (-3) = 5 * log 10 - 9 := by
  norm_num [f]
  ring

/-- 極大値は正：e < 3 より log 3 > 1 だから，5 log 10 > 5 log 9 = 10 log 3 > 10 > 9。 -/
theorem localMax_pos : 0 < 5 * log 10 - 9 := by
  have h3 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    linarith [exp_one_lt_d9]
  have h9 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
    norm_num
  have h10 : log 9 < log 10 := log_lt_log (by norm_num) (by norm_num)
  linarith

/-- 極小値：f(-1/3) = 5 log(10/9) - 1。 -/
theorem f_neg_one_third : f (-1 / 3) = 5 * log (10 / 9) - 1 := by
  norm_num [f]
  ring

/-- 極小値は負：log(10/9) ≤ 10/9 - 1 = 1/9 < 1/5。 -/
theorem localMin_neg : 5 * log (10 / 9) - 1 < 0 := by
  have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  linarith

/-- f'' の符号：x < -1 または x > 1 なら f''(x) < 0（(x - 1)(x + 1) > 0）。 -/
theorem deriv2_f_neg {x : ℝ} (hx : 0 < (x - 1) * (x + 1)) : deriv^[2] f x < 0 := by
  rw [deriv2_f]
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos (sq_add_one_pos x) 2)

/-- f'' の符号：-1 < x < 1 なら f''(x) > 0（(x - 1)(x + 1) < 0）。 -/
theorem deriv2_f_pos {x : ℝ} (hx : (x - 1) * (x + 1) < 0) : 0 < deriv^[2] f x := by
  rw [deriv2_f]
  exact div_pos (by linarith) (pow_pos (sq_add_one_pos x) 2)

/-- x < -1 で上に凸。 -/
theorem strictConcaveOn_Iio : StrictConcaveOn ℝ (Set.Iio (-1)) f :=
  strictConcaveOn_of_deriv2_neg' (convex_Iio _) continuous_f.continuousOn fun x hx ↦
    deriv2_f_neg (mul_pos_of_neg_of_neg (by linarith [Set.mem_Iio.1 hx])
      (by linarith [Set.mem_Iio.1 hx]))

/-- -1 < x < 1 で下に凸。 -/
theorem strictConvexOn_Ioo : StrictConvexOn ℝ (Set.Ioo (-1) 1) f :=
  strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) continuous_f.continuousOn fun x hx ↦
    deriv2_f_pos (mul_neg_of_neg_of_pos (by linarith [hx.2]) (by linarith [hx.1]))

/-- x > 1 で上に凸。 -/
theorem strictConcaveOn_Ioi : StrictConcaveOn ℝ (Set.Ioi 1) f :=
  strictConcaveOn_of_deriv2_neg' (convex_Ioi _) continuous_f.continuousOn fun x hx ↦
    deriv2_f_neg (mul_pos (by linarith [Set.mem_Ioi.1 hx]) (by linarith [Set.mem_Ioi.1 hx]))

/-- f(-1) = 5 log 2 - 3。 -/
theorem f_neg_one : f (-1) = 5 * log 2 - 3 := by
  norm_num [f]
  ring

/-- f(1) = 5 log 2 + 3。 -/
theorem f_one : f 1 = 5 * log 2 + 3 := by
  norm_num [f]

/-- 変曲点は (-1, 5 log 2 - 3)，(1, 5 log 2 + 3)：x = ±1 の左右で凹凸が入れ替わり，それ以外の点では
そのまわりで凹凸が一定。 -/
theorem inflection_set :
    {Q | IsInflectionPoint f Q} = {(-1, 5 * log 2 - 3), (1, 5 * log 2 + 3)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hQ
    have hb : b = f a := hQ.1
    suffices ha : a = -1 ∨ a = 1 by
      rcases ha with rfl | rfl
      · exact Or.inl ⟨rfl, hb.trans f_neg_one⟩
      · exact Or.inr ⟨rfl, hb.trans f_one⟩
    by_contra ha
    push Not at ha
    rcases lt_or_gt_of_ne ha.1 with h | h
    · exact NyushiMath.not_concavity_change_of_strictConcaveOn (u := a - 1) (by linarith) h
        (strictConcaveOn_Iio.subset Set.Ioo_subset_Iio_self (convex_Ioo _ _)) hQ.2
    rcases lt_or_gt_of_ne ha.2 with h' | h'
    · exact NyushiMath.not_concavity_change_of_strictConvexOn h h' strictConvexOn_Ioo hQ.2
    · exact NyushiMath.not_concavity_change_of_strictConcaveOn (v := a + 1) h' (by linarith)
        (strictConcaveOn_Ioi.subset Set.Ioo_subset_Ioi_self (convex_Ioo _ _)) hQ.2
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨f_neg_one.symm, 1, one_pos, Or.inr ⟨?_, ?_⟩⟩
      · exact strictConcaveOn_Iio.subset Set.Ioo_subset_Iio_self (convex_Ioo _ _)
      · exact strictConvexOn_Ioo.subset (Set.Ioo_subset_Ioo le_rfl (by norm_num))
          (convex_Ioo _ _)
    · refine ⟨f_one.symm, 1, one_pos, Or.inl ⟨?_, ?_⟩⟩
      · exact strictConvexOn_Ioo.subset (Set.Ioo_subset_Ioo (by norm_num) le_rfl)
          (convex_Ioo _ _)
      · exact strictConcaveOn_Ioi.subset Set.Ioo_subset_Ioi_self (convex_Ioo _ _)

/-- A は変曲点 (-1, 5 log 2 - 3)：変曲点のうち x 座標が負なのはこれだけ。 -/
theorem isA_iff (A : ℝ × ℝ) : IsA A ↔ A = (-1, 5 * log 2 - 3) := by
  have hmem : ∀ Q, IsInflectionPoint f Q ↔ Q ∈ ({(-1, 5 * log 2 - 3), (1, 5 * log 2 + 3)} :
      Set (ℝ × ℝ)) := fun Q ↦ by
    rw [← inflection_set]
    rfl
  constructor
  · rintro ⟨hA, hneg⟩
    rcases (hmem A).1 hA with h | h
    · exact h
    · rw [h] at hneg
      norm_num at hneg
  · rintro rfl
    exact ⟨(hmem _).2 (Or.inl rfl), by norm_num⟩

/-- f(0) = 5 log 1 + 0 = 0。 -/
theorem f_zero : f 0 = 0 := by
  simp [f]

/-- x → ∞ で f(x) → ∞：log(x² + 1) ≥ 0 より f(x) ≥ 3x。 -/
theorem tendsto_f_atTop : Tendsto f atTop atTop := by
  refine tendsto_atTop_mono (fun x ↦ ?_) (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  have := log_nonneg (by nlinarith : (1 : ℝ) ≤ x ^ 2 + 1)
  simp only [f, id]
  linarith

/-- x → -∞ で f(x) → -∞：x ≤ 0 で x² + 1 ≤ (1 - x)² だから log(x² + 1) ≤ 2 log(1 - x) で，
log(1 - x) は 1 - x に比べて小さい（十分小さい x で log(1 - x) ≤ (1 - x)/20）ので，
f(x) ≤ (1 - x)/2 + 3x = 1/2 + 5x/2。 -/
theorem tendsto_f_atBot : Tendsto f atBot atBot := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 - x) atBot atTop :=
    (tendsto_atTop_add_const_left atBot 1 tendsto_neg_atBot_atTop).congr fun x ↦ by ring
  have h2 := (isLittleO_log_id_atTop.comp_tendsto h1).bound (by norm_num : (0 : ℝ) < 1 / 20)
  have h3 : Tendsto (fun x : ℝ ↦ 1 / 2 + 5 / 2 * x) atBot atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot (by norm_num))
  refine tendsto_atBot_mono' atBot ?_ h3
  filter_upwards [h2, eventually_le_atBot 0] with x hx hx0
  simp only [Function.comp_apply, Real.norm_eq_abs, id] at hx
  have hlog : log (x ^ 2 + 1) ≤ 2 * log (1 - x) := by
    rw [show 2 * log (1 - x) = log ((1 - x) ^ 2) by rw [log_pow]; norm_num]
    exact log_le_log (sq_add_one_pos x) (by nlinarith)
  have habs : |1 - x| = 1 - x := abs_of_nonneg (by linarith)
  rw [habs] at hx
  have := le_abs_self (log (1 - x))
  simp only [f]
  nlinarith

/-- C の変曲点のうち x 座標が負であるもの A がただ1つ存在する。 -/
theorem existsUnique_isA : ∃! A, IsA A :=
  ⟨_, (isA_iff _).2 rfl, fun A hA ↦ (isA_iff A).1 hA⟩

/-- (1) f は x < -3 と x > -1/3 で増加し，-3 < x < -1/3 で減少する。極大となるのは x = -3 だけで
極大値は 5 log 10 - 9 > 0，極小となるのは x = -1/3 だけで極小値は 5 log(10/9) - 1 < 0。
C は x < -1 と x > 1 で上に凸，-1 < x < 1 で下に凸で，変曲点は (-1, 5 log 2 - 3)，
(1, 5 log 2 + 3) の 2 点。C は原点を通り，x → -∞ で f(x) → -∞，x → ∞ で f(x) → ∞。 -/
theorem part1 :
    StrictMonoOn f (Set.Iio (-3)) ∧ StrictAntiOn f (Set.Ioo (-3) (-1 / 3)) ∧
      StrictMonoOn f (Set.Ioi (-1 / 3)) ∧
      {x | IsLocalMax f x} = {-3} ∧ f (-3) = 5 * log 10 - 9 ∧ 0 < 5 * log 10 - 9 ∧
      {x | IsLocalMin f x} = {-1 / 3} ∧ f (-1 / 3) = 5 * log (10 / 9) - 1 ∧
      5 * log (10 / 9) - 1 < 0 ∧
      StrictConcaveOn ℝ (Set.Iio (-1)) f ∧ StrictConvexOn ℝ (Set.Ioo (-1) 1) f ∧
      StrictConcaveOn ℝ (Set.Ioi 1) f ∧
      {Q | IsInflectionPoint f Q} = {(-1, 5 * log 2 - 3), (1, 5 * log 2 + 3)} ∧
      f 0 = 0 ∧ Tendsto f atBot atBot ∧ Tendsto f atTop atTop :=
  ⟨strictMonoOn_Iic.mono Set.Iio_subset_Iic_self, strictAntiOn_Icc.mono Set.Ioo_subset_Icc_self,
    strictMonoOn_Ici.mono Set.Ioi_subset_Ici_self, localMax_set, f_neg_three, localMax_pos,
    localMin_set, f_neg_one_third, localMin_neg, strictConcaveOn_Iio, strictConvexOn_Ioo,
    strictConcaveOn_Ioi, inflection_set, f_zero, tendsto_f_atBot, tendsto_f_atTop⟩

/-- (2) ℓ の方程式は y = -2x + 5 log 2 - 5。 -/
theorem part2 (A : ℝ × ℝ) (hA : IsA A) :
    tangent A.1 = {X | X.2 = -2 * X.1 + 5 * log 2 - 5} := by
  -- (1) より A = (-1, 5 log 2 - 3)，f'(-1) = -2
  rw [(isA_iff A).1 hA]
  ext X
  simp only [tangent, deriv_f, f_neg_one, Set.mem_ofPred_eq]
  norm_num
  constructor <;> intro h <;> linarith

/-- C と ℓ の差 f(x) - (-2x + 5 log 2 - 5) の微分：f'(x) + 2 = 5(x + 1)²/(x² + 1)。 -/
theorem hasDerivAt_sub_ell (x : ℝ) :
    HasDerivAt (fun y ↦ f y - (-2 * y + 5 * log 2 - 5)) (5 * (x + 1) ^ 2 / (x ^ 2 + 1)) x := by
  have hx := (sq_add_one_pos x).ne'
  have h := (hasDerivAt_f x).sub
    ((((hasDerivAt_id' x).const_mul (-2)).add_const (5 * log 2)).sub_const 5)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- C と ℓ の差は x ≥ -1 で増加（x > -1 で微分係数 5(x + 1)²/(x² + 1) > 0）。 -/
theorem strictMonoOn_sub_ell_Ici :
    StrictMonoOn (fun y ↦ f y - (-2 * y + 5 * log 2 - 5)) (Set.Ici (-1)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_sub_ell x).continuousAt).continuousOn
    fun x hx ↦ by
      rw [interior_Ici] at hx
      rw [(hasDerivAt_sub_ell x).deriv]
      have : 0 < x + 1 := by linarith [Set.mem_Ioi.1 hx]
      positivity

/-- C と ℓ の差は x ≤ -1 で増加（x < -1 で微分係数 5(x + 1)²/(x² + 1) > 0）。 -/
theorem strictMonoOn_sub_ell_Iic :
    StrictMonoOn (fun y ↦ f y - (-2 * y + 5 * log 2 - 5)) (Set.Iic (-1)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _)
    (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_sub_ell x).continuousAt).continuousOn
    fun x hx ↦ by
      rw [interior_Iic] at hx
      rw [(hasDerivAt_sub_ell x).deriv]
      have : x + 1 ≠ 0 := by linarith [Set.mem_Iio.1 hx]
      positivity

/-- C と ℓ は x = -1 で接する：f(-1) = -2·(-1) + 5 log 2 - 5。 -/
theorem f_neg_one_eq_ell : f (-1) = -2 * -1 + 5 * log 2 - 5 := by
  rw [f_neg_one]
  ring

/-- x ≥ -1 では C は ℓ の上側にある：f(x) ≥ -2x + 5 log 2 - 5。 -/
theorem ell_le_f {x : ℝ} (hx : -1 ≤ x) : -2 * x + 5 * log 2 - 5 ≤ f x := by
  have h := strictMonoOn_sub_ell_Ici.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [f_neg_one_eq_ell, sub_self] at h
  linarith

/-- x > -1 では C は ℓ より上にある：f(x) > -2x + 5 log 2 - 5。 -/
theorem ell_lt_f {x : ℝ} (hx : -1 < x) : -2 * x + 5 * log 2 - 5 < f x := by
  have h := strictMonoOn_sub_ell_Ici (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
  simp only [f_neg_one_eq_ell, sub_self] at h
  linarith

/-- x < -1 では C は ℓ より下にある：f(x) < -2x + 5 log 2 - 5。 -/
theorem f_lt_ell {x : ℝ} (hx : x < -1) : f x < -2 * x + 5 * log 2 - 5 := by
  have h := strictMonoOn_sub_ell_Iic (Set.mem_Iic.2 hx.le) (Set.mem_Iic.2 le_rfl) hx
  simp only [f_neg_one_eq_ell, sub_self] at h
  linarith

/-- C，ℓ，y 軸の和集合の点：C 上，ℓ 上，または y 軸上。 -/
theorem mem_boundary_iff (q : ℝ × ℝ) :
    q ∈ curve ∪ ell ∪ yAxis ↔ q.2 = f q.1 ∨ q.2 = -2 * q.1 + 5 * log 2 - 5 ∨ q.1 = 0 := by
  simp only [curve, ell, yAxis, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- x > 0 で C と ℓ の間（ℓ の上，C の下）にある点からは，ℓ に平行な方向 (1, -2) に進めば C，ℓ，
y 軸と交わらずに遠くへ行ける（C と ℓ の差は x ≥ -1 で増加するから）。 -/
theorem not_isBounded_of_right {x y : ℝ} (hx : 0 < x) (h₁ : -2 * x + 5 * log 2 - 5 < y)
    (h₂ : y < f x) :
    ¬ Bornology.IsBounded (connectedComponentIn (curve ∪ ell ∪ yAxis)ᶜ (x, y)) := by
  refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, -2)) (by simp)
    fun t ht hq ↦ ?_
  have hm := strictMonoOn_sub_ell_Ici.monotoneOn (Set.mem_Ici.2 (by linarith))
    (Set.mem_Ici.2 (by linarith)) (by linarith : x ≤ x + t)
  rcases (mem_boundary_iff _).1 hq with h | h | h <;> simp only [mul_one] at h <;> linarith

/-- x < -1 で C と ℓ の間（C の上，ℓ の下）にある点からは，ℓ に平行な方向 (-1, 2) に進めば C，ℓ，
y 軸と交わらずに遠くへ行ける（C と ℓ の差は x ≤ -1 で増加するから）。 -/
theorem not_isBounded_of_left {x y : ℝ} (hx : x < -1) (h₁ : f x < y)
    (h₂ : y < -2 * x + 5 * log 2 - 5) :
    ¬ Bornology.IsBounded (connectedComponentIn (curve ∪ ell ∪ yAxis)ᶜ (x, y)) := by
  refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 2)) (by simp)
    fun t ht hq ↦ ?_
  have hm := strictMonoOn_sub_ell_Iic.monotoneOn (Set.mem_Iic.2 (by linarith))
    (Set.mem_Iic.2 hx.le) (by linarith : x + t * -1 ≤ x)
  rcases (mem_boundary_iff _).1 hq with h | h | h <;> simp only at h <;> linarith

/-- 囲まれた部分は -1 ≤ x ≤ 0，-2x + 5 log 2 - 5 ≤ y ≤ f(x) の表す図形（C と ℓ は x = -1 で接し，
x > -1 で C は ℓ の上側，x < -1 で下側にある）。 -/
theorem region_eq : region =
    {p | p.1 ∈ Set.Icc (-1) 0 ∧ p.2 ∈ Set.Icc (-2 * p.1 + 5 * log 2 - 5) (f p.1)} := by
  refine NyushiMath.closure_enclosed_eq_between (by fun_prop) continuous_f (by norm_num)
    (fun x hx ↦ ell_lt_f hx.1) ?_ ?_ ?_
  · -- -1 < x < 0 で C と ℓ の間の点は C，ℓ，y 軸のどれの上にもない
    rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩ hq
    rcases (mem_boundary_iff _).1 hq with h | h | h <;> simp only at h hx h₁ h₂
    · exact h₂.ne h
    · exact h₁.ne' h
    · exact hx.2.ne h
  · -- 境界を含めた部分のうち C，ℓ，y 軸の上にない点は，-1 < x < 0 で C と ℓ の間にある
    rintro ⟨x, y⟩ hx hy hq
    simp only at hx hy
    have hx0 : x ≠ 0 := fun h ↦ hq ((mem_boundary_iff _).2 (Or.inr (Or.inr h)))
    have hyf : y ≠ f x := fun h ↦ hq ((mem_boundary_iff _).2 (Or.inl h))
    have hyl : y ≠ -2 * x + 5 * log 2 - 5 :=
      fun h ↦ hq ((mem_boundary_iff _).2 (Or.inr (Or.inl h)))
    have hx1 : x ≠ -1 := by
      rintro rfl
      exact hyf (le_antisymm hy.2 (f_neg_one_eq_ell ▸ hy.1))
    exact ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hx1), lt_of_le_of_ne hx.2 hx0⟩,
      lt_of_le_of_ne hy.1 (Ne.symm hyl), lt_of_le_of_ne hy.2 hyf⟩
  · -- それ以外の点：C と ℓ の上なら上へ，下なら下へ，間なら ℓ に平行に遠くへ行ける
    rintro ⟨x, y⟩ hq hR
    have hx0 : x ≠ 0 := fun h ↦ hq ((mem_boundary_iff _).2 (Or.inr (Or.inr h)))
    have hyf : y ≠ f x := fun h ↦ hq ((mem_boundary_iff _).2 (Or.inl h))
    have hyl : y ≠ -2 * x + 5 * log 2 - 5 :=
      fun h ↦ hq ((mem_boundary_iff _).2 (Or.inr (Or.inl h)))
    by_cases hup : f x < y ∧ -2 * x + 5 * log 2 - 5 < y
    · refine NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq' hqx ↦ ?_
      simp only at hqx ⊢
      rcases (mem_boundary_iff q).1 hq' with h | h | h
      · rw [h, hqx]
        exact hup.1
      · rw [h, hqx]
        exact hup.2
      · exact absurd (hqx ▸ h) hx0
    by_cases hdown : y < f x ∧ y < -2 * x + 5 * log 2 - 5
    · refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq' hqx ↦ ?_
      simp only at hqx ⊢
      rcases (mem_boundary_iff q).1 hq' with h | h | h
      · rw [h, hqx]
        exact hdown.1
      · rw [h, hqx]
        exact hdown.2
      · exact absurd (hqx ▸ h) hx0
    rcases lt_trichotomy x (-1) with h | rfl | h
    · -- x < -1 では C が ℓ の下にあるので，f(x) < y < -2x + 5 log 2 - 5
      have := f_lt_ell h
      exact not_isBounded_of_left h
        (lt_of_le_of_ne (not_lt.1 fun h' ↦ hdown ⟨h', by linarith⟩) (Ne.symm hyf))
        (lt_of_le_of_ne (not_lt.1 fun h' ↦ hup ⟨by linarith, h'⟩) hyl)
    · -- x = -1 では C と ℓ が一致するので，上か下にある
      rw [f_neg_one_eq_ell] at hyf hup hdown
      rcases lt_or_gt_of_ne hyl with h' | h'
      · exact absurd ⟨h', h'⟩ hdown
      · exact absurd ⟨h', h'⟩ hup
    · -- x > -1 では C が ℓ の上にあるので，-2x + 5 log 2 - 5 < y < f(x)。-1 < x < 0 なら囲まれた部分
      have := ell_lt_f h
      have h₁ : -2 * x + 5 * log 2 - 5 < y :=
        lt_of_le_of_ne (not_lt.1 fun h' ↦ hdown ⟨by linarith, h'⟩) (Ne.symm hyl)
      have h₂ : y < f x := lt_of_le_of_ne (not_lt.1 fun h' ↦ hup ⟨h', by linarith⟩) hyf
      rcases lt_or_gt_of_ne hx0 with h₀ | h₀
      · exact absurd ⟨⟨h, h₀⟩, h₁, h₂⟩ hR
      · exact not_isBounded_of_right h₀ h₁ h₂

/-- 部分積分と ∫ 1/(1 + x²) dx = arctan x により，
∫_{-1}^0 log(x² + 1) dx = [x log(x² + 1)]_{-1}^0 - ∫_{-1}^0 2x²/(x² + 1) dx = log 2 - 2 + π/2。 -/
theorem integral_log_sq_add_one : ∫ x in (-1 : ℝ)..0, log (x ^ 2 + 1) = log 2 - 2 + π / 2 := by
  have hc : Continuous fun x : ℝ ↦ 2 * x / (x ^ 2 + 1) :=
    Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (sq_add_one_pos x).ne'
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 0)
    (fun x _ ↦ hasDerivAt_log_sq_add_one x) (fun x _ ↦ hasDerivAt_id' x)
    (hc.intervalIntegrable _ _) intervalIntegrable_const
  simp only [mul_one] at hparts
  have h2 : ∫ x in (-1 : ℝ)..0, 2 * x / (x ^ 2 + 1) * x = 2 - π / 2 := by
    have : (fun x : ℝ ↦ 2 * x / (x ^ 2 + 1) * x) = fun x ↦ 2 - 2 * (1 / (1 + x ^ 2)) := by
      funext x
      have h₁ := (sq_add_one_pos x).ne'
      have h₂ : 1 + x ^ 2 ≠ 0 := by rw [add_comm]; exact h₁
      field_simp
      ring
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const
      (((continuous_const.div (by fun_prop) fun x ↦ by positivity).intervalIntegrable _ _).const_mul
        2),
      intervalIntegral.integral_const_mul, integral_one_div_one_add_sq]
    simp [arctan_neg, arctan_one]
    ring
  rw [hparts, h2]
  norm_num
  ring

/-- 面積の積分：∫_{-1}^0 {f(x) - (-2x + 5 log 2 - 5)} dx = 5∫_{-1}^0 {log(x² + 1) + x + 1 - log 2} dx
= 5(log 2 - 2 + π/2) + 5[x²/2 + (1 - log 2)x]_{-1}^0 = 5(π - 3)/2。 -/
theorem integral_sub_ell :
    ∫ x in (-1 : ℝ)..0, (f x - (-2 * x + 5 * log 2 - 5)) = 5 / 2 * (π - 3) := by
  have : (fun x ↦ f x - (-2 * x + 5 * log 2 - 5)) =
      fun x ↦ 5 * log (x ^ 2 + 1) + (5 * x + (5 - 5 * log 2)) := by
    funext x
    simp only [f]
    ring
  have hc : Continuous fun x : ℝ ↦ log (x ^ 2 + 1) :=
    Continuous.log (by fun_prop) fun x ↦ (sq_add_one_pos x).ne'
  rw [this, intervalIntegral.integral_add ((hc.intervalIntegrable _ _).const_mul 5)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_log_sq_add_one, intervalIntegral.integral_add
    ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul 5) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num
  ring

/-- (3) C，ℓ および y 軸で囲まれた部分の面積は 5(π - 3)/2。 -/
theorem part3 : area = 5 / 2 * (π - 3) := by
  rw [area, region_eq, NyushiMath.area_between (by fun_prop) continuous_f.measurable (by norm_num)
    (Continuous.integrableOn_Icc (by fun_prop)) continuous_f.integrableOn_Icc
    (fun x hx ↦ ell_le_f hx.1), integral_sub_ell]

end NyushiMath.YNU.Y2026.Science.Problem05
