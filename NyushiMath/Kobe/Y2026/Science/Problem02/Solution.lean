module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 神戸大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Science.Problem02

open Real MeasureTheory

/-- 関数 f(x) = sin(log x) cos(log x)（1 ≤ x ≤ e^π で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := sin (log x) * cos (log x)

/-- y = f(x) のグラフ（1 ≤ x ≤ e^π の範囲）。 -/
def graph : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 1 (exp π) ∧ p.2 = f p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- y = f(x) のグラフと x 軸で囲まれた部分：グラフ上にも x 軸上にもない点のうち，グラフと
x 軸を横切らずに行ける範囲（グラフと x 軸の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ graph ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (graph ∪ xAxis)ᶜ p)}

/-! ### (1) グラフの概形 -/

/-- exp a < x < exp b のとき a < log x < b。 -/
theorem log_mem_Ioo {a b x : ℝ} (hx : x ∈ Set.Ioo (exp a) (exp b)) : log x ∈ Set.Ioo a b := by
  have hx₀ : 0 < x := (exp_pos a).trans hx.1
  exact ⟨(lt_log_iff_exp_lt hx₀).2 hx.1, (log_lt_iff_lt_exp hx₀).2 hx.2⟩

/-- 1 ≤ x ≤ e^π のとき 0 ≤ log x ≤ π。 -/
theorem log_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 1 (exp π)) : log x ∈ Set.Icc 0 π := by
  have hx₀ : 0 < x := one_pos.trans_le hx.1
  exact ⟨log_nonneg hx.1, (log_le_iff_le_exp hx₀).2 hx.2⟩

/-- f(e^t) = sin t cos t。 -/
theorem f_exp (t : ℝ) : f (exp t) = sin t * cos t := by
  rw [f, log_exp]

/-- f'(x) = (1/x)(cos²(log x) - sin²(log x)) = cos(2 log x)/x（x > 0）。 -/
theorem hasDerivAt_f {x : ℝ} (hx : 0 < x) : HasDerivAt f (cos (2 * log x) / x) x := by
  have hl := hasDerivAt_log hx.ne'
  refine (show HasDerivAt (fun x ↦ sin (log x) * cos (log x)) _ x from
    hl.sin.mul hl.cos).congr_deriv ?_
  rw [cos_two_mul']
  field_simp
  ring

/-- f は x > 0 で連続。 -/
theorem continuousOn_f : ContinuousOn f (Set.Ioi 0) := fun _ hx ↦
  (hasDerivAt_f hx).continuousAt.continuousWithinAt

/-- 区間 [e^a, e^b]（e^a > 0）で f は連続。 -/
theorem continuousOn_f_Icc (a b : ℝ) : ContinuousOn f (Set.Icc (exp a) (exp b)) :=
  continuousOn_f.mono fun _ hx ↦ (exp_pos a).trans_le hx.1

/-- 1 < x < e^{π/4} で f'(x) > 0 だから，f は 1 ≤ x ≤ e^{π/4} で増加する。 -/
theorem strictMonoOn_f_left : StrictMonoOn f (Set.Icc 1 (exp (π / 4))) := by
  rw [← exp_zero]
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_f_Icc _ _)
  intro x hx
  rw [interior_Icc] at hx
  have hx₀ : 0 < x := (exp_pos 0).trans hx.1
  obtain ⟨ht₁, ht₂⟩ := log_mem_Ioo hx
  rw [(hasDerivAt_f hx₀).deriv]
  exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩) hx₀

/-- e^{π/4} < x < e^{3π/4} で f'(x) < 0 だから，f は e^{π/4} ≤ x ≤ e^{3π/4} で減少する。 -/
theorem strictAntiOn_f : StrictAntiOn f (Set.Icc (exp (π / 4)) (exp (3 * π / 4))) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_f_Icc _ _)
  intro x hx
  rw [interior_Icc] at hx
  have hx₀ : 0 < x := (exp_pos _).trans hx.1
  obtain ⟨ht₁, ht₂⟩ := log_mem_Ioo hx
  rw [(hasDerivAt_f hx₀).deriv]
  exact div_neg_of_neg_of_pos
    (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)) hx₀

/-- e^{3π/4} < x < e^π で f'(x) > 0 だから，f は e^{3π/4} ≤ x ≤ e^π で増加する。 -/
theorem strictMonoOn_f_right : StrictMonoOn f (Set.Icc (exp (3 * π / 4)) (exp π)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_f_Icc _ _)
  intro x hx
  rw [interior_Icc] at hx
  have hx₀ : 0 < x := (exp_pos _).trans hx.1
  obtain ⟨ht₁, ht₂⟩ := log_mem_Ioo hx
  rw [(hasDerivAt_f hx₀).deriv]
  -- 3π/2 < 2 log x < 2π だから cos(2 log x) = cos(2 log x - 2π) > 0
  refine div_pos ?_ hx₀
  rw [← cos_sub_two_pi]
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩

/-- f(e^{π/4}) = sin(π/4) cos(π/4) = 1/2。 -/
theorem f_exp_pi_div_four : f (exp (π / 4)) = 1 / 2 := by
  rw [f_exp, sin_pi_div_four, cos_pi_div_four, div_mul_div_comm, mul_self_sqrt zero_le_two]
  norm_num

/-- f(e^{3π/4}) = sin(3π/4) cos(3π/4) = -1/2。 -/
theorem f_exp_three_pi_div_four : f (exp (3 * π / 4)) = -1 / 2 := by
  have h : 3 * π / 4 = π - π / 4 := by ring
  rw [f_exp, h, sin_pi_sub, cos_pi_sub, sin_pi_div_four, cos_pi_div_four, mul_neg,
    div_mul_div_comm, mul_self_sqrt zero_le_two]
  norm_num

/-- f は x = e^{π/4} で極大（1 ≤ x ≤ e^{π/4} で増加，e^{π/4} ≤ x ≤ e^{3π/4} で減少）。 -/
theorem isLocalMax_f : IsLocalMax f (exp (π / 4)) := by
  have h₁ : (1 : ℝ) < exp (π / 4) := one_lt_exp_iff.2 (by linarith [pi_pos])
  have h₂ : exp (π / 4) < exp (3 * π / 4) := exp_lt_exp.2 (by linarith [pi_pos])
  filter_upwards [Ioo_mem_nhds h₁ h₂] with y hy
  rcases le_total y (exp (π / 4)) with h | h
  · exact strictMonoOn_f_left.monotoneOn ⟨hy.1.le, h⟩ ⟨h₁.le, le_rfl⟩ h
  · exact strictAntiOn_f.antitoneOn ⟨le_rfl, h₂.le⟩ ⟨h, hy.2.le⟩ h

/-- f は x = e^{3π/4} で極小（e^{π/4} ≤ x ≤ e^{3π/4} で減少，e^{3π/4} ≤ x ≤ e^π で増加）。 -/
theorem isLocalMin_f : IsLocalMin f (exp (3 * π / 4)) := by
  have h₁ : exp (π / 4) < exp (3 * π / 4) := exp_lt_exp.2 (by linarith [pi_pos])
  have h₂ : exp (3 * π / 4) < exp π := exp_lt_exp.2 (by linarith [pi_pos])
  filter_upwards [Ioo_mem_nhds h₁ h₂] with y hy
  rcases le_total y (exp (3 * π / 4)) with h | h
  · exact strictAntiOn_f.antitoneOn ⟨hy.1.le, h⟩ ⟨h₁.le, le_rfl⟩ h
  · exact strictMonoOn_f_right.monotoneOn ⟨le_rfl, h₂.le⟩ ⟨h, hy.2.le⟩ h

/-- f(x) = 0 となるのは，sin(log x) = 0 または cos(log x) = 0，すなわち log x = 0，π，π/2
（0 ≤ log x ≤ π）のとき：x = 1，e^π，e^{π/2}。 -/
theorem f_eq_zero_iff {x : ℝ} (hx : x ∈ Set.Icc 1 (exp π)) :
    f x = 0 ↔ x = 1 ∨ x = exp (π / 2) ∨ x = exp π := by
  have hx₀ : 0 < x := one_pos.trans_le hx.1
  have ht := log_mem_Icc hx
  rw [show f x = sin (log x) * cos (log x) from rfl]
  constructor
  · intro h
    rw [← exp_log hx₀]
    rcases mul_eq_zero.1 h with h | h
    · -- sin(log x) = 0 で 0 ≤ log x ≤ π なら log x = 0 または π
      rcases ht.1.eq_or_lt with h₀ | h₀
      · left
        rw [← h₀, exp_zero]
      rcases ht.2.lt_or_eq with h₁ | h₁
      · exact absurd h (sin_pos_of_pos_of_lt_pi h₀ h₁).ne'
      · right; right
        rw [h₁]
    · -- cos(log x) = 0 = cos(π/2) で 0 ≤ log x ≤ π なら log x = π/2
      right; left
      rw [injOn_cos ht ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (h.trans cos_pi_div_two.symm)]
  · rintro (h | h | h)
    · rw [h, log_one, sin_zero, zero_mul]
    · rw [h, log_exp, cos_pi_div_two, mul_zero]
    · rw [h, log_exp, sin_pi, zero_mul]

/-- (1) f(x) = 0 となるのは x = 1，e^{π/2}，e^π のときだけで，f は 1 ≤ x ≤ e^{π/4} で増加，
e^{π/4} ≤ x ≤ e^{3π/4} で減少，e^{3π/4} ≤ x ≤ e^π で増加し，x = e^{π/4} で極大値 1/2，
x = e^{3π/4} で極小値 -1/2 をとる。 -/
theorem part1 :
    {x ∈ Set.Icc 1 (exp π) | f x = 0} = {1, exp (π / 2), exp π} ∧
      StrictMonoOn f (Set.Icc 1 (exp (π / 4))) ∧
      StrictAntiOn f (Set.Icc (exp (π / 4)) (exp (3 * π / 4))) ∧
      StrictMonoOn f (Set.Icc (exp (3 * π / 4)) (exp π)) ∧
      IsLocalMax f (exp (π / 4)) ∧ f (exp (π / 4)) = 1 / 2 ∧
      IsLocalMin f (exp (3 * π / 4)) ∧ f (exp (3 * π / 4)) = -1 / 2 := by
  refine ⟨?_, strictMonoOn_f_left, strictAntiOn_f, strictMonoOn_f_right, isLocalMax_f,
    f_exp_pi_div_four, isLocalMin_f, f_exp_three_pi_div_four⟩
  have h₁ : (1 : ℝ) ≤ exp (π / 2) := one_le_exp (by linarith [pi_pos])
  have h₂ : exp (π / 2) ≤ exp π := exp_le_exp.2 (by linarith [pi_pos])
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact (f_eq_zero_iff hx).1 h
  · intro h
    have hx : x ∈ Set.Icc 1 (exp π) := by
      rcases h with rfl | rfl | rfl
      · exact ⟨le_rfl, h₁.trans h₂⟩
      · exact ⟨h₁, h₂⟩
      · exact ⟨h₁.trans h₂, le_rfl⟩
    exact ⟨hx, (f_eq_zero_iff hx).2 h⟩

/-! ### (2) 面積 -/

/-- 1 ≤ x ≤ e^{π/2} では 0 ≤ log x ≤ π/2 だから f(x) = sin(log x) cos(log x) ≥ 0。 -/
theorem f_nonneg {x : ℝ} (hx : x ∈ Set.Icc 1 (exp (π / 2))) : 0 ≤ f x := by
  have hx₀ : 0 < x := one_pos.trans_le hx.1
  have h₁ : 0 ≤ log x := log_nonneg hx.1
  have h₂ : log x ≤ π / 2 := (log_le_iff_le_exp hx₀).2 hx.2
  exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi h₁ (by linarith [pi_pos]))
    (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h₂⟩)

/-- e^{π/2} ≤ x ≤ e^π では π/2 ≤ log x ≤ π だから f(x) = sin(log x) cos(log x) ≤ 0。 -/
theorem f_nonpos {x : ℝ} (hx : x ∈ Set.Icc (exp (π / 2)) (exp π)) : f x ≤ 0 := by
  have hx₀ : 0 < x := (exp_pos _).trans_le hx.1
  have h₁ : π / 2 ≤ log x := (le_log_iff_exp_le hx₀).2 hx.1
  have h₂ : log x ≤ π := (log_le_iff_le_exp hx₀).2 hx.2
  exact mul_nonpos_of_nonneg_of_nonpos (sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) h₂)
    (cos_nonpos_of_pi_div_two_le_of_le h₁ (by linarith [pi_pos]))

/-- 1 < x < e^{π/2} では 0 < log x < π/2 だから f(x) > 0。 -/
theorem f_pos {x : ℝ} (hx : x ∈ Set.Ioo 1 (exp (π / 2))) : 0 < f x := by
  rw [← exp_zero] at hx
  obtain ⟨h₁, h₂⟩ := log_mem_Ioo hx
  exact mul_pos (sin_pos_of_pos_of_lt_pi h₁ (by linarith [pi_pos]))
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₂⟩)

/-- e^{π/2} < x < e^π では π/2 < log x < π だから f(x) < 0。 -/
theorem f_neg {x : ℝ} (hx : x ∈ Set.Ioo (exp (π / 2)) (exp π)) : f x < 0 := by
  obtain ⟨h₁, h₂⟩ := log_mem_Ioo hx
  exact mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h₂)
    (cos_neg_of_pi_div_two_lt_of_lt h₁ (by linarith [pi_pos]))

/-- f(1) = 0。 -/
theorem f_one : f 1 = 0 := by
  rw [f, log_one, sin_zero, zero_mul]

/-- f(e^{π/2}) = 0。 -/
theorem f_exp_pi_div_two : f (exp (π / 2)) = 0 := by
  rw [f_exp, cos_pi_div_two, mul_zero]

/-- f(e^π) = 0。 -/
theorem f_exp_pi : f (exp π) = 0 := by
  rw [f_exp, sin_pi, zero_mul]

/-- x ↦ f(max(x, 1))（x ≥ 1 で f に一致する）は連続。 -/
theorem continuous_f_max : Continuous fun x ↦ f (max x 1) :=
  continuousOn_f.comp_continuous (continuous_id.max continuous_const)
    fun x ↦ one_pos.trans_le (le_max_right x 1)

/-- x ≥ 1 なら f(max(x, 1)) = f(x)。 -/
theorem f_max {x : ℝ} (hx : 1 ≤ x) : f (max x 1) = f x := by
  rw [max_eq_left hx]

/-- 1 < x < e^{π/2} で x 軸と y = f(x) に挟まれた部分の点を含む，グラフと x 軸の和集合の
補集合の連結成分は，その挟まれた部分。 -/
theorem connectedComponentIn_eq_upper {p : ℝ × ℝ}
    (hp : p ∈ regionBetween (fun _ ↦ 0) (fun x ↦ f (max x 1)) (Set.Ioo 1 (exp (π / 2)))) :
    connectedComponentIn (graph ∪ xAxis)ᶜ p =
      regionBetween (fun _ ↦ 0) (fun x ↦ f (max x 1)) (Set.Ioo 1 (exp (π / 2))) := by
  have h₂ : exp (π / 2) ≤ exp π := exp_le_exp.2 (by linarith [pi_pos])
  refine NyushiMath.connectedComponentIn_eq_regionBetween continuous_const continuous_f_max
    (fun x hx ↦ by simpa only [f_max hx.1.le] using f_pos hx) ?_ ?_ hp
  · rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩ hq
    dsimp only at hx h₁ h₂
    rw [f_max hx.1.le] at h₂
    rcases hq with ⟨-, h⟩ | h
    · exact h₂.ne h
    · exact h₁.ne' h
  · rintro ⟨x, y⟩ hx hy hq
    dsimp only at hx hy
    rw [f_max hx.1] at hy
    have hy₀ : y ≠ 0 := fun h ↦ hq (Or.inr h)
    have hyf : y ≠ f x := fun h ↦ hq (Or.inl ⟨⟨hx.1, hx.2.trans h₂⟩, h⟩)
    have hy₁ := lt_of_le_of_ne hy.1 (Ne.symm hy₀)
    refine ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hy₁, ?_⟩
    · rintro rfl
      linarith [hy.2, f_one]
    · rintro rfl
      linarith [hy.2, f_exp_pi_div_two]
    · change y < f (max x 1)
      rw [f_max hx.1]
      exact lt_of_le_of_ne hy.2 hyf

/-- e^{π/2} < x < e^π で y = f(x) と x 軸に挟まれた部分の点を含む，グラフと x 軸の和集合の
補集合の連結成分は，その挟まれた部分。 -/
theorem connectedComponentIn_eq_lower {p : ℝ × ℝ}
    (hp : p ∈ regionBetween (fun x ↦ f (max x 1)) (fun _ ↦ 0) (Set.Ioo (exp (π / 2)) (exp π))) :
    connectedComponentIn (graph ∪ xAxis)ᶜ p =
      regionBetween (fun x ↦ f (max x 1)) (fun _ ↦ 0) (Set.Ioo (exp (π / 2)) (exp π)) := by
  have h₁ : (1 : ℝ) ≤ exp (π / 2) := one_le_exp (by linarith [pi_pos])
  refine NyushiMath.connectedComponentIn_eq_regionBetween continuous_f_max continuous_const
    (fun x hx ↦ by simpa only [f_max (h₁.trans hx.1.le)] using f_neg hx) ?_ ?_ hp
  · rintro ⟨x, y⟩ ⟨hx, h₃, h₄⟩ hq
    dsimp only at hx h₃ h₄
    rw [f_max (h₁.trans hx.1.le)] at h₃
    rcases hq with ⟨-, h⟩ | h
    · exact h₃.ne' h
    · exact h₄.ne h
  · rintro ⟨x, y⟩ hx hy hq
    dsimp only at hx hy
    rw [f_max (h₁.trans hx.1)] at hy
    have hy₀ : y ≠ 0 := fun h ↦ hq (Or.inr h)
    have hyf : y ≠ f x := fun h ↦ hq (Or.inl ⟨⟨h₁.trans hx.1, hx.2⟩, h⟩)
    have hy₁ := lt_of_le_of_ne hy.2 hy₀
    refine ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, ?_, hy₁⟩
    · rintro rfl
      linarith [hy.1, f_exp_pi_div_two]
    · rintro rfl
      linarith [hy.1, f_exp_pi]
    · change f (max x 1) < y
      rw [f_max (h₁.trans hx.1)]
      exact lt_of_le_of_ne hy.1 (Ne.symm hyf)

/-- グラフと x 軸で囲まれた部分（境界を除く）は，1 < x < e^{π/2} で x 軸と y = f(x) に挟まれた
部分と，e^{π/2} < x < e^π で y = f(x) と x 軸に挟まれた部分。 -/
theorem enclosed_eq :
    {p | p ∉ graph ∪ xAxis ∧ Bornology.IsBounded (connectedComponentIn (graph ∪ xAxis)ᶜ p)} =
      regionBetween (fun _ ↦ 0) (fun x ↦ f (max x 1)) (Set.Ioo 1 (exp (π / 2))) ∪
        regionBetween (fun x ↦ f (max x 1)) (fun _ ↦ 0) (Set.Ioo (exp (π / 2)) (exp π)) := by
  have h₁ : (1 : ℝ) ≤ exp (π / 2) := one_le_exp (by linarith [pi_pos])
  have h₂ : exp (π / 2) ≤ exp π := exp_le_exp.2 (by linarith [pi_pos])
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hq, hb⟩
    have hy₀ : y ≠ 0 := fun h ↦ hq (Or.inr h)
    -- 1 ≤ x ≤ e^π の外なら，y > 0 のとき上へ，y < 0 のとき下へ遠くへ行ける
    by_cases hx : x ∈ Set.Icc 1 (exp π)
    swap
    · rcases hy₀.lt_or_gt with hy | hy
      · refine absurd hb (NyushiMath.not_isBounded_connectedComponentIn_of_below
          fun q hq' hqx ↦ ?_)
        rcases hq' with ⟨hq', -⟩ | hq'
        · rw [hqx] at hq'
          exact absurd hq' hx
        · dsimp only at hqx ⊢
          rw [hq']
          exact hy
      · refine absurd hb (NyushiMath.not_isBounded_connectedComponentIn_of_above
          fun q hq' hqx ↦ ?_)
        rcases hq' with ⟨hq', -⟩ | hq'
        · rw [hqx] at hq'
          exact absurd hq' hx
        · dsimp only at hqx ⊢
          rw [hq']
          exact hy
    have hyf : y ≠ f x := fun h ↦ hq (Or.inl ⟨hx, h⟩)
    -- y が 0 と f(x) の両方より上なら上へ，両方より下なら下へ遠くへ行ける
    rcases lt_or_ge (max 0 (f x)) y with hy | hy
    · refine absurd hb (NyushiMath.not_isBounded_connectedComponentIn_of_above
        fun q hq' hqx ↦ ?_)
      dsimp only at hqx ⊢
      rcases hq' with ⟨-, h⟩ | h
      · rw [h, hqx]
        exact (le_max_right 0 (f x)).trans_lt hy
      · rw [h]
        exact (le_max_left 0 (f x)).trans_lt hy
    rcases lt_or_ge y (min 0 (f x)) with hy' | hy'
    · refine absurd hb (NyushiMath.not_isBounded_connectedComponentIn_of_below
        fun q hq' hqx ↦ ?_)
      dsimp only at hqx ⊢
      rcases hq' with ⟨-, h⟩ | h
      · rw [h, hqx]
        exact hy'.trans_le (min_le_right 0 (f x))
      · rw [h]
        exact hy'.trans_le (min_le_left 0 (f x))
    -- y は 0 と f(x) の間にあるから，f(x) ≠ 0
    rcases le_total x (exp (π / 2)) with hxe | hxe
    · -- 1 ≤ x ≤ e^{π/2} では f(x) ≥ 0 だから 0 < y < f(x)
      have hf := f_nonneg ⟨hx.1, hxe⟩
      rw [max_eq_right hf] at hy
      rw [min_eq_left hf] at hy'
      have hy₁ := lt_of_le_of_ne hy' (Ne.symm hy₀)
      have hy₂ := lt_of_le_of_ne hy hyf
      left
      refine ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hxe ?_⟩, hy₁, ?_⟩
      · rintro rfl
        linarith [f_one]
      · rintro rfl
        linarith [f_exp_pi_div_two]
      · change y < f (max x 1)
        rw [f_max hx.1]
        exact hy₂
    · -- e^{π/2} ≤ x ≤ e^π では f(x) ≤ 0 だから f(x) < y < 0
      have hf := f_nonpos ⟨hxe, hx.2⟩
      rw [max_eq_left hf] at hy
      rw [min_eq_right hf] at hy'
      have hy₁ := lt_of_le_of_ne hy hy₀
      have hy₂ := lt_of_le_of_ne hy' (Ne.symm hyf)
      right
      refine ⟨⟨lt_of_le_of_ne hxe ?_, lt_of_le_of_ne hx.2 ?_⟩, ?_, hy₁⟩
      · rintro rfl
        linarith [f_exp_pi_div_two]
      · rintro rfl
        linarith [f_exp_pi]
      · change f (max x 1) < y
        rw [f_max hx.1]
        exact hy₂
  · rintro (hp | hp)
    · refine ⟨fun hq ↦ ?_, ?_⟩
      · rw [← connectedComponentIn_eq_upper hp] at hp
        exact connectedComponentIn_subset _ _ hp hq
      · rw [connectedComponentIn_eq_upper hp]
        exact NyushiMath.isBounded_regionBetween continuous_const continuous_f_max _ _
    · refine ⟨fun hq ↦ ?_, ?_⟩
      · rw [← connectedComponentIn_eq_lower hp] at hp
        exact connectedComponentIn_subset _ _ hp hq
      · rw [connectedComponentIn_eq_lower hp]
        exact NyushiMath.isBounded_regionBetween continuous_f_max continuous_const _ _

/-- グラフと x 軸で囲まれた部分（境界を含む）は，1 ≤ x ≤ e^{π/2}，0 ≤ y ≤ f(x) の部分と
e^{π/2} ≤ x ≤ e^π，f(x) ≤ y ≤ 0 の部分。 -/
theorem region_eq : region =
    {p | p.1 ∈ Set.Icc 1 (exp (π / 2)) ∧ p.2 ∈ Set.Icc 0 (f (max p.1 1))} ∪
      {p | p.1 ∈ Set.Icc (exp (π / 2)) (exp π) ∧ p.2 ∈ Set.Icc (f (max p.1 1)) 0} := by
  have h₁ : (1 : ℝ) < exp (π / 2) := one_lt_exp_iff.2 (by linarith [pi_pos])
  have h₂ : exp (π / 2) < exp π := exp_lt_exp.2 (by linarith [pi_pos])
  rw [region, enclosed_eq, closure_union,
    NyushiMath.closure_regionBetween continuous_const continuous_f_max h₁
      fun x hx ↦ by simpa only [f_max hx.1.le] using f_pos hx,
    NyushiMath.closure_regionBetween continuous_f_max continuous_const h₂
      fun x hx ↦ by simpa only [f_max (h₁.le.trans hx.1.le)] using f_neg hx]

/-- 囲まれた部分のうち y ≥ 0 である部分は，1 ≤ x ≤ e^{π/2}，0 ≤ y ≤ f(x) の部分と x 軸上の
線分の和集合に含まれる。 -/
theorem region_inter_subset : region ∩ {p | 0 ≤ p.2} ⊆
    {p | p.1 ∈ Set.Icc 1 (exp (π / 2)) ∧ p.2 ∈ Set.Icc 0 (f (max p.1 1))} ∪ xAxis := by
  have h₁ : (1 : ℝ) ≤ exp (π / 2) := one_le_exp (by linarith [pi_pos])
  rw [region_eq]
  rintro ⟨x, y⟩ ⟨hp | ⟨hx, hy⟩, hy₀⟩
  · exact Or.inl hp
  · -- e^{π/2} ≤ x ≤ e^π では f(x) ≤ 0 だから，y ≥ 0 なら y = 0
    right
    dsimp only at hx hy
    change 0 ≤ y at hy₀
    rw [f_max (h₁.trans hx.1)] at hy
    change y = 0
    linarith [hy.2, f_nonpos hx]

/-- 1 ≤ x ≤ e^{π/2}，0 ≤ y ≤ f(x) の部分は，囲まれた部分のうち y ≥ 0 である部分に含まれる。 -/
theorem subset_region_inter :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc 1 (exp (π / 2)) ∧ p.2 ∈ Set.Icc 0 (f (max p.1 1))} ⊆
      region ∩ {p | 0 ≤ p.2} := by
  rw [region_eq]
  exact fun p hp ↦ ⟨Or.inl hp, hp.2.1⟩

/-- x 軸の面積は 0 だから，求める面積は 1 ≤ x ≤ e^{π/2}，0 ≤ y ≤ f(x) の部分の面積
∫_1^{e^{π/2}} f(x) dx。 -/
theorem area_eq_integral :
    (volume (region ∩ {p | 0 ≤ p.2})).toReal = ∫ x in (1 : ℝ)..exp (π / 2), f x := by
  have h₁ : (1 : ℝ) ≤ exp (π / 2) := one_le_exp (by linarith [pi_pos])
  have hle : volume (region ∩ {p | 0 ≤ p.2}) ≤
      volume {p : ℝ × ℝ | p.1 ∈ Set.Icc 1 (exp (π / 2)) ∧ p.2 ∈ Set.Icc 0 (f (max p.1 1))} :=
    (measure_mono region_inter_subset).trans
      ((measure_union_le _ _).trans (by rw [xAxis, NyushiMath.volume_xAxis, add_zero]))
  rw [le_antisymm hle (measure_mono subset_region_inter),
    NyushiMath.area_between measurable_const continuous_f_max.measurable h₁
      (integrableOn_const (by simp)) continuous_f_max.integrableOn_Icc
      fun x hx ↦ by simpa only [f_max hx.1] using f_nonneg hx]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le h₁] at hx
  simp only [f_max hx.1, sub_zero]

/-- log x = t（x = e^t）と置換すると ∫_1^{e^{π/2}} f(x) dx = ∫_0^{π/2} (1/2) e^t sin 2t dt。 -/
theorem integral_f_eq :
    ∫ x in (1 : ℝ)..exp (π / 2), f x = ∫ t in (0 : ℝ)..π / 2, 1 / 2 * (exp t * sin (2 * t)) := by
  have h := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := π / 2) (f := exp)
    (f' := exp) (g := f) (fun t _ ↦ hasDerivAt_exp t) continuous_exp.continuousOn
    (continuousOn_f.mono fun _ ⟨t, _, ht⟩ ↦ ht ▸ exp_pos t)
  rw [exp_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Function.comp_apply, f_exp, sin_two_mul]
  ring

/-- 部分積分：∫_0^{π/2} e^t sin 2t dt = [e^t sin 2t]_0^{π/2} - ∫_0^{π/2} e^t · 2cos 2t dt
= -2∫_0^{π/2} e^t cos 2t dt。 -/
theorem integral_exp_mul_sin :
    ∫ t in (0 : ℝ)..π / 2, exp t * sin (2 * t) =
      -(2 * ∫ t in (0 : ℝ)..π / 2, exp t * cos (2 * t)) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π / 2)
    (u := fun t ↦ sin (2 * t)) (u' := fun t ↦ 2 * cos (2 * t)) (v := exp) (v' := exp)
    (fun t _ ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul 2).sin)
    (fun t _ ↦ hasDerivAt_exp t) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (continuous_exp.intervalIntegrable _ _)
  rw [show 2 * (π / 2) = π by ring, mul_zero, sin_pi, sin_zero, zero_mul, zero_mul,
    sub_zero, zero_sub] at h
  rw [← intervalIntegral.integral_const_mul]
  calc ∫ t in (0 : ℝ)..π / 2, exp t * sin (2 * t)
      = ∫ t in (0 : ℝ)..π / 2, sin (2 * t) * exp t :=
        intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    _ = -∫ t in (0 : ℝ)..π / 2, 2 * cos (2 * t) * exp t := h
    _ = -∫ t in (0 : ℝ)..π / 2, 2 * (exp t * cos (2 * t)) := by
        congr 1
        exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- 部分積分：∫_0^{π/2} e^t cos 2t dt = [e^t cos 2t]_0^{π/2} - ∫_0^{π/2} e^t · (-2sin 2t) dt
= -e^{π/2} - 1 + 2∫_0^{π/2} e^t sin 2t dt。 -/
theorem integral_exp_mul_cos :
    ∫ t in (0 : ℝ)..π / 2, exp t * cos (2 * t) =
      -exp (π / 2) - 1 + 2 * ∫ t in (0 : ℝ)..π / 2, exp t * sin (2 * t) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π / 2)
    (u := fun t ↦ cos (2 * t)) (u' := fun t ↦ -(2 * sin (2 * t))) (v := exp) (v' := exp)
    (fun t _ ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul 2).cos)
    (fun t _ ↦ hasDerivAt_exp t) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (continuous_exp.intervalIntegrable _ _)
  rw [show 2 * (π / 2) = π by ring, mul_zero, cos_pi, cos_zero, exp_zero] at h
  rw [← intervalIntegral.integral_const_mul]
  calc ∫ t in (0 : ℝ)..π / 2, exp t * cos (2 * t)
      = ∫ t in (0 : ℝ)..π / 2, cos (2 * t) * exp t :=
        intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    _ = -1 * exp (π / 2) - 1 * 1 - ∫ t in (0 : ℝ)..π / 2, -(2 * sin (2 * t)) * exp t := h
    _ = -exp (π / 2) - 1 + ∫ t in (0 : ℝ)..π / 2, 2 * (exp t * sin (2 * t)) := by
        rw [show (fun t ↦ -(2 * sin (2 * t)) * exp t) = fun t ↦ -(2 * (exp t * sin (2 * t))) by
          funext t; ring, intervalIntegral.integral_neg]
        ring

/-- (2) y = f(x) のグラフと x 軸で囲まれた部分のうち，y ≥ 0 である部分の面積は (e^{π/2} + 1)/5。 -/
theorem part2 : (volume (region ∩ {p | 0 ≤ p.2})).toReal = (exp (π / 2) + 1) / 5 := by
  -- I = ∫_0^{π/2} e^t sin 2t dt とおくと I = -2(-e^{π/2} - 1 + 2I) から I = 2(e^{π/2} + 1)/5
  rw [area_eq_integral, integral_f_eq, intervalIntegral.integral_const_mul]
  have hs := integral_exp_mul_sin
  rw [integral_exp_mul_cos] at hs
  linarith

namespace Alt.Antiderivative

/-- (e^t sin 2t)' = e^t sin 2t + 2e^t cos 2t，(e^t cos 2t)' = e^t cos 2t - 2e^t sin 2t を組み合わせると，
(e^t (sin 2t - 2cos 2t))' = 5e^t sin 2t。 -/
theorem hasDerivAt_primitive (t : ℝ) :
    HasDerivAt (fun t ↦ exp t * (sin (2 * t) - 2 * cos (2 * t))) (5 * (exp t * sin (2 * t))) t := by
  have h₂ : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h := (hasDerivAt_exp t).mul (h₂.sin.sub (h₂.cos.const_mul 2))
  convert h using 1
  simp only [Pi.sub_apply]
  ring

/-- ∫_0^{π/2} e^t sin 2t dt = [e^t (sin 2t - 2cos 2t)/5]_0^{π/2} = 2(e^{π/2} + 1)/5。 -/
theorem integral_exp_mul_sin :
    ∫ t in (0 : ℝ)..π / 2, exp t * sin (2 * t) = 2 * (exp (π / 2) + 1) / 5 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π / 2)
    (fun t _ ↦ hasDerivAt_primitive t) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, show 2 * (π / 2) = π by ring, mul_zero, sin_pi,
    cos_pi, sin_zero, cos_zero, exp_zero] at h
  linarith

/-- (2) 別解（原始関数）：y = f(x) のグラフと x 軸で囲まれた部分のうち，y ≥ 0 である部分の面積は
(e^{π/2} + 1)/5。 -/
theorem part2 : (volume (region ∩ {p | 0 ≤ p.2})).toReal = (exp (π / 2) + 1) / 5 := by
  rw [area_eq_integral, integral_f_eq, intervalIntegral.integral_const_mul, integral_exp_mul_sin]
  ring

end Alt.Antiderivative

namespace Alt.Complex

open _root_.Complex in
/-- e^t sin 2t は e^{(1+2i)t} の虚部。 -/
theorem exp_mul_sin_eq_im (t : ℝ) :
    Real.exp t * Real.sin (2 * t) = (cexp ((1 + 2 * I) * t)).im := by
  rw [exp_im]
  simp

open _root_.Complex in
/-- ∫_0^{π/2} e^{(1+2i)t} dt = (e^{(1+2i)π/2} - 1)/(1 + 2i) = -(e^{π/2} + 1)/(1 + 2i)。 -/
theorem integral_cexp :
    ∫ t in (0 : ℝ)..π / 2, cexp ((1 + 2 * I) * t) = -(Real.exp (π / 2) + 1) / (1 + 2 * I) := by
  have hc : (1 + 2 * I : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg _root_.Complex.re h
    norm_num at h'
  rw [integral_exp_mul_complex hc]
  congr 1
  have h : (1 + 2 * I) * ((π / 2 : ℝ) : ℂ) = (π / 2 : ℝ) + π * I := by
    push_cast
    ring
  rw [h, Complex.exp_add, exp_pi_mul_I, ← ofReal_exp]
  simp only [mul_zero, ofReal_zero, Complex.exp_zero, mul_neg_one]
  ring

open _root_.Complex in
/-- ∫_0^{π/2} e^t sin 2t dt は ∫_0^{π/2} e^{(1+2i)t} dt の虚部 Im(-(e^{π/2} + 1)/(1 + 2i))
= 2(e^{π/2} + 1)/5。 -/
theorem integral_exp_mul_sin :
    ∫ t in (0 : ℝ)..π / 2, Real.exp t * Real.sin (2 * t) = 2 * (Real.exp (π / 2) + 1) / 5 := by
  simp_rw [exp_mul_sin_eq_im]
  rw [show (∫ t in (0 : ℝ)..π / 2, (cexp ((1 + 2 * I) * t)).im) =
      imCLM (∫ t in (0 : ℝ)..π / 2, cexp ((1 + 2 * I) * t)) from
    imCLM.intervalIntegral_comp_comm ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_cexp, imCLM_apply, div_im]
  simp only [neg_im, add_im, ofReal_im, one_im, neg_re, add_re, ofReal_re, one_re, mul_im,
    mul_re, re_ofNat, im_ofNat, I_re, I_im, normSq_apply]
  norm_num
  ring

/-- (2) 別解（複素数の指数関数）：y = f(x) のグラフと x 軸で囲まれた部分のうち，y ≥ 0 である
部分の面積は (e^{π/2} + 1)/5。 -/
theorem part2 : (volume (region ∩ {p | 0 ≤ p.2})).toReal = (exp (π / 2) + 1) / 5 := by
  rw [area_eq_integral, integral_f_eq, intervalIntegral.integral_const_mul, integral_exp_mul_sin]
  ring

end Alt.Complex

end NyushiMath.Kobe.Y2026.Science.Problem02
