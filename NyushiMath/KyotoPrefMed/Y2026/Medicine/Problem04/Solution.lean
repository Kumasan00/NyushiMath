module

public import Mathlib

/-!
# 京都府立医科大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2026/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem04

open Real Set Filter Topology

/-- 関数 f(x) = tan x/(1 + x tan x)（定義域 0 ≤ x < π/2 は主定理で `Ico 0 (π / 2)` に制限する）。 -/
noncomputable def f (x : ℝ) : ℝ := tan x / (1 + x * tan x)

/-- 曲線 C: y = cos x の x = t における接線：点 (t, cos t) を通り，傾きが微分係数の直線
（C の範囲 0 < t < π/2 は `IsA` で制限する）。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv cos t * (X.1 - t) + cos t}

/-- a は点 (2nπ, 0) を通る C の接線 ℓ と C の接点の x 座標 aₙ：0 < a < π/2 で，C の x = a に
おける接線が点 (2nπ, 0) を通る。 -/
def IsA (n : ℕ) (a : ℝ) : Prop := a ∈ Ioo 0 (π / 2) ∧ (2 * n * π, 0) ∈ tangent a

/-- 0 ≤ x < π/2 のとき cos x > 0。 -/
theorem cos_pos_of_mem {x : ℝ} (hx : x ∈ Ico 0 (π / 2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩

/-- 0 ≤ x < π/2 のとき，f(x) の分母 1 + x tan x は正である。 -/
theorem one_add_mul_tan_pos {x : ℝ} (hx : x ∈ Ico 0 (π / 2)) : 0 < 1 + x * tan x := by
  have := mul_nonneg hx.1 (tan_nonneg_of_nonneg_of_le_pi_div_two hx.1 hx.2.le)
  linarith

/-- 0 ≤ x < π/2 のとき f'(x) = 1/(1 + x tan x)²。 -/
theorem hasDerivAt_f {x : ℝ} (hx : x ∈ Ico 0 (π / 2)) :
    HasDerivAt f (1 / (1 + x * tan x) ^ 2) x := by
  have hc := (cos_pos_of_mem hx).ne'
  have ht := hasDerivAt_tan hc
  have h1 : 1 / cos x ^ 2 = 1 + tan x ^ 2 := by
    rw [one_div, ← inv_one_add_tan_sq hc, inv_inv]
  refine (ht.div (((hasDerivAt_id x).mul ht).const_add 1)
    (one_add_mul_tan_pos hx).ne').congr_deriv ?_
  simp only [id, Pi.mul_apply, h1]
  congr 1
  ring

/-- f は 0 ≤ x < π/2 で連続である。 -/
theorem continuousOn_f : ContinuousOn f (Ico 0 (π / 2)) :=
  fun _ hx ↦ (hasDerivAt_f hx).continuousAt.continuousWithinAt

/-- f は 0 ≤ x < π/2 で単調に増加する（f'(x) > 0）。 -/
theorem strictMonoOn_f : StrictMonoOn f (Ico 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) continuousOn_f fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx' := Ioo_subset_Ico_self hx
  rw [(hasDerivAt_f hx').deriv]
  exact one_div_pos.2 (pow_pos (one_add_mul_tan_pos hx') 2)

/-- 接線の条件の言い換え：点 (2nπ, 0) を通る C の接線の接点の x 座標が a であることは，
0 < a < π/2 かつ f(a) = 1/(2nπ) と同値である。 -/
theorem isA_iff {n : ℕ} (hn : 1 ≤ n) {a : ℝ} :
    IsA n a ↔ a ∈ Ioo 0 (π / 2) ∧ f a = 1 / (2 * n * π) := by
  refine and_congr_right fun ha ↦ ?_
  have ha' := Ioo_subset_Ico_self ha
  have hc := cos_pos_of_mem ha'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : sin a = tan a * cos a := (tan_mul_cos hc.ne').symm
  rw [f, div_eq_div_iff (one_add_mul_tan_pos ha').ne' (by positivity)]
  simp only [tangent, mem_ofPred_eq, Real.deriv_cos, hs]
  constructor
  · intro h
    apply mul_right_cancel₀ hc.ne'
    linear_combination h
  · intro h
    linear_combination cos a * h

/-- n ≥ 1 のとき，点 (2nπ, 0) を通る C の接線の接点の x 座標 aₙ がただ1つ存在する。 -/
theorem existsUnique_isA {n : ℕ} (hn : 1 ≤ n) : ∃! a, IsA n a := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub : Icc 0 (π / 4) ⊆ Ico 0 (π / 2) := fun x hx ↦ ⟨hx.1, by linarith [hx.2, pi_pos]⟩
  have h0 : f 0 = 0 := by simp [f]
  have h1 : 1 / (2 * n * π) < f (π / 4) := by
    rw [f, tan_pi_div_four, mul_one]
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [pi_gt_three]
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Ioo (by positivity) (continuousOn_f.mono hsub)
    (show 1 / (2 * n * π) ∈ Ioo (f 0) (f (π / 4)) from ⟨by rw [h0]; positivity, h1⟩)
  refine ⟨a, (isA_iff hn).2 ⟨⟨ha.1, by linarith [ha.2, pi_pos]⟩, hfa⟩, fun b hb ↦ ?_⟩
  exact strictMonoOn_f.injOn (Ioo_subset_Ico_self hb.1) (hsub (Ioo_subset_Icc_self ha))
    (((isA_iff hn).1 hb).2.trans hfa.symm)

/-- h(x) = x - f(x) は 0 ≤ x < π/2 で単調に増加する。 -/
theorem monotoneOn_sub_f : MonotoneOn (fun x ↦ x - f x) (Ico 0 (π / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico _ _) (continuousOn_id.sub continuousOn_f)
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  all_goals
    rw [interior_Ico] at hx
    have hx' := Ioo_subset_Ico_self hx
    have hd := (hasDerivAt_id x).sub (hasDerivAt_f hx')
  · exact hd.differentiableAt.differentiableWithinAt
  · refine hd.deriv.symm ▸ sub_nonneg.2 ?_
    have ht := mul_nonneg hx'.1 (tan_nonneg_of_nonneg_of_le_pi_div_two hx'.1 hx'.2.le)
    exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)

/-- (1) f(x) は 0 ≤ x < π/2 で単調に増加し，かつ f(x) ≤ x である。 -/
theorem part1 : StrictMonoOn f (Ico 0 (π / 2)) ∧ ∀ x ∈ Ico 0 (π / 2), f x ≤ x := by
  refine ⟨strictMonoOn_f, fun x hx ↦ ?_⟩
  have h := monotoneOn_sub_f ⟨le_rfl, by positivity⟩ hx hx.1
  have h0 : f 0 = 0 := by simp [f]
  simp only [h0] at h
  linarith

/-- (2) 1/(2nπ) ≤ aₙ である。 -/
theorem part2 {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : IsA n a) : 1 / (2 * n * π) ≤ a := by
  rw [← ((isA_iff hn).1 ha).2]
  exact part1.2 a (Ioo_subset_Ico_self ha.1)

/-- 0 ≤ x ≤ π/4 のとき tan x ≤ 2x（k(x) = 2x - tan x が単調に増加し，k(0) = 0）。 -/
theorem tan_le_two_mul {x : ℝ} (hx : x ∈ Icc 0 (π / 4)) : tan x ≤ 2 * x := by
  have hc : ∀ y ∈ Icc 0 (π / 4), 0 < cos y := fun y hy ↦
    cos_pos_of_mem ⟨hy.1, by linarith [hy.2, pi_pos]⟩
  have hd : ∀ y ∈ Icc 0 (π / 4),
      HasDerivAt (fun y ↦ 2 * y - tan y) (2 * 1 - 1 / cos y ^ 2) y := fun y hy ↦
    ((hasDerivAt_id y).const_mul 2).sub (hasDerivAt_tan (hc y hy).ne')
  have hk : MonotoneOn (fun y ↦ 2 * y - tan y) (Icc 0 (π / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    have hy' := interior_subset hy
    have hcy := hc y hy'
    have h2 : 0 ≤ cos (2 * y) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hy'.1, pi_pos], by linarith [hy'.2]⟩
    have h3 : 2 * 1 - 1 / cos y ^ 2 = cos (2 * y) / cos y ^ 2 := by
      rw [cos_two_mul]
      field_simp
    rw [(hd y hy').deriv, h3]
    positivity
  have h := hk ⟨le_rfl, by positivity⟩ hx hx.1
  simp only [mul_zero, tan_zero, sub_zero] at h
  linarith

/-- (3) 0 ≤ x ≤ π/4 のとき，f(x) ≥ tan x/(1 + 2x²) ≥ x/(1 + 2x²) である。 -/
theorem part3 {x : ℝ} (hx : x ∈ Icc 0 (π / 4)) :
    f x ≥ tan x / (1 + 2 * x ^ 2) ∧ tan x / (1 + 2 * x ^ 2) ≥ x / (1 + 2 * x ^ 2) := by
  have hx' : x ∈ Ico 0 (π / 2) := ⟨hx.1, by linarith [hx.2, pi_pos]⟩
  have ht := tan_nonneg_of_nonneg_of_le_pi_div_two hx'.1 hx'.2.le
  constructor
  · refine div_le_div_of_nonneg_left ht (one_add_mul_tan_pos hx') ?_
    nlinarith [mul_le_mul_of_nonneg_left (tan_le_two_mul hx) hx.1]
  · exact div_le_div_of_nonneg_right (le_tan hx'.1 hx'.2) (by positivity)

/-- bₙ = 1/(2nπ)·(1 + 1/n) は 1/(nπ) 以下である。 -/
theorem b_le {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * n * π) * (1 + 1 / n) ≤ 1 / (n * π) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn' (by positivity)
  calc 1 / (2 * n * π) * (1 + 1 / n) ≤ 1 / (2 * n * π) * 2 := by gcongr; linarith
    _ = 1 / (n * π) := by field_simp

/-- 0 < bₙ < π/4。 -/
theorem b_mem {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * n * π) * (1 + 1 / n) ∈ Ioo 0 (π / 4) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by positivity, (b_le hn).trans_lt ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_gt_three, mul_le_mul_of_nonneg_right hn' (sq_nonneg π)]

/-- f(bₙ) > 1/(2nπ)。 -/
theorem lt_f_b {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * n * π) < f (1 / (2 * n * π) * (1 + 1 / n)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := b_mem hn
  have hle := b_le hn
  have h3 := part3 (Ioo_subset_Icc_self hb)
  refine lt_of_lt_of_le ?_ (h3.2.trans h3.1)
  set b := 1 / (2 * n * π) * (1 + 1 / (n : ℝ)) with hbdef
  have h2 : 1 + 2 * b ^ 2 < 1 + 1 / n := by
    have h4 : b * b < 1 / (n * π) * (π / 4) := mul_lt_mul' hle hb.2 hb.1.le (by positivity)
    have h5 : 1 / (n * π) * (π / 4) = 1 / n / 4 := by field_simp
    have h6 : 0 < 1 / (n : ℝ) := by positivity
    nlinarith
  rw [lt_div_iff₀ (by positivity), hbdef]
  gcongr

/-- (4) aₙ ≤ 1/(2nπ)·(1 + 1/n) である。 -/
theorem part4 {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : IsA n a) :
    a ≤ 1 / (2 * n * π) * (1 + 1 / n) := by
  have hb := b_mem hn
  have hb' : 1 / (2 * n * π) * (1 + 1 / n) ∈ Ico 0 (π / 2) :=
    ⟨hb.1.le, by linarith [hb.2, pi_pos]⟩
  refine (strictMonoOn_f.le_iff_le (Ioo_subset_Ico_self ha.1) hb').1 ?_
  rw [((isA_iff hn).1 ha).2]
  exact (lt_f_b hn).le

/-- (5) n → ∞ のとき naₙ → 1/(2π) である。 -/
theorem part5 {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → IsA n (a n)) :
    Tendsto (fun n : ℕ ↦ n * a n) atTop (𝓝 (1 / (2 * π))) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 / (2 * π) * (1 + 1 / (n : ℝ))) atTop
      (𝓝 (1 / (2 * π))) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_add (1 : ℝ)).const_mul (1 / (2 * π))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with n hn <;>
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  · calc 1 / (2 * π) = n * (1 / (2 * n * π)) := by field_simp
      _ ≤ n * a n := by gcongr; exact part2 hn (ha n hn)
  · calc n * a n ≤ n * (1 / (2 * n * π) * (1 + 1 / n)) := by gcongr; exact part4 hn (ha n hn)
      _ = 1 / (2 * π) * (1 + 1 / n) := by field_simp

namespace Alt.DirectEstimate

/-- 接線の条件：0 = -sin a·(2nπ - a) + cos a の両辺を cos a（> 0）で割って，tan a·(2nπ - a) = 1。 -/
theorem tan_mul_sub_eq_one {n : ℕ} {a : ℝ} (ha : IsA n a) : tan a * (2 * n * π - a) = 1 := by
  obtain ⟨ha, h⟩ := ha
  have hc := (cos_pos_of_mem (Ioo_subset_Ico_self ha)).ne'
  simp only [tangent, mem_ofPred_eq, Real.deriv_cos] at h
  rw [tan_eq_sin_div_cos]
  field_simp
  linarith

/-- 両辺に aₙ を掛けて aₙ ≤ tan aₙ を使うと，2nπaₙ ≤ 1 + aₙ²。 -/
theorem two_mul_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : IsA n a) :
    2 * n * π * a ≤ 1 + a ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle := mul_le_mul_of_nonneg_right (le_tan ha.1.1.le ha.1.2)
    (show 0 ≤ 2 * n * π - a by nlinarith [ha.1.2, pi_pos])
  rw [tan_mul_sub_eq_one ha] at hle
  linarith

/-- aₙ < π/2 ≤ nπ/2 より 2nπ - aₙ > (3/2)nπ だから，aₙ ≤ tan aₙ = 1/(2nπ - aₙ) < 2/(3nπ)。 -/
theorem lt_two_div {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : IsA n a) : a < 2 / (3 * n * π) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : 3 / 2 * n * π < 2 * n * π - a := by nlinarith [ha.1.2, pi_pos]
  have hpos : 0 < 3 / 2 * n * π := by positivity
  calc a ≤ tan a := le_tan ha.1.1.le ha.1.2
    _ = 1 / (2 * n * π - a) :=
      eq_one_div_of_mul_eq_one_left (tan_mul_sub_eq_one ha)
    _ < 1 / (3 / 2 * n * π) := one_div_lt_one_div_of_lt hpos hlt
    _ = 2 / (3 * n * π) := by field_simp

/-- aₙ² < 4/(9n²π²) < 1/n。 -/
theorem sq_lt {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : IsA n a) : a ^ 2 < 1 / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) ≤ n ^ 2 := by nlinarith
  calc a ^ 2 < (2 / (3 * n * π)) ^ 2 := by
        have := ha.1.1.le
        have := lt_two_div hn ha
        gcongr
    _ = 4 / (9 * π ^ 2 * n ^ 2) := by
        rw [div_pow]
        ring
    _ < 1 / n := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have h9 : 4 < 9 * π ^ 2 := by nlinarith [pi_gt_three]
        nlinarith [mul_lt_mul_of_pos_right h9 (by positivity : (0 : ℝ) < n ^ 2)]

/-- (4) 別解（接線の条件から直接評価）：2nπaₙ ≤ 1 + aₙ² < 1 + 1/n より，
aₙ ≤ 1/(2nπ)·(1 + 1/n) である。 -/
theorem part4 {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : IsA n a) :
    a ≤ 1 / (2 * n * π) * (1 + 1 / n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith [two_mul_le hn ha, sq_lt hn ha]

end Alt.DirectEstimate

end NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem04
