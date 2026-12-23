module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Limit
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Trigonometric

/-!
# 電気通信大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.LateScience.Problem01

open Real Filter Topology MeasureTheory

/-- f の定義域：-π < x < π，x ≠ ±π/2。 -/
def domain : Set ℝ := {x | -π < x ∧ x < π ∧ x ≠ π / 2 ∧ x ≠ -(π / 2)}

/-- 関数 f(x) = 4cos x - 3(sin x + 1)/cos x（定義域 `domain` で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := 4 * cos x - 3 * (sin x + 1) / cos x

/-- -π/2 < x < π/2 では cos x > 0。 -/
theorem cos_pos_of_mem {x : ℝ} (h₁ : -(π / 2) < x) (h₂ : x < π / 2) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨h₁, h₂⟩

/-- π/2 < x < π では cos x < 0。 -/
theorem cos_neg_of_gt {x : ℝ} (h₁ : π / 2 < x) (h₂ : x ≤ π) : cos x < 0 :=
  cos_neg_of_pi_div_two_lt_of_lt h₁ (by linarith [pi_pos])

/-- -π < x < -π/2 では cos x < 0（cos x = cos(-x)，π/2 < -x < π）。 -/
theorem cos_neg_of_lt {x : ℝ} (h₁ : -π ≤ x) (h₂ : x < -(π / 2)) : cos x < 0 := by
  rw [← cos_neg]
  exact cos_neg_of_gt (by linarith) (by linarith)

/-- 定義域では cos x ≠ 0。 -/
theorem cos_ne_zero_of_mem_domain {x : ℝ} (hx : x ∈ domain) : cos x ≠ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
  rcases lt_or_gt_of_ne h₄ with h | h
  · exact (cos_neg_of_lt h₁.le h).ne
  rcases lt_or_gt_of_ne h₃ with h' | h'
  · exact (cos_pos_of_mem h h').ne'
  · exact (cos_neg_of_gt h' h₂.le).ne

/-- cos x ≠ 0 ならば sin x < 1（sin x = 1 なら cos² x = 1 - sin² x = 0）。 -/
theorem sin_lt_one_of_cos_ne_zero {x : ℝ} (hc : cos x ≠ 0) : sin x < 1 := by
  refine lt_of_le_of_ne (sin_le_one x) fun hs ↦ hc ?_
  have h := sin_sq_add_cos_sq x
  rw [hs] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)

/-- cos x ≠ 0 のとき f(x) = 4cos x - 3cos x/(1 - sin x)（(sin x + 1)/cos x = cos x/(1 - sin x)）。 -/
theorem f_eq {x : ℝ} (hc : cos x ≠ 0) : f x = 4 * cos x - 3 * cos x / (1 - sin x) := by
  have hs : 1 - sin x ≠ 0 := (sub_pos.2 (sin_lt_one_of_cos_ne_zero hc)).ne'
  rw [f, mul_div_assoc, mul_div_assoc]
  congr 2
  rw [div_eq_div_iff hc hs]
  linear_combination -(sin_sq_add_cos_sq x)

/-- cos x ≠ 0 のとき f(x) = (4 - 3/(1 - sin x))cos x。 -/
theorem f_eq_mul {x : ℝ} (hc : cos x ≠ 0) : f x = (4 - 3 / (1 - sin x)) * cos x := by
  rw [f_eq hc]
  ring

/-- cos x ≠ 0 のとき，f(x) = 0 ⟺ 4cos² x - 3(sin x + 1) = 0 ⟺ (1 + sin x)(1 - 4sin x) = 0。 -/
theorem f_eq_zero_iff {x : ℝ} (hc : cos x ≠ 0) :
    f x = 0 ↔ (1 + sin x) * (1 - 4 * sin x) = 0 := by
  rw [f, sub_eq_zero, eq_div_iff hc]
  constructor <;> intro h
  · linear_combination h - 4 * sin_sq_add_cos_sq x
  · linear_combination h + 4 * sin_sq_add_cos_sq x

/-- 0 < x < π/2 で f(x) = 0 ならば sin x = 1/4（sin x > 0 より 1 + sin x ≠ 0）。 -/
theorem sin_eq_of_f_eq_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) (hf : f x = 0) :
    sin x = 1 / 4 := by
  have hc := (cos_pos_of_mem (by linarith [hx.1, pi_pos]) hx.2).ne'
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
  rcases mul_eq_zero.1 ((f_eq_zero_iff hc).1 hf) with h | h
  · linarith
  · linarith

/-- α = arcsin(1/4) は 0 < α < π/2，sin α = 1/4 を満たす。 -/
theorem arcsin_mem : arcsin (1 / 4) ∈ Set.Ioo 0 (π / 2) :=
  ⟨arcsin_pos.2 (by norm_num), arcsin_lt_pi_div_two.2 (by norm_num)⟩

/-- f(arcsin(1/4)) = 0。 -/
theorem f_arcsin : f (arcsin (1 / 4)) = 0 := by
  have hc := (cos_pos_of_mem (by linarith [arcsin_mem.1, pi_pos]) arcsin_mem.2).ne'
  rw [f_eq_zero_iff hc, sin_arcsin (by norm_num) (by norm_num)]
  norm_num

/-- 0 < x < π/2 の範囲で f(x) = 0 となる x がただ1つ存在する（(1) の α）。 -/
theorem existsUnique_alpha : ∃! α, α ∈ Set.Ioo 0 (π / 2) ∧ f α = 0 := by
  refine ⟨arcsin (1 / 4), ⟨arcsin_mem, f_arcsin⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
  rw [← sin_eq_of_f_eq_zero hy hfy, arcsin_sin (by linarith [hy.1, pi_pos]) hy.2.le]

/-- (1) 0 < α < π/2，f(α) = 0 ならば sin α = 1/4。 -/
theorem part1 (α : ℝ) (hα : α ∈ Set.Ioo 0 (π / 2)) (hf : f α = 0) : sin α = 1 / 4 := by
  exact sin_eq_of_f_eq_zero hα hf

/-- (2) lim_{x→-π/2} f(x) = 0。 -/
theorem part2 : Tendsto f (𝓝[≠] (-(π / 2))) (𝓝 0) := by
  -- (4 - 3/(1 - sin x))cos x は x = -π/2 で連続（1 - sin(-π/2) = 2 ≠ 0）で，値は 0
  have hs : 1 - sin (-(π / 2)) ≠ 0 := by rw [sin_neg, sin_pi_div_two]; norm_num
  have hcont : ContinuousAt (fun x ↦ (4 - 3 / (1 - sin x)) * cos x) (-(π / 2)) :=
    (continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.sub continuous_sin.continuousAt) hs)).mul continuous_cos.continuousAt
  have h0 : (4 - 3 / (1 - sin (-(π / 2)))) * cos (-(π / 2)) = 0 := by
    rw [cos_neg, cos_pi_div_two, mul_zero]
  refine ((h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  -- x ≠ -π/2 で -π/2 に近い x では f(x) = (4 - 3/(1 - sin x))cos x
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [pi_pos] : -π < -(π / 2))
    (by linarith [pi_pos] : -(π / 2) < 0)), self_mem_nhdsWithin] with x hx hne
  exact (f_eq_mul (cos_ne_zero_of_mem_domain
    ⟨hx.1, by linarith [hx.2, pi_pos], by linarith [hx.2, pi_pos], hne⟩)).symm

/-- cos x ≠ 0 のとき f'(x) = -4sin x - 3(1 + sin x)/cos² x = -4sin x - 3/(1 - sin x)
= (2sin x - 3)(2sin x + 1)/(1 - sin x)。 -/
theorem hasDerivAt_f {x : ℝ} (hc : cos x ≠ 0) :
    HasDerivAt f ((2 * sin x - 3) * (2 * sin x + 1) / (1 - sin x)) x := by
  have hs : 1 - sin x ≠ 0 := (sub_pos.2 (sin_lt_one_of_cos_ne_zero hc)).ne'
  have h : HasDerivAt f _ x :=
    ((hasDerivAt_cos x).const_mul 4).sub
      ((((hasDerivAt_sin x).add_const 1).const_mul 3).div (hasDerivAt_cos x) hc)
  convert h using 1
  field_simp
  linear_combination (-3 * sin x) * sin_sq_add_cos_sq x

/-- 定義域では f'(x) = 0 ⟺ sin x = -1/2（2sin x - 3 < 0，1 - sin x > 0）。 -/
theorem deriv_f_eq_zero_iff {x : ℝ} (hx : x ∈ domain) : deriv f x = 0 ↔ sin x = -1 / 2 := by
  have hc := cos_ne_zero_of_mem_domain hx
  have hs := sin_lt_one_of_cos_ne_zero hc
  rw [(hasDerivAt_f hc).deriv, div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · linarith
    · linarith
    · linarith
  · intro h
    left; right
    linarith

/-- -π ≤ x ≤ π のとき，sin x < -1/2 ⟺ -5π/6 < x < -π/6（x ≤ 0 なら -x に `sin_le_sin_iff_Icc`，
x > 0 なら sin x ≥ 0）。 -/
theorem sin_lt_neg_half_iff {x : ℝ} (h₁ : -π ≤ x) (h₂ : x ≤ π) :
    sin x < -1 / 2 ↔ -(5 * π / 6) < x ∧ x < -(π / 6) := by
  rcases le_or_gt x 0 with h0 | h0
  · have key := NyushiMath.sin_le_sin_iff_Icc (θ := -x) (α := π / 6) ⟨by linarith, by linarith⟩
      ⟨by positivity, by linarith [pi_pos]⟩
    rw [sin_neg, sin_pi_div_six] at key
    constructor
    · intro h
      by_contra hc
      rw [not_and_or, not_lt, not_lt] at hc
      have := key.2 (by rcases hc with hc | hc <;> [right; left] <;> linarith)
      linarith
    · rintro ⟨h₃, h₄⟩
      by_contra hc
      rcases key.1 (by linarith) with h | h <;> linarith
  · constructor
    · intro h
      linarith [sin_nonneg_of_nonneg_of_le_pi h0.le h₂]
    · rintro ⟨-, h⟩
      linarith [pi_pos]

/-- -π ≤ x ≤ π のとき，sin x = -1/2 ⟺ x = -5π/6 または x = -π/6（x ≤ 0 なら -x に
`sin_eq_sin_iff_Icc`，x > 0 なら sin x ≥ 0）。 -/
theorem sin_eq_neg_half_iff {x : ℝ} (h₁ : -π ≤ x) (h₂ : x ≤ π) :
    sin x = -1 / 2 ↔ x = -(5 * π / 6) ∨ x = -(π / 6) := by
  constructor
  · intro h
    rcases le_or_gt x 0 with h0 | h0
    · have key := (NyushiMath.sin_eq_sin_iff_Icc (θ := -x) (α := π / 6)
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).1
        (by rw [sin_neg, sin_pi_div_six, h]; norm_num)
      rcases key with h | h
      · right; linarith
      · left; linarith
    · linarith [sin_nonneg_of_nonneg_of_le_pi h0.le h₂]
  · rintro (rfl | rfl)
    · rw [sin_neg, NyushiMath.sin_five_pi_div_six]; norm_num
    · rw [sin_neg, sin_pi_div_six]; norm_num

/-- f は cos x ≠ 0 となる点の集合で連続。 -/
theorem continuousOn_f {s : Set ℝ} (h : ∀ x ∈ s, cos x ≠ 0) : ContinuousOn f s :=
  (continuous_const.mul continuous_cos).continuousOn.sub
    ((continuous_const.mul (continuous_sin.add continuous_const)).continuousOn.div
      continuous_cos.continuousOn h)

/-- cos x ≠ 0，sin x < -1/2 のとき f'(x) > 0。 -/
theorem deriv_f_pos {x : ℝ} (hc : cos x ≠ 0) (hs : sin x < -1 / 2) : 0 < deriv f x := by
  rw [(hasDerivAt_f hc).deriv]
  exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)

/-- cos x ≠ 0，sin x > -1/2 のとき f'(x) < 0。 -/
theorem deriv_f_neg {x : ℝ} (hc : cos x ≠ 0) (hs : -1 / 2 < sin x) : deriv f x < 0 := by
  rw [(hasDerivAt_f hc).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [sin_le_one x]) (by linarith))
    (by linarith [sin_lt_one_of_cos_ne_zero hc])

/-- -π ≤ x ≤ π，x ≠ -5π/6，-π/6，sin x ≥ -1/2 ならば sin x > -1/2。 -/
theorem neg_half_lt_sin {x : ℝ} (h₁ : -π ≤ x) (h₂ : x ≤ π) (h₃ : x ≠ -(5 * π / 6))
    (h₄ : x ≠ -(π / 6)) (h : ¬ (-(5 * π / 6) < x ∧ x < -(π / 6))) : -1 / 2 < sin x := by
  rcases lt_trichotomy (sin x) (-1 / 2) with hs | hs | hs
  · exact absurd ((sin_lt_neg_half_iff h₁ h₂).1 hs) h
  · rcases (sin_eq_neg_half_iff h₁ h₂).1 hs with h' | h' <;> contradiction
  · exact hs

/-- 増減表：-π ≤ x ≤ -5π/6 で f は減少。 -/
theorem strictAntiOn_f₁ : StrictAntiOn f (Set.Icc (-π) (-(5 * π / 6))) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuousOn_f fun x hx ↦ (cos_neg_of_lt hx.1 (by linarith [hx.2, pi_pos])).ne) ?_
  intro x hx
  rw [interior_Icc] at hx
  refine deriv_f_neg (cos_neg_of_lt hx.1.le (by linarith [hx.2, pi_pos])).ne
    (neg_half_lt_sin hx.1.le (by linarith [hx.2, pi_pos]) hx.2.ne (by linarith [hx.2, pi_pos])
      fun h ↦ by linarith [h.1, hx.2])

/-- 増減表：-5π/6 ≤ x < -π/2 で f は増加。 -/
theorem strictMonoOn_f₂ : StrictMonoOn f (Set.Ico (-(5 * π / 6)) (-(π / 2))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (continuousOn_f fun x hx ↦ (cos_neg_of_lt (by linarith [hx.1, pi_pos]) hx.2).ne) ?_
  intro x hx
  rw [interior_Ico] at hx
  exact deriv_f_pos (cos_neg_of_lt (by linarith [hx.1, pi_pos]) hx.2).ne
    ((sin_lt_neg_half_iff (by linarith [hx.1, pi_pos]) (by linarith [hx.2, pi_pos])).2
      ⟨hx.1, by linarith [hx.2, pi_pos]⟩)

/-- 増減表：-π/2 < x ≤ -π/6 で f は増加。 -/
theorem strictMonoOn_f₃ : StrictMonoOn f (Set.Ioc (-(π / 2)) (-(π / 6))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (continuousOn_f fun x hx ↦ (cos_pos_of_mem hx.1 (by linarith [hx.2, pi_pos])).ne') ?_
  intro x hx
  rw [interior_Ioc] at hx
  exact deriv_f_pos (cos_pos_of_mem hx.1 (by linarith [hx.2, pi_pos])).ne'
    ((sin_lt_neg_half_iff (by linarith [hx.1, pi_pos]) (by linarith [hx.2, pi_pos])).2
      ⟨by linarith [hx.1, pi_pos], hx.2⟩)

/-- 増減表：-π/6 ≤ x < π/2 で f は減少。 -/
theorem strictAntiOn_f₄ : StrictAntiOn f (Set.Ico (-(π / 6)) (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (continuousOn_f fun x hx ↦ (cos_pos_of_mem (by linarith [hx.1, pi_pos]) hx.2).ne') ?_
  intro x hx
  rw [interior_Ico] at hx
  refine deriv_f_neg (cos_pos_of_mem (by linarith [hx.1, pi_pos]) hx.2).ne'
    (neg_half_lt_sin (by linarith [hx.1, pi_pos]) (by linarith [hx.2, pi_pos])
      (by linarith [hx.1, pi_pos]) hx.1.ne' fun h ↦ by linarith [h.2, hx.1])

/-- 増減表：π/2 < x ≤ π で f は減少。 -/
theorem strictAntiOn_f₅ : StrictAntiOn f (Set.Ioc (π / 2) π) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (continuousOn_f fun x hx ↦ (cos_neg_of_gt hx.1 hx.2).ne) ?_
  intro x hx
  rw [interior_Ioc] at hx
  exact deriv_f_neg (cos_neg_of_gt hx.1 hx.2.le).ne
    (by linarith [sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hx.1] : 0 < x) hx.2])

/-- (3) 方程式 f'(x) = 0 の解は x = -5π/6，-π/6。 -/
theorem part3 : {x ∈ domain | deriv f x = 0} = {-(5 * π / 6), -(π / 6)} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hd⟩
    exact (sin_eq_neg_half_iff hx.1.le hx.2.1.le).1 ((deriv_f_eq_zero_iff hx).1 hd)
  · intro h
    have hx : x ∈ domain := by
      rcases h with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [pi_pos]
    exact ⟨hx, (deriv_f_eq_zero_iff hx).2 ((sin_eq_neg_half_iff hx.1.le hx.2.1.le).2 h)⟩

/-- f(-5π/6) = 4·(-√3/2) - 3·(1/2)/(-√3/2) = -√3。 -/
theorem f_neg_five_pi_div_six : f (-(5 * π / 6)) = -√3 := by
  have h3 : √3 ≠ 0 := by positivity
  rw [f, cos_neg, sin_neg, NyushiMath.cos_five_pi_div_six, NyushiMath.sin_five_pi_div_six]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- f(-π/6) = 4·(√3/2) - 3·(1/2)/(√3/2) = √3。 -/
theorem f_neg_pi_div_six : f (-(π / 6)) = √3 := by
  have h3 : √3 ≠ 0 := by positivity
  rw [f, cos_neg, sin_neg, cos_pi_div_six, sin_pi_div_six]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- f は x = -5π/6 で極小（左で減少，右で増加）。 -/
theorem isLocalMin_f : IsLocalMin f (-(5 * π / 6)) := by
  filter_upwards [Ioo_mem_nhds (by linarith [pi_pos] : -π < -(5 * π / 6))
    (by linarith [pi_pos] : -(5 * π / 6) < -(2 * π / 3))] with y hy
  rcases le_total y (-(5 * π / 6)) with h | h
  · exact strictAntiOn_f₁.antitoneOn ⟨hy.1.le, h⟩ ⟨by linarith [pi_pos], le_rfl⟩ h
  · exact strictMonoOn_f₂.monotoneOn ⟨le_rfl, by linarith [pi_pos]⟩
      ⟨h, by linarith [hy.2, pi_pos]⟩ h

/-- f は x = -π/6 で極大（左で増加，右で減少）。 -/
theorem isLocalMax_f : IsLocalMax f (-(π / 6)) := by
  filter_upwards [Ioo_mem_nhds (by linarith [pi_pos] : -(π / 3) < -(π / 6))
    (by linarith [pi_pos] : -(π / 6) < π / 3)] with y hy
  rcases le_total y (-(π / 6)) with h | h
  · exact strictMonoOn_f₃.monotoneOn ⟨by linarith [hy.1, pi_pos], h⟩
      ⟨by linarith [pi_pos], le_rfl⟩ h
  · exact strictAntiOn_f₄.antitoneOn ⟨le_rfl, by linarith [pi_pos]⟩
      ⟨h, by linarith [hy.2, pi_pos]⟩ h

/-- 定義域で f が極値をとる点では f'(x) = 0 なので，x = -5π/6 または x = -π/6（(3) より）。 -/
theorem mem_of_isExtr {x : ℝ} (hx : x ∈ domain) (h : IsLocalMin f x ∨ IsLocalMax f x) :
    x = -(5 * π / 6) ∨ x = -(π / 6) := by
  have hd := hasDerivAt_f (cos_ne_zero_of_mem_domain hx)
  have h0 := h.elim (fun h ↦ h.hasDerivAt_eq_zero hd) fun h ↦ h.hasDerivAt_eq_zero hd
  have : x ∈ {x ∈ domain | deriv f x = 0} := ⟨hx, hd.deriv ▸ h0⟩
  rw [part3] at this
  simpa using this

/-- (4) f は x = -5π/6 で極小値 -√3，x = -π/6 で極大値 √3 をとり，ほかに極値はない。 -/
theorem part4 :
    {x ∈ domain | IsLocalMin f x} = {-(5 * π / 6)} ∧ f (-(5 * π / 6)) = -√3 ∧
      {x ∈ domain | IsLocalMax f x} = {-(π / 6)} ∧ f (-(π / 6)) = √3 := by
  have h₁ : -(5 * π / 6) ∈ domain := by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [pi_pos]
  have h₂ : -(π / 6) ∈ domain := by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [pi_pos]
  refine ⟨?_, f_neg_five_pi_div_six, ?_, f_neg_pi_div_six⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hm⟩ ↦ ?_, fun h ↦ h ▸ ⟨h₁, isLocalMin_f⟩⟩
    rcases mem_of_isExtr hx (Or.inl hm) with h | rfl
    · exact h
    · -- x = -π/6 の左で f は増加するので，極小ではない
      exact absurd hm (NyushiMath.not_isLocalMin_of_strictMonoOn
        (a := -(π / 3)) ⟨by linarith [pi_pos], le_rfl⟩
        (strictMonoOn_f₃.mono fun y hy ↦ ⟨by linarith [hy.1, pi_pos], hy.2⟩))
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hm⟩ ↦ ?_, fun h ↦ h ▸ ⟨h₂, isLocalMax_f⟩⟩
    rcases mem_of_isExtr hx (Or.inr hm) with rfl | h
    · -- x = -5π/6 の左で f は減少するので，極大ではない
      exact absurd hm (NyushiMath.not_isLocalMax_of_strictAntiOn
        (a := -π) ⟨by linarith [pi_pos], le_rfl⟩ strictAntiOn_f₁)
    · exact h

/-- x ≥ 0 の範囲の曲線 y = f(x)。 -/
def curve : Set (ℝ × ℝ) := {p | p.1 ∈ domain ∧ 0 ≤ p.1 ∧ p.2 = f p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- x ≥ 0 の範囲の曲線 y = f(x)，x 軸，y 軸で囲まれた部分：曲線・x 軸・y 軸の和集合の補集合の
連結成分のうち有界なものに属する点全体の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve ∪ xAxis ∪ yAxis ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ xAxis ∪ yAxis)ᶜ p)}

/-- 0 ≤ x < α（α = arcsin(1/4)）では f(x) > f(α) = 0（-π/6 ≤ x < π/2 で f は減少）。 -/
theorem f_pos_of_lt {x : ℝ} (h₀ : 0 ≤ x) (h : x < arcsin (1 / 4)) : 0 < f x :=
  f_arcsin ▸ strictAntiOn_f₄ ⟨by linarith [pi_pos], by linarith [arcsin_mem.2]⟩
    ⟨by linarith [arcsin_mem.1, pi_pos], arcsin_mem.2⟩ h

/-- α ≤ x < π/2（α = arcsin(1/4)）では f(x) ≤ f(α) = 0。 -/
theorem f_nonpos_of_le {x : ℝ} (h : arcsin (1 / 4) ≤ x) (h' : x < π / 2) : f x ≤ 0 :=
  f_arcsin ▸ strictAntiOn_f₄.antitoneOn ⟨by linarith [arcsin_mem.1, pi_pos], arcsin_mem.2⟩
    ⟨by linarith [arcsin_mem.1, pi_pos], h'⟩ h

/-- 曲線・x 軸・y 軸の和集合の点：曲線上（x ≥ 0），x 軸上，または y 軸上。 -/
theorem mem_boundary_iff (q : ℝ × ℝ) :
    q ∈ curve ∪ xAxis ∪ yAxis ↔ (q.1 ∈ domain ∧ 0 ≤ q.1 ∧ q.2 = f q.1) ∨ q.2 = 0 ∨ q.1 = 0 := by
  simp only [curve, xAxis, yAxis, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- 水平な線分 {(t, y) | t は x と x' の間} が S と交わらなければ，S 上の点を除いた集合で (x, y) を
含む連結成分と (x', y) を含む連結成分は一致する。 -/
theorem connectedComponentIn_eq_of_horizontal {S : Set (ℝ × ℝ)} {x x' y : ℝ}
    (h : ∀ t ∈ Set.uIcc x x', ((t, y) : ℝ × ℝ) ∉ S) :
    connectedComponentIn Sᶜ (x, y) = connectedComponentIn Sᶜ (x', y) := by
  have hsub : (fun t ↦ ((t, y) : ℝ × ℝ)) '' Set.uIcc x x' ⊆ connectedComponentIn Sᶜ (x, y) :=
    (isPreconnected_uIcc.image _
      (by fun_prop :
        Continuous fun t : ℝ ↦ ((t, y) : ℝ × ℝ)).continuousOn).subset_connectedComponentIn
      ⟨x, Set.left_mem_uIcc, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)
  exact connectedComponentIn_eq (hsub ⟨x', Set.right_mem_uIcc, rfl⟩)

/-- 囲まれた部分は 0 ≤ x ≤ α，0 ≤ y ≤ f(x) の表す図形（α = arcsin(1/4)）。x ≥ 0 の範囲の曲線は
0 ≤ x < π/2 と π/2 < x < π の2つの部分からなり，囲まれた部分を作るのは前者と x 軸・y 軸だけ。 -/
theorem region_eq :
    region = {p | p.1 ∈ Set.Icc 0 (arcsin (1 / 4)) ∧ p.2 ∈ Set.Icc 0 (f p.1)} := by
  set α := arcsin (1 / 4) with hα
  have hα0 : 0 < α := arcsin_mem.1
  have hαπ : α < π / 2 := arcsin_mem.2
  -- 0 ≤ x ≤ α で f に一致する連続関数 v
  set v := fun x ↦ f (max 0 (min x α)) with hv_def
  have hv : Continuous v :=
    (continuousOn_f (s := Set.Icc 0 α) fun x hx ↦
      (cos_pos_of_mem (by linarith [hx.1, pi_pos]) (by linarith [hx.2])).ne').comp_continuous
      (by fun_prop) fun x ↦ ⟨le_max_left _ _, max_le hα0.le (min_le_right _ _)⟩
  have hvx : ∀ x ∈ Set.Icc 0 α, v x = f x := fun x hx ↦ by
    simp only [hv_def, min_eq_left hx.2, max_eq_right hx.1]
  have hS := mem_boundary_iff
  have key : region = {p | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc ((fun _ ↦ (0 : ℝ)) p.1) (v p.1)} := by
    refine NyushiMath.closure_enclosed_eq_between continuous_const hv hα0 ?_ ?_ ?_ ?_
    · intro x hx
      rw [hvx x (Set.Ioo_subset_Icc_self hx)]
      exact f_pos_of_lt hx.1.le hx.2
    · -- 0 < x < α，0 < y < f(x) の点は曲線・x 軸・y 軸のどれの上にもない
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hq
      simp only at hx hy
      rw [hvx x (Set.Ioo_subset_Icc_self hx)] at hy
      rcases (hS _).1 hq with h | h | h
      · exact hy.2.ne h.2.2
      · exact hy.1.ne' h
      · exact hx.1.ne' h
    · -- 境界を含めた部分のうち曲線・x 軸・y 軸の上にない点は，0 < x < α，0 < y < f(x) にある
      rintro ⟨x, y⟩ hx hy hq
      simp only at hx hy
      rw [hvx x hx] at hy
      have hx0 : x ≠ 0 := fun h ↦ hq ((hS _).2 (Or.inr (Or.inr h)))
      have hy0 : y ≠ 0 := fun h ↦ hq ((hS _).2 (Or.inr (Or.inl h)))
      have hxdom : x ∈ domain :=
        ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos],
          (by linarith [hx.2] : x < π / 2).ne,
          (by linarith [hx.1, pi_pos] : -(π / 2) < x).ne'⟩
      have hyf : y ≠ f x := fun h ↦ hq ((hS _).2 (Or.inl ⟨hxdom, hx.1, h⟩))
      have hxα : x ≠ α := by
        rintro rfl
        rw [f_arcsin] at hy
        exact hy0 (le_antisymm hy.2 hy.1)
      refine ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hxα⟩,
        lt_of_le_of_ne hy.1 (Ne.symm hy0), ?_⟩
      rw [hvx x hx]
      exact lt_of_le_of_ne hy.2 hyf
    · -- それ以外の点からは，曲線・x 軸・y 軸と交わらずに遠くへ行ける
      rintro ⟨x, y⟩ hq hR
      have hx0 : x ≠ 0 := fun h ↦ hq ((hS _).2 (Or.inr (Or.inr h)))
      have hy0 : y ≠ 0 := fun h ↦ hq ((hS _).2 (Or.inr (Or.inl h)))
      have hc : ¬ (x ∈ domain ∧ 0 ≤ x ∧ y = f x) := fun h ↦ hq ((hS _).2 (Or.inl h))
      rcases lt_or_gt_of_ne hx0 with hxn | hxp
      · -- x < 0：左へ
        refine NyushiMath.not_isBounded_connectedComponentIn_of_left fun q hq' hqy ↦ ?_
        simp only at hqy ⊢
        rcases (hS q).1 hq' with h | h | h
        · linarith [h.2.1]
        · exact absurd (hqy ▸ h) hy0
        · linarith
      -- 縦の直線 x = π/2，x = π の上にある点は (π/2, 0)，(π, 0) だけ
      have hvert : ∀ x' : ℝ, (x' = π / 2 ∨ x' = π) → ∀ q ∈ curve ∪ xAxis ∪ yAxis, q.1 = x' →
          q.2 = 0 := by
        intro x' hx' q hq' hqx
        rcases (hS q).1 hq' with h | h | h
        · exfalso
          rcases hx' with rfl | rfl
          · exact h.1.2.2.1 hqx
          · exact h.1.2.1.ne hqx
        · exact h
        · rcases hx' with rfl | rfl <;> linarith [pi_pos]
      rcases lt_or_gt_of_ne hy0 with hyn | hyp
      · by_cases hb : x ∈ domain ∧ f x < y
        · -- 曲線より上で x 軸より下：x = π/2（または π）まで右へ進んでから下へ
          obtain ⟨hxd, hfx⟩ := hb
          have hright : ∀ x' : ℝ, x ≤ x' → (x' = π / 2 ∨ x' = π) →
              (∀ t ∈ Set.Icc x x', t ∈ domain → f t ≤ f x) →
              ¬ Bornology.IsBounded (connectedComponentIn (curve ∪ xAxis ∪ yAxis)ᶜ (x, y)) := by
            intro x' hxx' hx' hmono
            rw [connectedComponentIn_eq_of_horizontal (x' := x') ?_]
            · refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq' hqx ↦ ?_
              rw [hvert x' hx' q hq' hqx]
              exact hyn
            · intro t ht hq'
              rw [Set.uIcc_of_le hxx'] at ht
              rcases (hS _).1 hq' with h | h | h
              · simp only at h
                linarith [hmono t ht h.1, h.2.2]
              · exact hy0 h
              · simp only at h
                linarith [ht.1]
          rcases lt_or_gt_of_ne hxd.2.2.1 with hlt | hgt
          · exact hright (π / 2) hlt.le (Or.inl rfl) fun t ht htd ↦
              strictAntiOn_f₄.antitoneOn ⟨by linarith [pi_pos], hlt⟩
                ⟨by linarith [ht.1, pi_pos], lt_of_le_of_ne ht.2 htd.2.2.1⟩ ht.1
          · exact hright π hxd.2.1.le (Or.inr rfl) fun t ht htd ↦
              strictAntiOn_f₅.antitoneOn ⟨hgt, hxd.2.1.le⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1
        · -- 曲線より下（または真下に曲線がない）：下へ
          refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq' hqx ↦ ?_
          simp only at hqx ⊢
          rcases (hS q).1 hq' with h | h | h
          · rw [hqx] at h
            rw [h.2.2]
            exact lt_of_le_of_ne (not_lt.1 fun h' ↦ hb ⟨h.1, h'⟩)
              fun h' ↦ hc ⟨h.1, h.2.1, h'⟩
          · rw [h]
            exact hyn
          · exact absurd (hqx ▸ h) hx0
      · by_cases hb : x ∈ domain ∧ y < f x
        · obtain ⟨hxd, hfx⟩ := hb
          rcases lt_or_gt_of_ne hxd.2.2.1 with hlt | hgt
          · -- 0 < x < π/2 なら x < α となり，囲まれた部分の点
            exfalso
            have hxα : x < α := by
              by_contra h
              linarith [f_nonpos_of_le (not_lt.1 h) hlt]
            refine hR ⟨⟨hxp, hxα⟩, hyp, ?_⟩
            rw [hvx x ⟨hxp.le, hxα.le⟩]
            exact hfx
          · -- π/2 < x < π：x = π/2 まで左へ進んでから上へ
            rw [connectedComponentIn_eq_of_horizontal (x' := π / 2) ?_]
            · refine NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq' hqx ↦ ?_
              rw [hvert (π / 2) (Or.inl rfl) q hq' hqx]
              exact hyp
            · intro t ht hq'
              rw [Set.uIcc_of_ge hgt.le] at ht
              rcases (hS _).1 hq' with h | h | h
              · simp only at h
                have ht' : π / 2 < t := lt_of_le_of_ne ht.1 (Ne.symm h.1.2.2.1)
                linarith [strictAntiOn_f₅.antitoneOn ⟨ht', by linarith [ht.2, hxd.2.1]⟩
                  ⟨hgt, hxd.2.1.le⟩ ht.2, h.2.2]
              · exact hy0 h
              · simp only at h
                linarith [ht.1, pi_pos]
        · -- 曲線より上（または真上に曲線がない）：上へ
          refine NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq' hqx ↦ ?_
          simp only at hqx ⊢
          rcases (hS q).1 hq' with h | h | h
          · rw [hqx] at h
            rw [h.2.2]
            exact lt_of_le_of_ne (not_lt.1 fun h' ↦ hb ⟨h.1, h'⟩)
              fun h' ↦ hc ⟨h.1, h.2.1, h'.symm⟩
          · rw [h]
            exact hyp
          · exact absurd (hqx ▸ h) hx0
  rw [key]
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hx, by rwa [← hvx x hx]⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx, by rwa [hvx x hx]⟩

/-- ∫_0^α f(x) dx = [4sin x + 3log(1 - sin x)]_0^α = 4·(1/4) + 3log(3/4) = 1 + 3log(3/4)
（f(x) = 4cos x + 3(1 - sin x)'/(1 - sin x)）。 -/
theorem integral_f : ∫ x in (0 : ℝ)..arcsin (1 / 4), f x = 1 + 3 * log (3 / 4) := by
  have hα := arcsin_mem
  have hcos : ∀ x ∈ Set.uIcc 0 (arcsin (1 / 4)), cos x ≠ 0 := fun x hx ↦ by
    rw [Set.uIcc_of_le hα.1.le] at hx
    exact (cos_pos_of_mem (by linarith [hx.1, pi_pos]) (by linarith [hx.2, hα.2])).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ 4 * sin x + 3 * log (1 - sin x)) (fun x hx ↦ ?_)
    ((continuousOn_f hcos).intervalIntegrable)]
  · simp only [sin_arcsin (by norm_num : (-1 : ℝ) ≤ 1 / 4) (by norm_num), sin_zero, sub_zero,
      log_one]
    norm_num
  · have hs : 1 - sin x ≠ 0 := (sub_pos.2 (sin_lt_one_of_cos_ne_zero (hcos x hx))).ne'
    have h := ((hasDerivAt_sin x).const_mul 4).add
      ((((hasDerivAt_sin x).const_sub 1).log hs).const_mul 3)
    convert h using 1
    rw [f_eq (hcos x hx)]
    ring

/-- (5) 面積は S = 1 + 3 log(3/4)。 -/
theorem part5 : (volume region).toReal = 1 + 3 * log (3 / 4) := by
  have hα := arcsin_mem
  have hcos : ∀ x ∈ Set.Icc 0 (arcsin (1 / 4)), cos x ≠ 0 := fun x hx ↦
    (cos_pos_of_mem (by linarith [hx.1, pi_pos]) (by linarith [hx.2, hα.2])).ne'
  have hfm : Measurable f := by unfold f; fun_prop
  rw [region_eq, NyushiMath.area_between measurable_const hfm hα.1.le integrableOn_const
    ((continuousOn_f hcos).integrableOn_Icc) fun x hx ↦ ?_]
  · simp only [sub_zero]
    exact integral_f
  · by_cases h : x < arcsin (1 / 4)
    · exact (f_pos_of_lt hx.1 h).le
    · rw [le_antisymm hx.2 (not_lt.1 h), f_arcsin]

/-- cos θ ≠ 0 のとき，方程式 4cos² θ - 3sin θ - 3 - k cos θ = 0 は f(θ) = k と同値（cos θ で割る）。 -/
theorem eq_zero_iff_f_eq {θ k : ℝ} (hc : cos θ ≠ 0) :
    4 * cos θ ^ 2 - 3 * sin θ - 3 - k * cos θ = 0 ↔ f θ = k := by
  have h : f θ - k = (4 * cos θ ^ 2 - 3 * sin θ - 3 - k * cos θ) / cos θ := by
    rw [f]
    field_simp
    ring
  rw [← sub_eq_zero (a := f θ), h, div_eq_zero_iff, or_iff_left hc]

/-- -π < θ < π での方程式の解は，θ = -π/2 と，定義域で f(θ) = k となる θ（θ = π/2 は解でない）。 -/
theorem solutions_eq (k : ℝ) :
    {θ | θ ∈ Set.Ioo (-π) π ∧ 4 * cos θ ^ 2 - 3 * sin θ - 3 - k * cos θ = 0} =
      insert (-(π / 2)) {θ ∈ domain | f θ = k} := by
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨hθ, h⟩
    by_cases h₁ : θ = -(π / 2)
    · exact Or.inl h₁
    by_cases h₂ : θ = π / 2
    · rw [h₂, cos_pi_div_two, sin_pi_div_two] at h
      norm_num at h
    have hd : θ ∈ domain := ⟨hθ.1, hθ.2, h₂, h₁⟩
    exact Or.inr ⟨hd, (eq_zero_iff_f_eq (cos_ne_zero_of_mem_domain hd)).1 h⟩
  · rintro (rfl | ⟨hd, h⟩)
    · refine ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
      rw [cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
      ring
    · exact ⟨⟨hd.1, hd.2.1⟩, (eq_zero_iff_f_eq (cos_ne_zero_of_mem_domain hd)).2 h⟩

/-- f が単射な集合 J で f(θ) = k となる θ の個数は，k が J での f の値域に属せば 1，属さなければ 0。 -/
theorem encard_sep_eq {J : Set ℝ} (hJ : Set.InjOn f J) {k : ℝ} {P : Prop} [Decidable P]
    (hP : k ∈ f '' J ↔ P) : {θ ∈ J | f θ = k}.encard = if P then 1 else 0 := by
  split_ifs with hk
  · obtain ⟨θ₀, hθ₀, rfl⟩ := hP.2 hk
    rw [Set.encard_eq_one]
    exact ⟨θ₀, Set.ext fun θ ↦ ⟨fun ⟨hθ, he⟩ ↦ hJ hθ hθ₀ he, by rintro rfl; exact ⟨hθ₀, rfl⟩⟩⟩
  · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro θ ⟨hθ, rfl⟩
    exact hk (hP.1 ⟨θ, hθ, rfl⟩)

/-- f(-π) = -1。 -/
theorem f_neg_pi : f (-π) = -1 := by
  rw [f, cos_neg, sin_neg, cos_pi, sin_pi]
  norm_num

/-- f(π) = -1。 -/
theorem f_pi : f π = -1 := by
  rw [f, cos_pi, sin_pi]
  norm_num

/-- -π < θ < -π/2 では f(θ) < 0（f(θ) = (4 - 3/(1 - sin θ))cos θ，sin θ < 0，cos θ < 0）。 -/
theorem f_neg_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < -(π / 2)) : f θ < 0 := by
  have hc := cos_neg_of_lt h₁.le h₂
  have hs : sin θ < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) h₁
  rw [f_eq_mul hc.ne]
  refine mul_neg_of_pos_of_neg ?_ hc
  have : 3 / (1 - sin θ) < 3 := (div_lt_iff₀ (by linarith)).2 (by nlinarith)
  linarith

/-- -π/2 < θ < 0 では f(θ) > 0（f(θ) = (4 - 3/(1 - sin θ))cos θ，sin θ < 0，cos θ > 0）。 -/
theorem f_pos_of_mem {θ : ℝ} (h₁ : -(π / 2) < θ) (h₂ : θ < 0) : 0 < f θ := by
  have hc := cos_pos_of_mem h₁ (by linarith [pi_pos])
  have hs : sin θ < 0 := sin_neg_of_neg_of_neg_pi_lt h₂ (by linarith [pi_pos])
  rw [f_eq_mul hc.ne']
  refine mul_pos ?_ hc
  have : 3 / (1 - sin θ) < 3 := (div_lt_iff₀ (by linarith)).2 (by nlinarith)
  linarith

/-- lim_{x→π/2-0} f(x) = -∞（3(sin x + 1) → 6，cos x → +0）。 -/
theorem tendsto_f_left : Tendsto f (𝓝[<] (π / 2)) atBot := by
  have hnum : Tendsto (fun x ↦ 3 * (sin x + 1)) (𝓝[<] (π / 2)) (𝓝 6) := by
    have h : Tendsto (fun x ↦ 3 * (sin x + 1)) (𝓝 (π / 2)) (𝓝 (3 * (sin (π / 2) + 1))) :=
      (by fun_prop : Continuous fun x ↦ 3 * (sin x + 1)).tendsto _
    rw [sin_pi_div_two] at h
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  have hden : Tendsto cos (𝓝[<] (π / 2)) (𝓝 0) := by
    have h := (continuous_cos.tendsto (π / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (π / 2)))
    rwa [cos_pi_div_two] at h
  have hpos : ∀ᶠ x in 𝓝[<] (π / 2), 0 < cos x := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith [pi_pos] : 0 < π / 2)] with x hx
    exact cos_pos_of_mem (by linarith [hx.1, pi_pos]) hx.2
  have h := NyushiMath.tendsto_div_atTop_of_pos_of_pos (by norm_num) hnum hden hpos
  have h4 : Tendsto (fun x ↦ 4 * cos x) (𝓝[<] (π / 2)) (𝓝 0) := by
    simpa using hden.const_mul 4
  exact (h4.add_atBot (tendsto_neg_atTop_atBot.comp h)).congr fun x ↦ by
    simp only [Function.comp_apply, f]
    ring

/-- lim_{x→π/2+0} f(x) = ∞（3(sin x + 1) → 6，cos x → -0）。 -/
theorem tendsto_f_right : Tendsto f (𝓝[>] (π / 2)) atTop := by
  have hnum : Tendsto (fun x ↦ 3 * (sin x + 1)) (𝓝[>] (π / 2)) (𝓝 6) := by
    have h : Tendsto (fun x ↦ 3 * (sin x + 1)) (𝓝 (π / 2)) (𝓝 (3 * (sin (π / 2) + 1))) :=
      (by fun_prop : Continuous fun x ↦ 3 * (sin x + 1)).tendsto _
    rw [sin_pi_div_two] at h
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  have hden : Tendsto cos (𝓝[>] (π / 2)) (𝓝 0) := by
    have h := (continuous_cos.tendsto (π / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (π / 2)))
    rwa [cos_pi_div_two] at h
  have hneg : ∀ᶠ x in 𝓝[>] (π / 2), cos x < 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith [pi_pos] : π / 2 < π)] with x hx
    exact cos_neg_of_gt hx.1 hx.2.le
  have h := NyushiMath.tendsto_div_atBot_of_pos_of_neg (by norm_num) hnum hden hneg
  have h4 : Tendsto (fun x ↦ 4 * cos x) (𝓝[>] (π / 2)) (𝓝 0) := by
    simpa using hden.const_mul 4
  exact (h4.add_atTop (tendsto_neg_atBot_atTop.comp h)).congr fun x ↦ by
    simp only [Function.comp_apply, f]
    ring

/-- -π < θ ≤ -5π/6 での f の値域は -√3 ≤ k < -1（減少，f(-π) = -1，f(-5π/6) = -√3）。 -/
theorem mem_image₁ (k : ℝ) :
    k ∈ f '' Set.Ioc (-π) (-(5 * π / 6)) ↔ -√3 ≤ k ∧ k < -1 := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [← f_neg_five_pi_div_six, ← f_neg_pi]
    exact ⟨strictAntiOn_f₁.antitoneOn ⟨hθ.1.le, hθ.2⟩ ⟨by linarith [pi_pos], le_rfl⟩ hθ.2,
      strictAntiOn_f₁ ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1⟩
  · intro hk
    refine intermediate_value_Ioc' (by linarith [pi_pos])
      (continuousOn_f fun x hx ↦ (cos_neg_of_lt hx.1 (by linarith [hx.2, pi_pos])).ne) ?_
    rw [f_neg_five_pi_div_six, f_neg_pi]
    exact hk

/-- -5π/6 < θ < -π/2 での f の値域は -√3 < k < 0（増加，f(-5π/6) = -√3，x → -π/2 で f → 0）。 -/
theorem mem_image₂ (k : ℝ) :
    k ∈ f '' Set.Ioo (-(5 * π / 6)) (-(π / 2)) ↔ -√3 < k ∧ k < 0 := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [← f_neg_five_pi_div_six]
    exact ⟨strictMonoOn_f₂ ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1,
      f_neg_of_mem (by linarith [hθ.1, pi_pos]) hθ.2⟩
  · rintro ⟨h₁, h₂⟩
    -- (2) より，-π/2 の左の近くに f(b) > k となる b がある
    obtain ⟨b, hbk, hb⟩ := ((part2.mono_left (nhdsLT_le_nhdsNE _)).eventually
      (lt_mem_nhds h₂) |>.and (Ioo_mem_nhdsLT (by linarith [pi_pos] :
        -(5 * π / 6) < -(π / 2)))).exists
    have hsub := intermediate_value_Ioo hb.1.le (continuousOn_f fun x hx ↦
      (cos_neg_of_lt (by linarith [hx.1, pi_pos]) (by linarith [hx.2, hb.2])).ne)
      (show k ∈ Set.Ioo (f (-(5 * π / 6))) (f b) by rw [f_neg_five_pi_div_six]; exact ⟨h₁, hbk⟩)
    exact Set.image_mono (Set.Ioo_subset_Ioo_right hb.2.le) hsub

/-- -π/2 < θ ≤ -π/6 での f の値域は 0 < k ≤ √3（増加，x → -π/2 で f → 0，f(-π/6) = √3）。 -/
theorem mem_image₃ (k : ℝ) :
    k ∈ f '' Set.Ioc (-(π / 2)) (-(π / 6)) ↔ 0 < k ∧ k ≤ √3 := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [← f_neg_pi_div_six]
    exact ⟨f_pos_of_mem hθ.1 (by linarith [hθ.2, pi_pos]),
      strictMonoOn_f₃.monotoneOn hθ ⟨by linarith [pi_pos], le_rfl⟩ hθ.2⟩
  · rintro ⟨h₁, h₂⟩
    -- (2) より，-π/2 の右の近くに f(a) < k となる a がある
    obtain ⟨a, hak, ha⟩ := ((part2.mono_left (nhdsGT_le_nhdsNE _)).eventually
      (gt_mem_nhds h₁) |>.and (Ioo_mem_nhdsGT (by linarith [pi_pos] :
        -(π / 2) < -(π / 6)))).exists
    have hsub := intermediate_value_Ioc ha.2.le (continuousOn_f fun x hx ↦
      (cos_pos_of_mem (by linarith [hx.1, ha.1]) (by linarith [hx.2, pi_pos])).ne')
      (show k ∈ Set.Ioc (f a) (f (-(π / 6))) by rw [f_neg_pi_div_six]; exact ⟨hak, h₂⟩)
    exact Set.image_mono (Set.Ioc_subset_Ioc_left ha.1.le) hsub

/-- -π/6 < θ < π/2 での f の値域は k < √3（減少，f(-π/6) = √3，x → π/2 - 0 で f → -∞）。 -/
theorem mem_image₄ (k : ℝ) : k ∈ f '' Set.Ioo (-(π / 6)) (π / 2) ↔ k < √3 := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [← f_neg_pi_div_six]
    exact strictAntiOn_f₄ ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1
  · intro hk
    -- π/2 の左の近くに f(b) < k となる b がある
    obtain ⟨b, hbk, hb⟩ := (tendsto_f_left.eventually (eventually_lt_atBot k) |>.and
      (Ioo_mem_nhdsLT (by linarith [pi_pos] : -(π / 6) < π / 2))).exists
    have hsub := intermediate_value_Ioo' hb.1.le (continuousOn_f fun x hx ↦
      (cos_pos_of_mem (by linarith [hx.1, pi_pos]) (by linarith [hx.2, hb.2])).ne')
      (show k ∈ Set.Ioo (f b) (f (-(π / 6))) by rw [f_neg_pi_div_six]; exact ⟨hbk, hk⟩)
    exact Set.image_mono (Set.Ioo_subset_Ioo_right hb.2.le) hsub

/-- π/2 < θ < π での f の値域は k > -1（減少，x → π/2 + 0 で f → ∞，f(π) = -1）。 -/
theorem mem_image₅ (k : ℝ) : k ∈ f '' Set.Ioo (π / 2) π ↔ -1 < k := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [← f_pi]
    exact strictAntiOn_f₅ ⟨hθ.1, hθ.2.le⟩ ⟨by linarith [pi_pos], le_rfl⟩ hθ.2
  · intro hk
    -- π/2 の右の近くに f(a) > k となる a がある
    obtain ⟨a, hak, ha⟩ := (tendsto_f_right.eventually (eventually_gt_atTop k) |>.and
      (Ioo_mem_nhdsGT (by linarith [pi_pos] : π / 2 < π))).exists
    have hsub := intermediate_value_Ioo' ha.2.le (continuousOn_f fun x hx ↦
      (cos_neg_of_gt (by linarith [hx.1, ha.1]) hx.2).ne)
      (show k ∈ Set.Ioo (f π) (f a) by rw [f_pi]; exact ⟨hk, hak⟩)
    exact Set.image_mono (Set.Ioo_subset_Ioo_left ha.1.le) hsub

/-- 定義域で f(θ) = k となる θ の個数：定義域を f が単調な5つの区間
(-π, -5π/6]，(-5π/6, -π/2)，(-π/2, -π/6]，(-π/6, π/2)，(π/2, π) に分け，それぞれで解は
k がその区間での値域に属するとき1個，属さないとき0個。 -/
theorem encard_sep_domain (k : ℝ) :
    {θ ∈ domain | f θ = k}.encard =
      (if -√3 ≤ k ∧ k < -1 then 1 else 0) + (if -√3 < k ∧ k < 0 then 1 else 0) +
        (if 0 < k ∧ k ≤ √3 then 1 else 0) + (if k < √3 then 1 else 0) +
          (if -1 < k then 1 else 0) := by
  have hsplit : {θ ∈ domain | f θ = k} =
      {θ ∈ Set.Ioc (-π) (-(5 * π / 6)) | f θ = k} ∪
        {θ ∈ Set.Ioo (-(5 * π / 6)) (-(π / 2)) | f θ = k} ∪
        {θ ∈ Set.Ioc (-(π / 2)) (-(π / 6)) | f θ = k} ∪
        {θ ∈ Set.Ioo (-(π / 6)) (π / 2) | f θ = k} ∪ {θ ∈ Set.Ioo (π / 2) π | f θ = k} := by
    ext θ
    simp only [domain, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h₁, h₂, h₃, h₄⟩, h⟩
      rcases le_or_gt θ (-(5 * π / 6)) with h₅ | h₅
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨h₁, h₅⟩, h⟩)))
      rcases lt_or_gt_of_ne h₄ with h₆ | h₆
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h₅, h₆⟩, h⟩)))
      rcases le_or_gt θ (-(π / 6)) with h₇ | h₇
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h₆, h₇⟩, h⟩))
      rcases lt_or_gt_of_ne h₃ with h₈ | h₈
      · exact Or.inl (Or.inr ⟨⟨h₇, h₈⟩, h⟩)
      · exact Or.inr ⟨⟨h₈, h₂⟩, h⟩
    · rintro ((((⟨⟨h₁, h₂⟩, h⟩ | ⟨⟨h₁, h₂⟩, h⟩) | ⟨⟨h₁, h₂⟩, h⟩) | ⟨⟨h₁, h₂⟩, h⟩) |
        ⟨⟨h₁, h₂⟩, h⟩) <;>
        exact ⟨⟨by linarith [pi_pos], by linarith [pi_pos], by linarith [pi_pos],
          by linarith [pi_pos]⟩, h⟩
  have hd : ∀ {s t : Set ℝ}, (∀ θ ∈ s, ∀ θ' ∈ t, θ < θ') → Disjoint s t := fun h ↦
    Set.disjoint_left.2 fun θ hs ht ↦ (h θ hs θ ht).false
  rw [hsplit, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq,
    encard_sep_eq (strictAntiOn_f₁.injOn.mono Set.Ioc_subset_Icc_self) (mem_image₁ k),
    encard_sep_eq (strictMonoOn_f₂.injOn.mono Set.Ioo_subset_Ico_self) (mem_image₂ k),
    encard_sep_eq strictMonoOn_f₃.injOn (mem_image₃ k),
    encard_sep_eq (strictAntiOn_f₄.injOn.mono Set.Ioo_subset_Ico_self) (mem_image₄ k),
    encard_sep_eq (strictAntiOn_f₅.injOn.mono Set.Ioo_subset_Ioc_self) (mem_image₅ k)]
  -- 5つの区間は左から順に並んでいるので，互いに交わらない
  all_goals
    try simp only [Set.disjoint_union_left]
    try and_intros
  all_goals
    exact hd fun θ hθ θ' hθ' ↦ by linarith [hθ.1.1, hθ.1.2, hθ'.1.1, hθ'.1.2, pi_pos]

/-- (6) 方程式 4cos²θ - 3sin θ - 3 - k cos θ = 0 が -π < θ < π の範囲に異なる4個の実数解をもつ
のは，-√3 < k < -1，-1 < k < 0，0 < k < √3 のいずれかのとき。 -/
theorem part6 (k : ℝ) :
    {θ | θ ∈ Set.Ioo (-π) π ∧ 4 * cos θ ^ 2 - 3 * sin θ - 3 - k * cos θ = 0}.encard = 4 ↔
      k ∈ Set.Ioo (-√3) (-1) ∪ Set.Ioo (-1) 0 ∪ Set.Ioo 0 √3 := by
  have hn : -(π / 2) ∉ {θ ∈ domain | f θ = k} := fun h ↦ h.1.2.2.2 rfl
  rw [solutions_eq, Set.encard_insert_of_notMem hn, encard_sep_domain]
  have h₃ : 1 < √3 := by
    rw [show (1 : ℝ) = √1 by rw [Real.sqrt_one]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simp only [Set.mem_union, Set.mem_Ioo]
  -- k と -√3，-1，0，√3 の大小で場合を分け，5つの区間の解の個数を数える
  rcases lt_trichotomy k (-√3) with hk | hk | hk
  · -- k < -√3：(-π/6, π/2) の1個
    rw [ite_eq_right (show ¬(-√3 ≤ k ∧ k < -1) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_right (show ¬(-√3 < k ∧ k < 0) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_right (show ¬(0 < k ∧ k ≤ √3) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_left (show k < √3 by linarith),
      ite_eq_right (show ¬(-1 < k) by linarith)]
    norm_num
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro <;> linarith
  · -- k = -√3：(-π, -5π/6]，(-π/6, π/2) の2個
    rw [ite_eq_left (show -√3 ≤ k ∧ k < -1 by constructor <;> linarith),
      ite_eq_right (show ¬(-√3 < k ∧ k < 0) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_right (show ¬(0 < k ∧ k ≤ √3) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_left (show k < √3 by linarith),
      ite_eq_right (show ¬(-1 < k) by linarith)]
    norm_num
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro <;> linarith
  rcases lt_trichotomy k (-1) with hk' | hk' | hk'
  · -- -√3 < k < -1：(-π, -5π/6]，(-5π/6, -π/2)，(-π/6, π/2) の3個
    rw [ite_eq_left (show -√3 ≤ k ∧ k < -1 by constructor <;> linarith),
      ite_eq_left (show -√3 < k ∧ k < 0 by constructor <;> linarith),
      ite_eq_right (show ¬(0 < k ∧ k ≤ √3) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_left (show k < √3 by linarith),
      ite_eq_right (show ¬(-1 < k) by linarith)]
    norm_num
    left; left; constructor <;> linarith
  · -- k = -1：(-5π/6, -π/2)，(-π/6, π/2) の2個
    rw [ite_eq_right (show ¬(-√3 ≤ k ∧ k < -1) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_left (show -√3 < k ∧ k < 0 by constructor <;> linarith),
      ite_eq_right (show ¬(0 < k ∧ k ≤ √3) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_left (show k < √3 by linarith),
      ite_eq_right (show ¬(-1 < k) by linarith)]
    norm_num
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro <;> linarith
  rcases lt_trichotomy k 0 with hk'' | hk'' | hk''
  · -- -1 < k < 0：(-5π/6, -π/2)，(-π/6, π/2)，(π/2, π) の3個
    rw [ite_eq_right (show ¬(-√3 ≤ k ∧ k < -1) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_left (show -√3 < k ∧ k < 0 by constructor <;> linarith),
      ite_eq_right (show ¬(0 < k ∧ k ≤ √3) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_left (show k < √3 by linarith),
      ite_eq_left (show -1 < k by linarith)]
    norm_num
    left; right; constructor <;> linarith
  · -- k = 0：(-π/6, π/2)，(π/2, π) の2個
    rw [ite_eq_right (show ¬(-√3 ≤ k ∧ k < -1) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_right (show ¬(-√3 < k ∧ k < 0) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_right (show ¬(0 < k ∧ k ≤ √3) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_left (show k < √3 by linarith),
      ite_eq_left (show -1 < k by linarith)]
    norm_num
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro <;> linarith
  rcases lt_trichotomy k √3 with hk''' | hk''' | hk'''
  · -- 0 < k < √3：(-π/2, -π/6]，(-π/6, π/2)，(π/2, π) の3個
    rw [ite_eq_right (show ¬(-√3 ≤ k ∧ k < -1) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_right (show ¬(-√3 < k ∧ k < 0) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_left (show 0 < k ∧ k ≤ √3 by constructor <;> linarith),
      ite_eq_left (show k < √3 by linarith),
      ite_eq_left (show -1 < k by linarith)]
    norm_num
    right; constructor <;> linarith
  · -- k = √3：(-π/2, -π/6]，(π/2, π) の2個
    rw [ite_eq_right (show ¬(-√3 ≤ k ∧ k < -1) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_right (show ¬(-√3 < k ∧ k < 0) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_left (show 0 < k ∧ k ≤ √3 by constructor <;> linarith),
      ite_eq_right (show ¬(k < √3) by linarith),
      ite_eq_left (show -1 < k by linarith)]
    norm_num
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro <;> linarith
  · -- k > √3：(π/2, π) の1個
    rw [ite_eq_right (show ¬(-√3 ≤ k ∧ k < -1) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_right (show ¬(-√3 < k ∧ k < 0) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_right (show ¬(0 < k ∧ k ≤ √3) from fun h ↦ by linarith [h.1, h.2]),
      ite_eq_right (show ¬(k < √3) by linarith),
      ite_eq_left (show -1 < k by linarith)]
    norm_num
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro <;> linarith

namespace Alt.LHopital

/-- (2) 別解（ロピタルの定理）：lim_{x→-π/2} f(x) = 0。(sin x + 1)/cos x は 0/0 の形で，分子・分母の
導関数の比 cos x/(-sin x) → 0/1 = 0 なので (sin x + 1)/cos x → 0，よって f(x) → 4·0 - 3·0 = 0。 -/
theorem part2 : Tendsto f (𝓝[≠] (-(π / 2))) (𝓝 0) := by
  have hnum : Tendsto (fun x ↦ sin x + 1) (𝓝[≠] (-(π / 2))) (𝓝 0) := by
    have h : Tendsto (fun x ↦ sin x + 1) (𝓝 (-(π / 2))) (𝓝 (sin (-(π / 2)) + 1)) :=
      (by fun_prop : Continuous fun x ↦ sin x + 1).tendsto _
    rw [sin_neg, sin_pi_div_two, neg_add_cancel] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hden : Tendsto cos (𝓝[≠] (-(π / 2))) (𝓝 0) := by
    have h := continuous_cos.tendsto (-(π / 2))
    rw [cos_neg, cos_pi_div_two] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hs : -sin (-(π / 2)) ≠ 0 := by
    rw [sin_neg, sin_pi_div_two]
    norm_num
  have hdiv : Tendsto (fun x ↦ cos x / -sin x) (𝓝[≠] (-(π / 2))) (𝓝 0) := by
    have h : Tendsto (fun x ↦ cos x / -sin x) (𝓝 (-(π / 2)))
        (𝓝 (cos (-(π / 2)) / -sin (-(π / 2)))) :=
      (continuous_cos.continuousAt.div continuous_sin.neg.continuousAt hs).tendsto
    rw [cos_neg, cos_pi_div_two, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsin : ∀ᶠ x in 𝓝[≠] (-(π / 2)), -sin x ≠ 0 :=
    nhdsWithin_le_nhds ((continuous_sin.neg.tendsto (-(π / 2))).eventually_ne hs)
  have hq := HasDerivAt.lhopital_zero_nhdsNE
    (Eventually.of_forall fun x ↦ (hasDerivAt_sin x).add_const 1)
    (Eventually.of_forall fun x ↦ hasDerivAt_cos x) hsin hnum hden hdiv
  have h4 : Tendsto (fun x ↦ 4 * cos x) (𝓝[≠] (-(π / 2))) (𝓝 0) := by
    simpa using hden.const_mul 4
  have h := h4.sub (hq.const_mul 3)
  rw [mul_zero, sub_zero] at h
  refine h.congr fun x ↦ ?_
  simp only [f]
  ring

end Alt.LHopital

end NyushiMath.UEC.Y2025.LateScience.Problem01
