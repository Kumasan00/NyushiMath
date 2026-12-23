module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 浜松医科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2026/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2026.Medicine.Problem01

open MeasureTheory

/-- 曲線 y = e^(-x)。 -/
def expCurve : Set (ℝ × ℝ) := {p | p.2 = Real.exp (-p.1)}

/-- 曲線 y = -log x（x > 0）。 -/
def logCurve : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = -Real.log p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- 境界になる曲線・直線の和集合：y = e^(-x)，y = -log x，x 軸，y 軸。 -/
def boundary : Set (ℝ × ℝ) := expCurve ∪ logCurve ∪ xAxis ∪ yAxis

/-- (3) の対象：y = e^(-x)，y = -log x，x 軸および y 軸で囲まれた部分。どの境界の上にもない点の
うち，境界を横切らずに行ける範囲（境界の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary ∧ Bornology.IsBounded (connectedComponentIn boundaryᶜ p)}

/-- f(x) = e^(-x) - x は単調減少（f'(x) = -e^(-x) - 1 < 0）。 -/
theorem strictAnti_exp_neg_sub : StrictAnti fun x : ℝ ↦ Real.exp (-x) - x := by
  refine strictAnti_of_hasDerivAt_neg (f' := fun x ↦ Real.exp (-x) * (-1) - 1) (fun x ↦ ?_)
    fun x ↦ ?_
  · exact (hasDerivAt_neg x).exp.sub (hasDerivAt_id x)
  · linarith [Real.exp_pos (-x)]

/-- (1) 方程式 e^(-x) = x はただ1つの解をもつ。 -/
theorem part1 : ∃! x : ℝ, Real.exp (-x) = x := by
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' (f := fun x : ℝ ↦ Real.exp (-x) - x)
    zero_le_one (by fun_prop) (show (0 : ℝ) ∈ Set.Icc (Real.exp (-1) - 1) (Real.exp (-0) - 0) by
      constructor
      · linarith
      · simp)
  refine ⟨c, sub_eq_zero.1 hc, fun y hy ↦ strictAnti_exp_neg_sub.injective ?_⟩
  exact (sub_eq_zero.2 hy).trans hc.symm

/-- (1) の解 α は 0 < α < 1 を満たす。 -/
theorem root_mem_Ioo {α : ℝ} (hα : Real.exp (-α) = α) : α ∈ Set.Ioo 0 1 := by
  have h0 : 0 < α := hα ▸ Real.exp_pos (-α)
  have h1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact ⟨h0, by linarith⟩

/-- (1) の解 α について -log α = α（2曲線 y = e^(-x)，y = -log x は点 (α, α) で交わる）。 -/
theorem neg_log_root {α : ℝ} (hα : Real.exp (-α) = α) : -Real.log α = α := by
  have h := Real.log_exp (-α)
  rw [hα] at h
  linarith

/-- g(x) = e^(-x) + log x は x > 0 で単調増加（e^x > x より g'(x) = 1/x - 1/e^x > 0）。 -/
theorem strictMonoOn_exp_neg_add_log :
    StrictMonoOn (fun x : ℝ ↦ Real.exp (-x) + Real.log x) (Set.Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ ↦ Real.exp (-x) + Real.log x) (Real.exp (-x) * (-1) + x⁻¹) x :=
    (hasDerivAt_neg x).exp.add (Real.hasDerivAt_log hx.ne')
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hx' : 0 < x := hx
  have hlt : x < Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [(hd x hx).deriv, Real.exp_neg]
  linarith [inv_strictAnti₀ hx' hlt]

/-- (2) (1) の解を α とする。x > α のとき，e^(-x) > -log x。 -/
theorem part2 {α : ℝ} (hα : Real.exp (-α) = α) {x : ℝ} (hx : α < x) :
    Real.exp (-x) > -Real.log x := by
  have h0 := (root_mem_Ioo hα).1
  have h := strictMonoOn_exp_neg_add_log h0 (h0.trans hx) hx
  simp only at h
  linarith [neg_log_root hα]

/-- 0 < x < α のとき，e^(-x) < -log x。 -/
theorem exp_neg_lt_neg_log {α : ℝ} (hα : Real.exp (-α) = α) {x : ℝ} (h0 : 0 < x) (hx : x < α) :
    Real.exp (-x) < -Real.log x := by
  have h := strictMonoOn_exp_neg_add_log h0 (h0.trans hx) hx
  simp only at h
  linarith [neg_log_root hα]

/-- 囲まれた部分の上端：x ≦ α では y = e^(-x)，x > α では y = -log x。 -/
noncomputable def upper (α x : ℝ) : ℝ := if x ≤ α then Real.exp (-x) else -Real.log x

/-- x ≧ α では，上端は y = -log x（x = α では2曲線が交わる）。 -/
theorem upper_of_ge {α : ℝ} (hα : Real.exp (-α) = α) {x : ℝ} (hx : α ≤ x) :
    upper α x = -Real.log x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [upper, ite_eq_left le_rfl, hα, neg_log_root hα]
  · rw [upper, ite_eq_right hx.not_ge]

/-- x > 0 では，上端より下にあることは2曲線 y = e^(-x)，y = -log x の両方より下にあること。 -/
theorem lt_upper_iff {α : ℝ} (hα : Real.exp (-α) = α) {x y : ℝ} (h0 : 0 < x) :
    y < upper α x ↔ y < Real.exp (-x) ∧ y < -Real.log x := by
  rcases lt_or_ge x α with hx | hx
  · rw [upper, ite_eq_left hx.le]
    exact ⟨fun h ↦ ⟨h, h.trans (exp_neg_lt_neg_log hα h0 hx)⟩, And.left⟩
  · rw [upper_of_ge hα hx]
    refine ⟨fun h ↦ ⟨h.trans_le ?_, h⟩, And.right⟩
    rcases hx.eq_or_lt with rfl | hx
    · rw [hα, neg_log_root hα]
    · exact (part2 hα hx).le

/-- 上端は 0 ≦ x ≦ 1 で連続。 -/
theorem continuousOn_upper {α : ℝ} (hα : Real.exp (-α) = α) :
    ContinuousOn (upper α) (Set.Icc 0 1) := by
  obtain ⟨h0, h1⟩ := root_mem_Ioo hα
  rw [← Set.Icc_union_Icc_eq_Icc h0.le h1.le]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact ContinuousOn.congr (f := fun x ↦ Real.exp (-x)) (by fun_prop)
      fun x hx ↦ ite_eq_left hx.2
  · refine ContinuousOn.congr (f := fun x ↦ -Real.log x) ?_ fun x hx ↦ upper_of_ge hα hx.1
    exact (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc α 1) ↦ (h0.trans_le hx.1).ne').neg

/-- 0 < x < 1 で上端は x 軸より上にある。 -/
theorem upper_pos {α : ℝ} (hα : Real.exp (-α) = α) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < upper α x :=
  (lt_upper_iff hα hx.1).2 ⟨Real.exp_pos _, neg_pos.2 (Real.log_neg hx.1 hx.2)⟩

/-- 2曲線の間 -log x < y < e^(-x)（x, y > 0）の点は，点 (x + t, y e^(-t))（t ≧ 0）と動いても
2曲線の間にある。 -/
theorem between_curves_path {x y t : ℝ} (hx : 0 < x) (h₁ : -Real.log x < y)
    (h₂ : y < Real.exp (-x)) (ht : 0 ≤ t) :
    -Real.log (x + t) < y * Real.exp (-t) ∧ y * Real.exp (-t) < Real.exp (-(x + t)) := by
  have he : Real.exp (-(x + t)) = Real.exp (-x) * Real.exp (-t) := by
    rw [← Real.exp_add]
    ring_nf
  have hmono := strictMonoOn_exp_neg_add_log.monotoneOn (Set.mem_Ioi.2 hx)
    (Set.mem_Ioi.2 (by linarith : 0 < x + t)) (by linarith : x ≤ x + t)
  simp only [he] at hmono
  have ht1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨?_, he ▸ mul_lt_mul_of_pos_right h₂ (Real.exp_pos _)⟩
  linarith [mul_nonneg (sub_nonneg.2 h₂.le) (sub_nonneg.2 ht1)]

/-- 第1象限で y = -log x の上側，y = e^(-x) の下側にある点を含む連結成分は有界でない
（2曲線の間を通って右へ遠くへ行ける）。 -/
theorem not_isBounded_of_log_lt_of_lt_exp {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2)
    (h₁ : -Real.log p.1 < p.2) (h₂ : p.2 < Real.exp (-p.1)) :
    ¬ Bornology.IsBounded (connectedComponentIn boundaryᶜ p) := by
  refine NyushiMath.not_isBounded_connectedComponentIn_of_path
    (fun t ↦ (p.1 + t, p.2 * Real.exp (-t))) (by fun_prop) (by simp) (fun t ht ↦ ?_)
    fun C ↦ ⟨|C|, abs_nonneg C, Or.inl ?_⟩
  · obtain ⟨h₃, h₄⟩ := between_curves_path hx h₁ h₂ ht
    rintro (((h | ⟨-, h⟩) | h) | h)
    · exact h₄.ne h
    · exact h₃.ne' h
    · exact (mul_pos hy (Real.exp_pos _)).ne' h
    · exact (by linarith : 0 < p.1 + t).ne' h
  · have := le_abs_self (p.1 + |C|)
    simp only
    linarith [le_abs_self C]

/-- 第1象限で y = e^(-x) の上側，y = -log x の下側にある点を含む連結成分は有界でない
（2曲線の間を通って上へ遠くへ行ける。2曲線は直線 y = x について対称）。 -/
theorem not_isBounded_of_exp_lt_of_lt_log {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2)
    (h₁ : Real.exp (-p.1) < p.2) (h₂ : p.2 < -Real.log p.1) :
    ¬ Bornology.IsBounded (connectedComponentIn boundaryᶜ p) := by
  refine NyushiMath.not_isBounded_connectedComponentIn_of_path
    (fun t ↦ (p.1 * Real.exp (-t), p.2 + t)) (by fun_prop) (by simp) (fun t ht ↦ ?_)
    fun C ↦ ⟨|C|, abs_nonneg C, Or.inr ?_⟩
  · have h₁' : -Real.log p.2 < p.1 := by linarith [(Real.lt_log_iff_exp_lt hy).2 h₁]
    have h₂' : p.1 < Real.exp (-p.2) := (Real.log_lt_iff_lt_exp hx).1 (by linarith)
    obtain ⟨h₃, h₄⟩ := between_curves_path hy h₁' h₂' ht
    have hx' : 0 < p.1 * Real.exp (-t) := mul_pos hx (Real.exp_pos _)
    have hy' : 0 < p.2 + t := by linarith
    rintro (((h | ⟨-, h⟩) | h) | h)
    · have h' : p.2 + t = Real.exp (-(p.1 * Real.exp (-t))) := h
      rw [h', Real.log_exp] at h₃
      linarith
    · have h' : p.2 + t = -Real.log (p.1 * Real.exp (-t)) := h
      rw [h', neg_neg, Real.exp_log hx'] at h₄
      exact h₄.false
    · exact hy'.ne' h
    · exact hx'.ne' h
  · have := le_abs_self (p.2 + |C|)
    simp only
    linarith [le_abs_self C]

/-- y 軸の左側にある点を含む連結成分は有界でない（曲線 y = e^(-x) より上なら上へ，x 軸より下なら
下へ，その間なら左へ遠くへ行ける）。 -/
theorem not_isBounded_of_left {p : ℝ × ℝ} (hp : p ∉ boundary) (hx : p.1 < 0) :
    ¬ Bornology.IsBounded (connectedComponentIn boundaryᶜ p) := by
  have he : p.2 ≠ Real.exp (-p.1) := fun h ↦ hp (Or.inl (Or.inl (Or.inl h)))
  have h0 : p.2 ≠ 0 := fun h ↦ hp (Or.inl (Or.inr h))
  rcases lt_or_gt_of_ne h0 with hy | hy
  · refine NyushiMath.not_isBounded_connectedComponentIn_of_below ?_
    rintro q (((h | ⟨h, -⟩) | h) | h) hq
    · exact hy.trans (h ▸ Real.exp_pos _)
    · linarith
    · exact hy.trans_eq h.symm
    · exact absurd (hq ▸ h : p.1 = 0) hx.ne
  rcases lt_or_gt_of_ne he with hy' | hy'
  · refine NyushiMath.not_isBounded_connectedComponentIn_of_left ?_
    rintro q (((h | ⟨h, -⟩) | h) | h) hq
    · have h' : q.2 = Real.exp (-q.1) := h
      rw [← hq, h', Real.exp_lt_exp] at hy'
      linarith
    · linarith
    · exact absurd (hq ▸ h : p.2 = 0) h0
    · exact hx.trans_eq h.symm
  · refine NyushiMath.not_isBounded_connectedComponentIn_of_above ?_
    rintro q (((h | ⟨h, -⟩) | h) | h) hq
    · have h' : q.2 = Real.exp (-q.1) := h
      rwa [h', hq]
    · linarith
    · exact hy.trans_eq' (Eq.symm h)
    · exact absurd (hq ▸ h : p.1 = 0) hx.ne

/-- 第4象限の点を含む連結成分は有界でない（曲線 y = -log x より下なら下へ，上なら右へ遠くへ
行ける）。 -/
theorem not_isBounded_of_lower_right {p : ℝ × ℝ} (hp : p ∉ boundary) (hx : 0 < p.1)
    (hy : p.2 < 0) : ¬ Bornology.IsBounded (connectedComponentIn boundaryᶜ p) := by
  have hl : p.2 ≠ -Real.log p.1 := fun h ↦ hp (Or.inl (Or.inl (Or.inr ⟨hx, h⟩)))
  rcases lt_or_gt_of_ne hl with hy' | hy'
  · refine NyushiMath.not_isBounded_connectedComponentIn_of_below ?_
    rintro q (((h | ⟨-, h⟩) | h) | h) hq
    · exact hy.trans (h ▸ Real.exp_pos _)
    · rwa [h, hq]
    · exact hy.trans_eq h.symm
    · exact absurd (hq ▸ h : p.1 = 0) hx.ne'
  · refine NyushiMath.not_isBounded_connectedComponentIn_of_right ?_
    rintro q (((h | ⟨h0, h⟩) | h) | h) hq
    · have h' : q.2 = Real.exp (-q.1) := h
      linarith [Real.exp_pos (-q.1)]
    · exact (Real.log_lt_log_iff h0 hx).1 (by linarith)
    · exact absurd (hq ▸ h : p.2 = 0) hy.ne
    · exact hx.trans_eq' (Eq.symm h)

/-- 第1象限の点のうち，2曲線の少なくとも一方より上にあるものを含む連結成分は有界でない（両方より
上なら上へ，2曲線の間なら2曲線の間を通って遠くへ行ける）。 -/
theorem not_isBounded_of_upper_right {p : ℝ × ℝ} (hp : p ∉ boundary) (hx : 0 < p.1)
    (hy : 0 < p.2) (h : ¬ (p.2 < Real.exp (-p.1) ∧ p.2 < -Real.log p.1)) :
    ¬ Bornology.IsBounded (connectedComponentIn boundaryᶜ p) := by
  have he : p.2 ≠ Real.exp (-p.1) := fun h ↦ hp (Or.inl (Or.inl (Or.inl h)))
  have hl : p.2 ≠ -Real.log p.1 := fun h ↦ hp (Or.inl (Or.inl (Or.inr ⟨hx, h⟩)))
  rcases lt_or_gt_of_ne he with he | he <;> rcases lt_or_gt_of_ne hl with hl | hl
  · exact absurd ⟨he, hl⟩ h
  · exact not_isBounded_of_log_lt_of_lt_exp hx hy hl he
  · exact not_isBounded_of_exp_lt_of_lt_log hx hy he hl
  · refine NyushiMath.not_isBounded_connectedComponentIn_of_above ?_
    rintro q (((h | ⟨-, h⟩) | h) | h) hq
    · have h' : q.2 = Real.exp (-q.1) := h
      rwa [h', hq]
    · rwa [h, hq]
    · exact hy.trans_eq' (Eq.symm h)
    · exact absurd (hq ▸ h : p.1 = 0) hx.ne'

/-- 囲まれた部分は，0 ≦ x ≦ 1 で x 軸と上端の間の部分。 -/
theorem region_eq_between {α : ℝ} (hα : Real.exp (-α) = α) :
    region = {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 (upper α p.1)} := by
  refine NyushiMath.closure_enclosed_eq_between (u := fun _ ↦ 0) continuousOn_const
    (continuousOn_upper hα) one_pos (fun x hx ↦ upper_pos hα hx) ?_ ?_ ?_
  · rintro p ⟨hx, hy, hy'⟩ hp
    obtain ⟨he, hl⟩ := (lt_upper_iff hα hx.1).1 hy'
    rcases hp with ((h | ⟨-, h⟩) | h) | h
    · exact he.ne h
    · exact hl.ne h
    · exact hy.ne' h
    · exact hx.1.ne' h
  · rintro p hx hy hp
    have hx0 : 0 < p.1 := hx.1.lt_of_ne fun h ↦ hp (Or.inr h.symm)
    have hy0 : 0 < p.2 := hy.1.lt_of_ne fun h ↦ hp (Or.inl (Or.inr h.symm))
    have hu : p.2 ≠ upper α p.1 := by
      rcases le_total p.1 α with h | h
      · rw [upper, ite_eq_left h]
        exact fun h ↦ hp (Or.inl (Or.inl (Or.inl h)))
      · rw [upper_of_ge hα h]
        exact fun h ↦ hp (Or.inl (Or.inl (Or.inr ⟨hx0, h⟩)))
    have hyu := hy.2.lt_of_ne hu
    have hlog : Real.log p.1 < 0 := by linarith [((lt_upper_iff hα hx0).1 hyu).2]
    exact ⟨⟨hx0, (Real.log_neg_iff hx0).1 hlog⟩, hy0, hyu⟩
  · intro p hp hR
    have hx : p.1 ≠ 0 := fun h ↦ hp (Or.inr h)
    have hy : p.2 ≠ 0 := fun h ↦ hp (Or.inl (Or.inr h))
    rcases lt_or_gt_of_ne hx with hx | hx
    · exact not_isBounded_of_left hp hx
    rcases lt_or_gt_of_ne hy with hy | hy
    · exact not_isBounded_of_lower_right hp hx hy
    refine not_isBounded_of_upper_right hp hx hy fun h ↦ hR ?_
    exact ⟨⟨hx, (Real.log_neg_iff hx).1 (by linarith [h.2])⟩, hy, (lt_upper_iff hα hx).2 h⟩

/-- 囲まれた部分を x = α で分けて，2曲線 y = e^(-x)，y = -log x で表す。 -/
theorem region_eq_union {α : ℝ} (hα : Real.exp (-α) = α) :
    region = {p | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc 0 (Real.exp (-p.1))} ∪
        {p | p.1 ∈ Set.Icc α 1 ∧ p.2 ∈ Set.Icc 0 (-Real.log p.1)} := by
  obtain ⟨h0, h1⟩ := root_mem_Ioo hα
  rw [region_eq_between hα]
  ext p
  constructor
  · rintro ⟨hx, hy⟩
    rcases le_total p.1 α with h | h
    · rw [upper, ite_eq_left h] at hy
      exact Or.inl ⟨⟨hx.1, h⟩, hy⟩
    · rw [upper_of_ge hα h] at hy
      exact Or.inr ⟨⟨h, hx.2⟩, hy⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · refine ⟨⟨hx.1, hx.2.trans h1.le⟩, ?_⟩
      rwa [upper, ite_eq_left hx.2]
    · refine ⟨⟨h0.le.trans hx.1, hx.2⟩, ?_⟩
      rwa [upper_of_ge hα hx.1]

/-- ∫_0^α e^(-x) dx = 1 - α。 -/
theorem integral_exp_part {α : ℝ} (hα : Real.exp (-α) = α) :
    ∫ x in (0 : ℝ)..α, Real.exp (-x) = 1 - α := by
  rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp, neg_zero, Real.exp_zero, hα]

/-- ∫_α^1 (-log x) dx = 1 - α - α²。 -/
theorem integral_log_part {α : ℝ} (hα : Real.exp (-α) = α) :
    ∫ x in α..1, -Real.log x = 1 - α - α ^ 2 := by
  have h := neg_log_root hα
  rw [intervalIntegral.integral_neg, integral_log, Real.log_one,
    show Real.log α = -α by linarith]
  ring

/-- 囲まれた部分の面積は ∫_0^α e^(-x) dx + ∫_α^1 (-log x) dx。 -/
theorem area_region {α : ℝ} (hα : Real.exp (-α) = α) :
    (volume region).toReal =
      (∫ x in (0 : ℝ)..α, Real.exp (-x)) + ∫ x in α..1, -Real.log x := by
  obtain ⟨h0, h1⟩ := root_mem_Ioo hα
  have hc := continuousOn_upper hα
  have hc₁ : ContinuousOn (upper α) (Set.uIcc 0 α) := by
    rw [Set.uIcc_of_le h0.le]
    exact hc.mono (Set.Icc_subset_Icc_right h1.le)
  have hc₂ : ContinuousOn (upper α) (Set.uIcc α 1) := by
    rw [Set.uIcc_of_le h1.le]
    exact hc.mono (Set.Icc_subset_Icc_left h0.le)
  have hnn (x : ℝ) (hx : x ∈ Set.Icc 0 1) : 0 ≤ upper α x := by
    rcases le_total x α with h | h
    · rw [upper, ite_eq_left h]
      positivity
    · rw [upper_of_ge hα h]
      exact neg_nonneg.2 (Real.log_nonpos hx.1 hx.2)
  rw [region_eq_between hα, NyushiMath.area_between zero_le_one
    continuousOn_const.integrableOn_Icc hc.integrableOn_Icc hnn]
  simp only [sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hc₁.intervalIntegrable
    hc₂.intervalIntegrable]
  congr 1
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le h0.le] at hx
    exact ite_eq_left hx.2
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le h1.le] at hx
    exact upper_of_ge hα hx.1

/-- (3) 囲まれた部分は，0 ≦ x ≦ α で 0 ≦ y ≦ e^(-x)，α ≦ x ≦ 1 で 0 ≦ y ≦ -log x の部分であり，
その面積は -α² - 2α + 2。 -/
theorem part3 {α : ℝ} (hα : Real.exp (-α) = α) :
    region = {p | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc 0 (Real.exp (-p.1))} ∪
        {p | p.1 ∈ Set.Icc α 1 ∧ p.2 ∈ Set.Icc 0 (-Real.log p.1)} ∧
      (volume region).toReal = -α ^ 2 - 2 * α + 2 := by
  refine ⟨region_eq_union hα, ?_⟩
  rw [area_region hα, integral_exp_part hα, integral_log_part hα]
  ring

/-- 下に凸な曲線 y = f(x) は，a < x < b で両端を結ぶ線分より下にあるので，∫_a^b f(x) dx は
台形の面積 (f(a) + f(b))(b - a)/2 より小さい。 -/
theorem integral_lt_trapezoid {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictConvexOn ℝ (Set.Icc a b) f) (hc : ContinuousOn f (Set.Icc a b)) :
    ∫ x in a..b, f x < (f a + f b) * (b - a) / 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hchord (x : ℝ) (hx : x ∈ Set.Ioo a b) :
      f x < (f b - f a) / (b - a) * (x - a) + f a := by
    have h := hf.2 (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le) hab.ne
      (div_pos (sub_pos.2 hx.2) hba) (div_pos (sub_pos.2 hx.1) hba)
      (by field_simp; ring)
    simp only [smul_eq_mul] at h
    have hx' : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
      field_simp
      ring
    rw [hx'] at h
    refine h.trans_eq ?_
    field_simp
    ring
  have hle (x : ℝ) (hx : x ∈ Set.Ioc a b) :
      f x ≤ (f b - f a) / (b - a) * (x - a) + f a := by
    rcases hx.2.eq_or_lt with rfl | hxb
    · rw [div_mul_cancel₀ _ hba.ne']
      linarith
    · exact (hchord x ⟨hx.1, hxb⟩).le
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  refine (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab hc
    (by fun_prop) hle ⟨_, Set.Ioo_subset_Icc_self hmid, hchord _ hmid⟩).trans_eq ?_
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- 曲線 y = e^(-x) は下に凸。 -/
theorem strictConvexOn_exp_neg : StrictConvexOn ℝ Set.univ fun x : ℝ ↦ Real.exp (-x) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have h := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y))
    (neg_injective.ne hxy) ha hb hab
  convert h using 2
  simp only [smul_eq_mul]
  ring

/-- P(1, 0)，Q(0, 1)，R(α, α) とおく。2曲線は下に凸で，それぞれ線分 QR，RP より下にあるので，
囲まれた部分の面積は四角形 OPRQ の面積 α より小さい：-α² - 2α + 2 < α。 -/
theorem area_lt_quadrilateral {α : ℝ} (hα : Real.exp (-α) = α) : -α ^ 2 - 2 * α + 2 < α := by
  obtain ⟨h0, h1⟩ := root_mem_Ioo hα
  have he := integral_lt_trapezoid h0
    (strictConvexOn_exp_neg.subset (Set.subset_univ _) (convex_Icc 0 α)) (by fun_prop)
  have hsub : Set.Icc α 1 ⊆ Set.Ioi 0 := fun x hx ↦ h0.trans_le hx.1
  have hl := integral_lt_trapezoid h1
    (strictConcaveOn_log_Ioi.neg.subset hsub (convex_Icc α 1))
    (Real.continuousOn_log.mono fun x hx ↦ (hsub hx).ne').neg
  simp only [Pi.neg_apply] at hl
  rw [integral_exp_part hα, neg_zero, Real.exp_zero, hα] at he
  rw [integral_log_part hα, neg_log_root hα, Real.log_one] at hl
  linarith

/-- α > 0 で α² + 3α - 2 > 0 ならば，α > (-3 + √17)/2。 -/
theorem lt_of_quadratic_pos {α : ℝ} (h0 : 0 < α) (h : 0 < α ^ 2 + 3 * α - 2) :
    (-3 + √17) / 2 < α := by
  have : √17 < 2 * α + 3 := (Real.sqrt_lt' (by linarith)).2 (by linarith)
  linarith

/-- (4) (-3 + √17)/2 < α。 -/
theorem part4 {α : ℝ} (hα : Real.exp (-α) = α) : (-3 + √17) / 2 < α :=
  lt_of_quadratic_pos (root_mem_Ioo hα).1 (by linarith [area_lt_quadrilateral hα])

namespace Alt.Symmetry

/-- 囲まれた部分は，0 ≦ x ≦ α，x ≦ y ≦ e^(-x) の部分と，それを直線 y = x について対称に移した部分に
分かれる。 -/
theorem region_eq_union_swap {α : ℝ} (hα : Real.exp (-α) = α) :
    region = {p | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc p.1 (Real.exp (-p.1))} ∪
        {p | p.2 ∈ Set.Icc 0 α ∧ p.1 ∈ Set.Icc p.2 (Real.exp (-p.2))} := by
  obtain ⟨h0, h1⟩ := root_mem_Ioo hα
  have hexp {s : ℝ} (hs : s ≤ α) : α ≤ Real.exp (-s) := by
    calc α = Real.exp (-α) := hα.symm
      _ ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  rw [region_eq_union hα]
  ext ⟨x, y⟩
  constructor
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rcases le_total x y with h | h
      · exact Or.inl ⟨hx, h, hy.2⟩
      · exact Or.inr ⟨⟨hy.1, h.trans hx.2⟩, h, hx.2.trans (hexp (h.trans hx.2))⟩
    · have hx0 : 0 < x := h0.trans_le hx.1
      have hy2 : y ≤ -Real.log x := hy.2
      have hyα : y ≤ α := by
        linarith [neg_log_root hα, Real.log_le_log h0 hx.1]
      exact Or.inr ⟨⟨hy.1, hyα⟩, hyα.trans hx.1,
        (Real.log_le_iff_le_exp hx0).1 (by linarith)⟩
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact Or.inl ⟨hx, hx.1.trans hy.1, hy.2⟩
    · have hx0 : 0 ≤ x := hy.1.trans hx.1
      rcases le_total x α with h | h
      · exact Or.inl ⟨⟨hx0, h⟩, hy.1, hy.2.trans (hexp h)⟩
      · have hy1 : (0 : ℝ) ≤ y := hy.1
        have hlog := (Real.log_le_iff_le_exp (h0.trans_le h)).2 hx.2
        exact Or.inr ⟨⟨h, hx.2.trans (Real.exp_le_one_iff.2 (by linarith))⟩, hy1,
          show y ≤ -Real.log x by linarith⟩

/-- ∫_0^α (e^(-x) - x) dx = -α²/2 - α + 1。 -/
theorem integral_half {α : ℝ} (hα : Real.exp (-α) = α) :
    ∫ x in (0 : ℝ)..α, (Real.exp (-x) - x) = -α ^ 2 / 2 - α + 1 := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_exp_part hα, integral_id]
  ring

/-- 直線 y = x について対称な2つの部分は直線 y = x 上でしか重ならないので，囲まれた部分の面積は
2∫_0^α (e^(-x) - x) dx。 -/
theorem area_region_eq_two_mul {α : ℝ} (hα : Real.exp (-α) = α) :
    (volume region).toReal = 2 * ∫ x in (0 : ℝ)..α, (Real.exp (-x) - x) := by
  have h0 := (root_mem_Ioo hα).1
  have hle (x : ℝ) (hx : x ∈ Set.Icc 0 α) : x ≤ Real.exp (-x) := by
    linarith [strictAnti_exp_neg_sub.antitone hx.2]
  have hc : ContinuousOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Icc 0 α) := by fun_prop
  have hi : ContinuousOn (fun x : ℝ ↦ x) (Set.Icc 0 α) := continuousOn_id
  have hA := NyushiMath.isCompact_between hi hc
  have hB : IsCompact {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 α ∧
      p.1 ∈ Set.Icc p.2 (Real.exp (-p.2))} := by
    convert hA.image continuous_swap using 1
    ext ⟨x, y⟩
    simp
  rw [region_eq_union_swap hα,
    NyushiMath.volume_union_of_inter_subset_line hA hB (a := 1) (b := -1) (by simp) 0
      (fun p hp ↦ show 1 * p.1 + -1 * p.2 = 0 by
        linarith [le_antisymm hp.1.2.1 hp.2.2.1]),
    NyushiMath.area_between h0.le hi.integrableOn_Icc hc.integrableOn_Icc hle,
    NyushiMath.area_between_y h0.le hi.integrableOn_Icc hc.integrableOn_Icc hle]
  ring

/-- (3) 別解（対称性）：2曲線 y = e^(-x)，y = -log x は直線 y = x について対称なので，囲まれた部分の
面積は 0 ≦ x ≦ α，x ≦ y ≦ e^(-x) の部分の面積の2倍で，-α² - 2α + 2。 -/
theorem part3 {α : ℝ} (hα : Real.exp (-α) = α) :
    region = {p | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc 0 (Real.exp (-p.1))} ∪
        {p | p.1 ∈ Set.Icc α 1 ∧ p.2 ∈ Set.Icc 0 (-Real.log p.1)} ∧
      (volume region).toReal = -α ^ 2 - 2 * α + 2 := by
  refine ⟨region_eq_union hα, ?_⟩
  rw [area_region_eq_two_mul hα, integral_half hα]
  ring

end Alt.Symmetry

namespace Alt.Monotonicity

/-- F(x) = (2 + x)e^(-x) + x は x ≧ 0 で単調増加（x > 0 で e^x > 1 + x より
F'(x) = 1 - (1 + x)e^(-x) > 0）。 -/
theorem strictMonoOn_two_add_mul_exp :
    StrictMonoOn (fun x : ℝ ↦ (2 + x) * Real.exp (-x) + x) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hd : HasDerivAt (fun x : ℝ ↦ (2 + x) * Real.exp (-x) + x)
      (1 * Real.exp (-x) + (2 + x) * (Real.exp (-x) * (-1)) + 1) x :=
    (((hasDerivAt_id x).const_add 2).mul (hasDerivAt_neg x).exp).add (hasDerivAt_id x)
  have hlt := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (ne_of_gt hx)) (Real.exp_pos (-x))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hlt
  rw [hd.deriv]
  linarith

/-- (4) 別解（関数の増減）：x > 0 で (2 + x)e^(-x) > 2 - x。x = α とすると e^(-α) = α より
α² + 3α - 2 > 0 となり，(-3 + √17)/2 < α。(3) の面積を使わない。 -/
theorem part4 {α : ℝ} (hα : Real.exp (-α) = α) : (-3 + √17) / 2 < α := by
  have h0 := (root_mem_Ioo hα).1
  have h := strictMonoOn_two_add_mul_exp (Set.mem_Ici.2 le_rfl) h0.le h0
  simp only [hα, neg_zero, Real.exp_zero] at h
  exact lt_of_quadratic_pos h0 (by linarith)

end Alt.Monotonicity

end NyushiMath.HamamatsuMed.Y2026.Medicine.Problem01
