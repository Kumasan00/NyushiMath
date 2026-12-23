module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 電気通信大学 2025年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.LateScience.Problem02

open MeasureTheory Set

/-- f(t) = log(1 + |1 - t²|)。 -/
noncomputable def f (t : ℝ) : ℝ := Real.log (1 + |1 - t ^ 2|)

/-- g(t) = (1/3) t (4 - t²)。 -/
noncomputable def g (t : ℝ) : ℝ := 1 / 3 * t * (4 - t ^ 2)

/-- 媒介変数 t に対応する点 (f(t), g(t))。 -/
noncomputable def P (t : ℝ) : ℝ × ℝ := (f t, g t)

/-- 曲線 C：点 (f(t), g(t))（-2 ≤ t ≤ 2）全体。 -/
noncomputable def C : Set (ℝ × ℝ) := P '' Icc (-2) 2

/-- C₁：C の 0 ≤ t ≤ 1 に対応する部分。 -/
noncomputable def C₁ : Set (ℝ × ℝ) := P '' Icc 0 1

/-- C₂：C の 1 ≤ t ≤ 2 に対応する部分。 -/
noncomputable def C₂ : Set (ℝ × ℝ) := P '' Icc 1 2

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- 集合 S で囲まれた部分：S 上にない点のうち，S を横切らずに行ける範囲（Sᶜ の連結成分）が
有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def enclosed (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)}

/-- D₁：曲線 C₁ と x 軸および y 軸で囲まれた部分。 -/
noncomputable def D₁ : Set (ℝ × ℝ) := enclosed (C₁ ∪ xAxis ∪ yAxis)

/-- D₂：曲線 C₂ と x 軸および y 軸で囲まれた部分。 -/
noncomputable def D₂ : Set (ℝ × ℝ) := enclosed (C₂ ∪ xAxis ∪ yAxis)

/-- E：曲線 C で囲まれた部分。 -/
noncomputable def E : Set (ℝ × ℝ) := enclosed C

/-- (1) の条件 0 ≤ α < 1，1 < β ≤ 2，f(α) = f(β) を満たす α，β は存在する（α = 0，β = √2）。 -/
theorem exists_alpha_beta : ∃ α β : ℝ, 0 ≤ α ∧ α < 1 ∧ 1 < β ∧ β ≤ 2 ∧ f α = f β := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨0, √2, le_rfl, one_pos, ?_, ?_, ?_⟩
  · rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [f, f, h2]
    norm_num

/-- t² ≤ 1 のとき f(t) = log(2 - t²)。 -/
theorem f_of_sq_le_one {t : ℝ} (ht : t ^ 2 ≤ 1) : f t = Real.log (2 - t ^ 2) := by
  rw [f, abs_of_nonneg (by linarith)]
  ring_nf

/-- t² ≥ 1 のとき f(t) = log t²。 -/
theorem f_of_one_le_sq {t : ℝ} (ht : 1 ≤ t ^ 2) : f t = Real.log (t ^ 2) := by
  rw [f, abs_of_nonpos (by linarith)]
  ring_nf

/-- α² + β² = 2 のとき，3{g(β) - g(α)} = γ + γ³/2（γ = β - α）。 -/
theorem three_mul_g_sub_g {α β : ℝ} (h : α ^ 2 + β ^ 2 = 2) :
    3 * (g β - g α) = (β - α) + (β - α) ^ 3 / 2 := by
  rw [g, g]
  linear_combination (-(3 / 2) * (β - α)) * h

/-- (1) 0 ≤ α < 1，1 < β ≤ 2，f(α) = f(β) のとき，α² + β² = 2。 -/
theorem part1 (α β : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₁ : 1 < β) (_hβ₂ : β ≤ 2)
    (hf : f α = f β) : α ^ 2 + β ^ 2 = 2 := by
  -- f(α) = f(β) から log(2 - α²) = log β² を経て 2 - α² = β²
  have hα : α ^ 2 < 1 := by nlinarith
  have hβ : 1 < β ^ 2 := by nlinarith
  rw [f_of_sq_le_one hα.le, f_of_one_le_sq hβ.le] at hf
  have := Real.log_injOn_pos (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) hf
  linarith

/-- (2) γ = β - α とおくと，3{g(β) - g(α)} = γ + γ³/2。 -/
theorem part2 (α β : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hf : f α = f β) : 3 * (g β - g α) = (β - α) + (β - α) ^ 3 / 2 :=
  three_mul_g_sub_g (part1 α β hα₀ hα₁ hβ₁ hβ₂ hf)

/-- (3) C₁ と C₂ は点 (f(1), g(1)) 以外に共有点をもたない。 -/
theorem part3 : C₁ ∩ C₂ ⊆ {(f 1, g 1)} := by
  rintro p ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
  simp only [P, Prod.ext_iff] at hst
  obtain ⟨hf, hg⟩ := hst
  rcases eq_or_lt_of_le hs.2 with rfl | hs₁
  · rfl
  rcases eq_or_lt_of_le ht.1 with rfl | ht₁
  · rw [Set.mem_singleton_iff, P, ← hf, ← hg]
  -- s < 1 < t なら (2) により 3{g(t) - g(s)} = γ + γ³/2 > 0（γ = t - s）で，g(s) = g(t) に反する
  exfalso
  have h := part2 s t hs.1 hs₁ ht₁ ht.2 hf.symm
  have hγ : 0 < t - s := by linarith
  rw [hg] at h
  nlinarith [pow_pos hγ 3]

/-! ### 曲線 C₁，C₂ のグラフ表示

C₁ は x = log(2 - t²)（0 ≤ t ≤ 1）から t = √(2 - eˣ) として y = g(√(2 - eˣ))（0 ≤ x ≤ log 2）の
グラフ，C₂ は x = log t²（1 ≤ t ≤ 2）から t = e^{x/2} として y = g(e^{x/2})（0 ≤ x ≤ 2 log 2）の
グラフ。x > log 2 でも連続になるよう，C₁ の式は √(max(2 - eˣ, 0)) で書く（x ≥ log 2 で 0）。 -/

/-- f(-t) = f(t)。 -/
theorem f_neg (t : ℝ) : f (-t) = f t := by
  rw [f, f, neg_sq]

/-- g(-t) = -g(t)。 -/
theorem g_neg (t : ℝ) : g (-t) = -g t := by
  rw [g, g]
  ring

/-- 0 ≤ x ≤ log 2 のとき，t = √(2 - eˣ) とおくと f(t) = x。 -/
theorem f_sqrt_two_sub_exp {x : ℝ} (hx : x ∈ Icc 0 (Real.log 2)) :
    f √(max (2 - Real.exp x) 0) = x := by
  have h₁ : 1 ≤ Real.exp x := Real.one_le_exp hx.1
  have h₂ : Real.exp x ≤ 2 := by
    calc Real.exp x ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hx.2
      _ = 2 := Real.exp_log (by norm_num)
  have hm : max (2 - Real.exp x) 0 = 2 - Real.exp x := max_eq_left (by linarith)
  have hs : √(max (2 - Real.exp x) 0) ^ 2 = 2 - Real.exp x := by
    rw [hm, Real.sq_sqrt (by linarith)]
  rw [f_of_sq_le_one (by linarith), hs, sub_sub_cancel, Real.log_exp]

/-- x ≥ 0 のとき，t = e^{x/2} とおくと f(t) = x。 -/
theorem f_exp_half {x : ℝ} (hx : 0 ≤ x) : f (Real.exp (x / 2)) = x := by
  have hs : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [f_of_one_le_sq (by rw [hs]; exact Real.one_le_exp hx), hs, Real.log_exp]

/-- C₁ は y = g(√(2 - eˣ))（0 ≤ x ≤ log 2）のグラフ。 -/
theorem mem_C₁_iff (q : ℝ × ℝ) :
    q ∈ C₁ ↔ q.1 ∈ Icc 0 (Real.log 2) ∧ q.2 = g √(max (2 - Real.exp q.1) 0) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hx : f t = Real.log (2 - t ^ 2) := f_of_sq_le_one ht2
    have hpos : 0 < 2 - t ^ 2 := by linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [P]
    · rw [hx]
      exact Real.log_nonneg (by nlinarith)
    · rw [hx]
      exact Real.log_le_log hpos (by nlinarith)
    · rw [hx, Real.exp_log hpos, sub_sub_cancel, max_eq_left (sq_nonneg t),
        Real.sqrt_sq ht.1]
  · rintro ⟨hx, hy⟩
    have h₁ : 1 ≤ Real.exp q.1 := Real.one_le_exp hx.1
    refine ⟨√(max (2 - Real.exp q.1) 0), ⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
    · rw [Real.sqrt_le_one]
      exact max_le (by linarith) zero_le_one
    · rw [P, f_sqrt_two_sub_exp hx, ← hy]

/-- C₂ は y = g(e^{x/2})（0 ≤ x ≤ 2 log 2）のグラフ。 -/
theorem mem_C₂_iff (q : ℝ × ℝ) :
    q ∈ C₂ ↔ q.1 ∈ Icc 0 (2 * Real.log 2) ∧ q.2 = g (Real.exp (q.1 / 2)) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < t := by linarith [ht.1]
    have ht2 : 1 ≤ t ^ 2 := by nlinarith [ht.1]
    have hx : f t = 2 * Real.log t := by
      rw [f_of_one_le_sq ht2, Real.log_pow]
      norm_num
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [P]
    · rw [hx]
      exact mul_nonneg zero_le_two (Real.log_nonneg ht.1)
    · rw [hx]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log ht0 ht.2) zero_le_two
    · rw [hx, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log ht0]
  · rintro ⟨hx, hy⟩
    refine ⟨Real.exp (q.1 / 2), ⟨Real.one_le_exp (by linarith [hx.1]), ?_⟩, ?_⟩
    · calc Real.exp (q.1 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith [hx.2])
        _ = 2 := Real.exp_log (by norm_num)
    · rw [P, f_exp_half hx.1, ← hy]

/-- C は C₁，C₂ と，それらを x 軸に関して対称移動したものの和（f(-t) = f(t)，g(-t) = -g(t)）。 -/
theorem mem_C_iff (q : ℝ × ℝ) :
    q ∈ C ↔ q ∈ C₁ ∨ q ∈ C₂ ∨ (q.1, -q.2) ∈ C₁ ∨ (q.1, -q.2) ∈ C₂ := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases le_total 0 t with h0 | h0
    · rcases le_total t 1 with h1 | h1
      · exact Or.inl ⟨t, ⟨h0, h1⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨t, ⟨h1, ht.2⟩, rfl⟩)
    · rcases le_total (-t) 1 with h1 | h1
      · refine Or.inr (Or.inr (Or.inl ⟨-t, ⟨by linarith, h1⟩, ?_⟩))
        simp [P, f_neg, g_neg]
      · refine Or.inr (Or.inr (Or.inr ⟨-t, ⟨h1, by linarith [ht.1]⟩, ?_⟩))
        simp [P, f_neg, g_neg]
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    · exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩
    · refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simp only [P, Prod.ext_iff] at h
      rw [P, f_neg, g_neg, h.1, h.2, neg_neg]
    · refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simp only [P, Prod.ext_iff] at h
      rw [P, f_neg, g_neg, h.1, h.2, neg_neg]

/-- C₁ の式 y = g(√(2 - eˣ)) は連続。 -/
theorem continuous_g_sqrt : Continuous fun x ↦ g √(max (2 - Real.exp x) 0) := by
  simp only [g]
  fun_prop

/-- C₂ の式 y = g(e^{x/2}) は連続。 -/
theorem continuous_g_exp : Continuous fun x ↦ g (Real.exp (x / 2)) := by
  simp only [g]
  fun_prop

/-- x ≥ 0 のとき 0 ≤ √(max(2 - eˣ, 0)) ≤ 1。 -/
theorem sqrt_two_sub_exp {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ √(max (2 - Real.exp x) 0) ∧ √(max (2 - Real.exp x) 0) ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sqrt_le_one]
  exact max_le (by linarith [Real.one_le_exp hx]) zero_le_one

/-- x ≥ 0 のとき g(√(2 - eˣ)) ≥ 0（C₁ は x 軸より上）。 -/
theorem g_sqrt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g √(max (2 - Real.exp x) 0) := by
  obtain ⟨h₀, h₁⟩ := sqrt_two_sub_exp hx
  rw [g]
  have : 0 ≤ 4 - √(max (2 - Real.exp x) 0) ^ 2 := by nlinarith
  positivity

/-- 0 < x < log 2 のとき g(√(2 - eˣ)) > 0。 -/
theorem g_sqrt_pos {x : ℝ} (hx : x ∈ Ioo 0 (Real.log 2)) : 0 < g √(max (2 - Real.exp x) 0) := by
  obtain ⟨-, h₁⟩ := sqrt_two_sub_exp hx.1.le
  have hlt : Real.exp x < 2 := by
    calc Real.exp x < Real.exp (Real.log 2) := Real.exp_lt_exp.2 hx.2
      _ = 2 := Real.exp_log (by norm_num)
  have h₀ : 0 < √(max (2 - Real.exp x) 0) :=
    Real.sqrt_pos.2 (lt_max_of_lt_left (by linarith))
  rw [g]
  have : 0 < 4 - √(max (2 - Real.exp x) 0) ^ 2 := by nlinarith
  positivity

/-- x ≥ log 2 のとき g(√(2 - eˣ)) = 0（式の上で，C₁ の端点 (log 2, 0) から先は x 軸）。 -/
theorem g_sqrt_eq_zero {x : ℝ} (hx : Real.log 2 ≤ x) : g √(max (2 - Real.exp x) 0) = 0 := by
  have : 2 ≤ Real.exp x := by
    calc 2 = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp x := Real.exp_le_exp.2 hx
  rw [max_eq_right (by linarith), Real.sqrt_zero, g]
  ring

/-- 0 < x < 2 log 2 のとき g(e^{x/2}) > 0。 -/
theorem g_exp_pos {x : ℝ} (hx : x ∈ Ioo 0 (2 * Real.log 2)) : 0 < g (Real.exp (x / 2)) := by
  have h₁ : 1 < Real.exp (x / 2) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith [hx.1])
  have h₂ : Real.exp (x / 2) < 2 := by
    calc Real.exp (x / 2) < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by linarith [hx.2])
      _ = 2 := Real.exp_log (by norm_num)
  rw [g]
  have : 0 < 4 - Real.exp (x / 2) ^ 2 := by nlinarith
  have : 0 < Real.exp (x / 2) := Real.exp_pos _
  positivity

/-- C₂ の端点：g(e^{(2 log 2)/2}) = g(2) = 0。 -/
theorem g_exp_two_log_two : g (Real.exp (2 * Real.log 2 / 2)) = 0 := by
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by norm_num), g]
  norm_num

/-- 0 ≤ x ≤ 2 log 2 で g(e^{x/2}) ≥ 0（C₂ は x 軸より上）。 -/
theorem g_exp_nonneg {x : ℝ} (hx : x ∈ Icc 0 (2 * Real.log 2)) : 0 ≤ g (Real.exp (x / 2)) := by
  rcases eq_or_lt_of_le hx.2 with rfl | h
  · exact g_exp_two_log_two.ge
  rcases eq_or_lt_of_le hx.1 with rfl | h'
  · rw [zero_div, Real.exp_zero, g]
    norm_num
  exact (g_exp_pos ⟨h', h⟩).le

/-- C₁ と C₂ の共通の端点 (0, 1)：x = 0 で g(√(2 - eˣ)) = g(e^{x/2})（= g(1)）。 -/
theorem g_sqrt_zero : g √(max (2 - Real.exp 0) 0) = g (Real.exp (0 / 2)) := by
  norm_num

/-- 曲線 y = Y(x)（0 ≤ x ≤ b，Y(b) = 0，0 < x < b で Y(x) > 0）と x 軸および y 軸で囲まれた部分は，
0 ≤ x ≤ b，0 ≤ y ≤ Y(x) の表す図形。 -/
theorem enclosed_graph_union_axes {Y : ℝ → ℝ} (hY : Continuous Y) {b : ℝ} (hb : 0 < b)
    (hYb : Y b = 0) (hpos : ∀ x ∈ Ioo 0 b, 0 < Y x) (hnn : ∀ x ∈ Icc 0 b, 0 ≤ Y x)
    {Γ : Set (ℝ × ℝ)} (hΓ : ∀ q, q ∈ Γ ↔ q.1 ∈ Icc 0 b ∧ q.2 = Y q.1) :
    enclosed (Γ ∪ xAxis ∪ yAxis) = {p | p.1 ∈ Icc 0 b ∧ p.2 ∈ Icc 0 (Y p.1)} := by
  have hS (q : ℝ × ℝ) : q ∈ Γ ∪ xAxis ∪ yAxis ↔
      (q.1 ∈ Icc 0 b ∧ q.2 = Y q.1) ∨ q.2 = 0 ∨ q.1 = 0 := by
    rw [Set.mem_union, Set.mem_union, hΓ, or_assoc]
    rfl
  refine closure_enclosed_eq_between (u := fun _ ↦ 0) continuous_const hY hb hpos ?_ ?_ ?_
  · -- 0 < x < b，0 < y < Y(x) の部分は C₁ とも座標軸とも交わらない
    rintro ⟨x, y⟩ ⟨hx, h₀, h₁⟩ hq
    rcases (hS _).1 hq with ⟨-, h⟩ | h | h
    · exact h₁.ne h
    · exact h₀.ne' h
    · exact hx.1.ne' h
  · -- 0 ≤ x ≤ b，0 ≤ y ≤ Y(x) の点で境界上にないものは内側
    rintro ⟨x, y⟩ hx hy hq
    rw [Set.mem_compl_iff, hS] at hq
    push Not at hq
    dsimp only at hx hy hq
    have hx0 : x ≠ 0 := hq.2.2
    have hy0 : y ≠ 0 := hq.2.1
    have hyY : y ≠ Y x := hq.1 hx
    refine ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 ?_⟩,
      lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hyY⟩
    rintro rfl
    exact hy0 (le_antisymm (hYb ▸ hy.2) hy.1)
  · -- 外側の点：y < 0 なら下へ，y > 0 なら上へ遠くへ行ける
    rintro ⟨x, y⟩ hq hR
    rw [hS] at hq
    push Not at hq
    dsimp only at hq
    rcases lt_or_gt_of_ne hq.2.1 with hy | hy
    · refine not_isBounded_connectedComponentIn_of_below fun q hq' hqx ↦ ?_
      dsimp only at hqx ⊢
      rcases (hS q).1 hq' with ⟨hx, h⟩ | h | h
      · rw [h]
        exact hy.trans_le (hnn _ hx)
      · rw [h]
        exact hy
      · exact absurd (h ▸ hqx).symm hq.2.2
    · refine not_isBounded_connectedComponentIn_of_above fun q hq' hqx ↦ ?_
      dsimp only at hqx ⊢
      rcases (hS q).1 hq' with ⟨hx, h⟩ | h | h
      · rw [h, hqx]
        rw [hqx] at hx
        have hyY : y ≠ Y x := hq.1 hx
        rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · rw [hYb]
          exact hy
        have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hq.2.2)
        by_contra hle
        push Not at hle
        exact hR ⟨⟨hx0, hxb⟩, hy, lt_of_le_of_ne hle hyY⟩
      · rw [h]
        exact hy
      · exact absurd (h ▸ hqx).symm hq.2.2

/-- D₁ は 0 ≤ x ≤ log 2，0 ≤ y ≤ g(√(2 - eˣ)) の表す図形。 -/
theorem D₁_eq : D₁ = {p | p.1 ∈ Icc 0 (Real.log 2) ∧
    p.2 ∈ Icc 0 (g √(max (2 - Real.exp p.1) 0))} :=
  enclosed_graph_union_axes continuous_g_sqrt (Real.log_pos one_lt_two) (g_sqrt_eq_zero le_rfl)
    (fun _ hx ↦ g_sqrt_pos hx) (fun _ hx ↦ g_sqrt_nonneg hx.1) mem_C₁_iff

/-- D₂ は 0 ≤ x ≤ 2 log 2，0 ≤ y ≤ g(e^{x/2}) の表す図形。 -/
theorem D₂_eq : D₂ = {p | p.1 ∈ Icc 0 (2 * Real.log 2) ∧
    p.2 ∈ Icc 0 (g (Real.exp (p.1 / 2)))} := by
  refine enclosed_graph_union_axes continuous_g_exp
    (mul_pos two_pos (Real.log_pos one_lt_two)) g_exp_two_log_two (fun _ hx ↦ g_exp_pos hx)
    (fun _ hx ↦ g_exp_nonneg hx) mem_C₂_iff

/-- 0 ≤ t ≤ 1 のとき，x = log(2 - t²) に対して g(√(2 - eˣ)) = g(t)。 -/
theorem g_sqrt_log {t : ℝ} (ht : t ∈ Icc 0 1) :
    g √(max (2 - Real.exp (Real.log (2 - t ^ 2))) 0) = g t := by
  have hpos : 0 < 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [Real.exp_log hpos, sub_sub_cancel, max_eq_left (sq_nonneg t), Real.sqrt_sq ht.1]

/-- (4) の置換積分の計算：∫₀¹ g(t)·2t/(2 - t²) dt = (2/3)∫₀¹ {t² - 2 + 4/(2 - t²)} dt
= (4√2/3) log(1 + √2) - 10/9。 -/
theorem integral_g_mul_div :
    ∫ t in (0 : ℝ)..1, g t * (2 * t / (2 - t ^ 2)) =
      4 * √2 / 3 * Real.log (1 + √2) - 10 / 9 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  -- 原始関数 F(t) = (2/3){t³/3 - 2t + √2(log(√2 + t) - log(√2 - t))}
  set F : ℝ → ℝ := fun t ↦
    2 / 3 * (t ^ 3 / 3 - 2 * t + √2 * (Real.log (√2 + t) - Real.log (√2 - t))) with hF
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (g t * (2 * t / (2 - t ^ 2))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hp : 0 < √2 + t := by linarith [ht.1]
    have hm : 0 < √2 - t := by linarith [ht.2]
    have hd : 2 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hlp : HasDerivAt (fun t ↦ Real.log (√2 + t)) (1 / (√2 + t)) t :=
      ((hasDerivAt_id t).const_add √2).log hp.ne' |>.congr_deriv (by simp)
    have hlm : HasDerivAt (fun t ↦ Real.log (√2 - t)) (-1 / (√2 - t)) t :=
      ((hasDerivAt_id t).const_sub √2).log hm.ne' |>.congr_deriv (by simp [neg_div])
    have := (((((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_id t).const_mul 2)).add
      ((hlp.sub hlm).const_mul √2)).const_mul (2 / 3))
    refine this.congr_deriv ?_
    rw [g]
    field_simp
    push_cast
    linear_combination (-6 * t ^ 2) * h2
  have hcont : ContinuousOn (fun t ↦ g t * (2 * t / (2 - t ^ 2))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul (by unfold g; fun_prop) (ContinuousOn.div (by fun_prop)
      (by fun_prop) fun t ht ↦ ?_)
    nlinarith [ht.1, ht.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, hF]
  -- log(√2 - 1) = -log(√2 + 1)
  have hinv : √2 - 1 = (√2 + 1)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    linear_combination h2
  simp only
  rw [hinv, Real.log_inv, add_comm (1 : ℝ) √2]
  simp only [add_zero, sub_zero, sub_self, mul_zero]
  ring

/-- (4) の置換：x = log(2 - t²)（t : 1 → 0）とすると dx = -2t/(2 - t²) dt で，
S₁ = ∫₀^{log 2} y dx = ∫₀¹ g(t)·2t/(2 - t²) dt。 -/
theorem integral_g_sqrt :
    ∫ x in (0 : ℝ)..Real.log 2, g √(max (2 - Real.exp x) 0) =
      ∫ t in (0 : ℝ)..1, g t * (2 * t / (2 - t ^ 2)) := by
  have hd : ∀ t ∈ uIcc (1 : ℝ) 0, 2 - t ^ 2 ≠ 0 := by
    intro t ht
    rw [uIcc_of_ge zero_le_one] at ht
    nlinarith [ht.1, ht.2]
  have h := intervalIntegral.integral_comp_mul_deriv (a := 1) (b := 0)
    (f := fun t ↦ Real.log (2 - t ^ 2)) (f' := fun t ↦ -(2 * t) / (2 - t ^ 2))
    (g := fun x ↦ g √(max (2 - Real.exp x) 0))
    (fun t ht ↦ (((hasDerivAt_pow 2 t).const_sub 2).log (hd t ht)).congr_deriv (by ring))
    (ContinuousOn.div (by fun_prop) (by fun_prop) hd) continuous_g_sqrt
  norm_num at h
  rw [← h, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [g_sqrt_log ht]
  ring

/-- (5) の置換：x = log t² = 2 log t（t : 1 → 2）とすると dx = (2/t) dt で，
S₂ = ∫₀^{2 log 2} y dx = ∫₁² g(t)·(2/t) dt = (2/3)∫₁² (4 - t²) dt = 10/9。 -/
theorem integral_g_exp :
    ∫ x in (0 : ℝ)..2 * Real.log 2, g (Real.exp (x / 2)) = 10 / 9 := by
  have hd : ∀ t ∈ uIcc (1 : ℝ) 2, t ≠ 0 := by
    intro t ht
    rw [uIcc_of_le one_le_two] at ht
    linarith [ht.1]
  have h := intervalIntegral.integral_comp_mul_deriv (a := 1) (b := 2)
    (f := fun t ↦ 2 * Real.log t) (f' := fun t ↦ 2 / t)
    (g := fun x ↦ g (Real.exp (x / 2)))
    (fun t ht ↦ ((Real.hasDerivAt_log (hd t ht)).const_mul 2).congr_deriv (by ring))
    (ContinuousOn.div (by fun_prop) (by fun_prop) hd) continuous_g_exp
  simp only [Real.log_one, mul_zero] at h
  rw [← h]
  have hc : ∀ t ∈ uIcc (1 : ℝ) 2,
      ((fun x ↦ g (Real.exp (x / 2))) ∘ fun t ↦ 2 * Real.log t) t * (2 / t) =
        2 / 3 * (4 - t ^ 2) := by
    intro t ht
    have ht0 : 0 < t := by
      rw [uIcc_of_le one_le_two] at ht
      linarith [ht.1]
    simp only [Function.comp_apply]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log ht0, g]
    field_simp
  rw [intervalIntegral.integral_congr hc]
  simp
  norm_num

/-- (4) D₁ の面積は S₁ = (4√2/3) log(1 + √2) - 10/9。 -/
theorem part4 :
    (volume D₁).toReal = 4 * √2 / 3 * Real.log (1 + √2) - 10 / 9 := by
  rw [D₁_eq, area_between measurable_const continuous_g_sqrt.measurable
    (Real.log_pos one_lt_two).le continuous_const.integrableOn_Icc
    (continuous_g_sqrt.integrableOn_Icc) (fun x hx ↦ g_sqrt_nonneg hx.1)]
  simp only [sub_zero]
  rw [integral_g_sqrt, integral_g_mul_div]

/-- (5) D₂ の面積は S₂ = 10/9。 -/
theorem part5 : (volume D₂).toReal = 10 / 9 := by
  rw [D₂_eq, area_between measurable_const continuous_g_exp.measurable
    (mul_pos two_pos (Real.log_pos one_lt_two)).le continuous_const.integrableOn_Icc
    (continuous_g_exp.integrableOn_Icc) fun _ hx ↦ g_exp_nonneg hx]
  simp only [sub_zero]
  exact integral_g_exp

/-! ### (6) 曲線 C で囲まれた部分

C は C₁，C₂ と，それらを x 軸に関して対称移動したもの（f(-t) = f(t)，g(-t) = -g(t)）からなる。
囲まれた部分 E は 0 ≤ x ≤ 2 log 2，g(√(2 - eˣ)) ≤ |y| ≤ g(e^{x/2})（x ≥ log 2 では左辺は 0）の
表す図形で，その y ≥ 0 の部分は C₁ と C₂ の間（D₂ から D₁ を除いた部分）。 -/

/-- C 上の点は，|y| = g(√(2 - eˣ))（0 ≤ x ≤ log 2）または |y| = g(e^{x/2})（0 ≤ x ≤ 2 log 2）を
みたす点。 -/
theorem mem_C_iff_abs (q : ℝ × ℝ) :
    q ∈ C ↔ (q.1 ∈ Icc 0 (Real.log 2) ∧ |q.2| = g √(max (2 - Real.exp q.1) 0)) ∨
      (q.1 ∈ Icc 0 (2 * Real.log 2) ∧ |q.2| = g (Real.exp (q.1 / 2))) := by
  rw [mem_C_iff, mem_C₁_iff, mem_C₂_iff, mem_C₁_iff, mem_C₂_iff]
  dsimp only
  constructor
  · rintro (⟨hx, h⟩ | ⟨hx, h⟩ | ⟨hx, h⟩ | ⟨hx, h⟩)
    · exact Or.inl ⟨hx, by rw [h, abs_of_nonneg (g_sqrt_nonneg hx.1)]⟩
    · refine Or.inr ⟨hx, by rw [h, abs_of_nonneg (g_exp_nonneg hx)]⟩
    · exact Or.inl ⟨hx, by rw [← abs_neg, h, abs_of_nonneg (g_sqrt_nonneg hx.1)]⟩
    · exact Or.inr ⟨hx, by rw [← abs_neg, h, abs_of_nonneg (g_exp_nonneg hx)]⟩
  · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
    · rcases (abs_eq (g_sqrt_nonneg hx.1)).1 h with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hx, by rw [h, neg_neg]⟩))
    · rcases (abs_eq (g_exp_nonneg hx)).1 h with h | h
      · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hx, by rw [h, neg_neg]⟩))

/-- C₁ は C₂ より左（下）にある：0 < x < 2 log 2 で g(√(2 - eˣ)) < g(e^{x/2})。0 < x < log 2 では
α = √(2 - eˣ)，β = e^{x/2} とおくと α² + β² = 2，0 ≤ α < 1 < β で，(2) より
3{g(β) - g(α)} = γ + γ³/2 > 0（γ = β - α）。 -/
theorem g_sqrt_lt_g_exp {x : ℝ} (hx : x ∈ Ioo 0 (2 * Real.log 2)) :
    g √(max (2 - Real.exp x) 0) < g (Real.exp (x / 2)) := by
  rcases le_or_gt (Real.log 2) x with h | h
  · rw [g_sqrt_eq_zero h]
    exact g_exp_pos hx
  have hlt : Real.exp x < 2 := by
    calc Real.exp x < Real.exp (Real.log 2) := Real.exp_lt_exp.2 h
      _ = 2 := Real.exp_log (by norm_num)
  have hα : √(max (2 - Real.exp x) 0) ^ 2 = 2 - Real.exp x := by
    rw [max_eq_left (by linarith), Real.sq_sqrt (by linarith)]
  have hβ : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have hβ₁ : 1 < Real.exp (x / 2) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith [hx.1])
  have hα₁ := (sqrt_two_sub_exp hx.1.le).2
  have h3 := three_mul_g_sub_g (α := √(max (2 - Real.exp x) 0)) (β := Real.exp (x / 2))
    (by rw [hα, hβ]; ring)
  have hγ : 0 < Real.exp (x / 2) - √(max (2 - Real.exp x) 0) := by linarith
  nlinarith [pow_pos hγ 3]

/-- 0 ≤ x ≤ 2 log 2 で g(√(2 - eˣ)) ≤ g(e^{x/2})（両端では等しい）。 -/
theorem g_sqrt_le_g_exp {x : ℝ} (hx : x ∈ Icc 0 (2 * Real.log 2)) :
    g √(max (2 - Real.exp x) 0) ≤ g (Real.exp (x / 2)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | h₀
  · rw [g_sqrt_zero]
  rcases eq_or_lt_of_le hx.2 with rfl | h₁
  · rw [g_sqrt_eq_zero (by linarith [Real.log_pos one_lt_two]), g_exp_two_log_two]
  exact (g_sqrt_lt_g_exp ⟨h₀, h₁⟩).le

/-- x ≥ 0 で g(√(2 - eˣ)) は減少（x が増えると t = √(2 - eˣ) は減り，0 ≤ t ≤ 1 で g は増加）。 -/
theorem g_sqrt_anti {x x' : ℝ} (hx' : 0 ≤ x') (hxx : x' ≤ x) :
    g √(max (2 - Real.exp x) 0) ≤ g √(max (2 - Real.exp x') 0) := by
  have hs : √(max (2 - Real.exp x) 0) ≤ √(max (2 - Real.exp x') 0) :=
    Real.sqrt_le_sqrt (max_le_max (by linarith [Real.exp_le_exp.2 hxx]) le_rfl)
  obtain ⟨h₀, -⟩ := sqrt_two_sub_exp (hx'.trans hxx)
  obtain ⟨-, h₁⟩ := sqrt_two_sub_exp hx'
  rw [g, g]
  set s := √(max (2 - Real.exp x) 0)
  set s' := √(max (2 - Real.exp x') 0)
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (by nlinarith : (0 : ℝ) ≤ 4 - s' ^ 2 - s' * s - s ^ 2)]

/-- E の内部：0 < x < 2 log 2，|y| < g(e^{x/2})，かつ g(√(2 - eˣ)) < |y| または x > log 2。 -/
theorem enclosed_C_eq :
    {p | p ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ p)} =
      {p : ℝ × ℝ | p.1 ∈ Ioo 0 (2 * Real.log 2) ∧ |p.2| < g (Real.exp (p.1 / 2)) ∧
        (g √(max (2 - Real.exp p.1) 0) < |p.2| ∨ Real.log 2 < p.1)} := by
  set R : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo 0 (2 * Real.log 2) ∧ |p.2| < g (Real.exp (p.1 / 2)) ∧
    (g √(max (2 - Real.exp p.1) 0) < |p.2| ∨ Real.log 2 < p.1)} with hR
  set K : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 (2 * Real.log 2) ∧
    g √(max (2 - Real.exp p.1) 0) ≤ |p.2| ∧ |p.2| ≤ g (Real.exp (p.1 / 2))} with hK
  have hl2 := Real.log_pos one_lt_two
  -- R は C と交わらない
  have hRC : R ⊆ Cᶜ := by
    rintro ⟨x, y⟩ ⟨hx, hy₂, hy₁⟩ hq
    rcases (mem_C_iff_abs _).1 hq with ⟨hx', h⟩ | ⟨-, h⟩
    · rcases hy₁ with h' | h'
      · exact h'.ne h.symm
      · exact (not_lt.2 hx'.2) h'
    · exact hy₂.ne h
  -- R は開集合
  have hRo : IsOpen R :=
    (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt (continuous_abs.comp continuous_snd) (continuous_g_exp.comp continuous_fst)).inter
        ((isOpen_lt (continuous_g_sqrt.comp continuous_fst)
          (continuous_abs.comp continuous_snd)).union (isOpen_lt continuous_const continuous_fst)))
  have hKc : IsClosed K :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (continuous_g_sqrt.comp continuous_fst)
          (continuous_abs.comp continuous_snd)).inter
        (isClosed_le (continuous_abs.comp continuous_snd) (continuous_g_exp.comp continuous_fst)))
  have hRK : R ⊆ K := by
    rintro ⟨x, y⟩ ⟨hx, hy₂, hy₁⟩
    refine ⟨Ioo_subset_Icc_self hx, ?_, hy₂.le⟩
    rcases hy₁ with h | h
    · exact h.le
    · rw [g_sqrt_eq_zero h.le]
      exact abs_nonneg y
  -- K の点で C 上にないものは R の点
  have hCK : Cᶜ ∩ K ⊆ R := by
    rintro ⟨x, y⟩ ⟨hq, hx, hy₁, hy₂⟩
    rw [Set.mem_compl_iff, mem_C_iff_abs] at hq
    push Not at hq
    dsimp only at hq hx hy₁ hy₂
    have hy₂' : |y| < g (Real.exp (x / 2)) := lt_of_le_of_ne hy₂ (hq.2 hx)
    refine ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hy₂', ?_⟩
    · rintro rfl
      rw [g_sqrt_zero] at hy₁
      exact hy₂'.not_ge hy₁
    · rintro rfl
      rw [g_exp_two_log_two] at hy₂'
      exact hy₂'.not_ge (abs_nonneg y)
    · rcases le_or_gt x (Real.log 2) with h | h
      · exact Or.inl (lt_of_le_of_ne hy₁ (Ne.symm (hq.1 ⟨hx.1, h⟩)))
      · exact Or.inr h
  -- R は連結：C₁ と C₂ の間の部分，その対称移動，log 2 < x < 2 log 2 の部分の和
  have hRU : R = regionBetween (fun x ↦ g √(max (2 - Real.exp x) 0))
      (fun x ↦ g (Real.exp (x / 2))) (Ioo 0 (2 * Real.log 2)) ∪
      regionBetween (fun x ↦ -g (Real.exp (x / 2))) (fun x ↦ g (Real.exp (x / 2)))
        (Ioo (Real.log 2) (2 * Real.log 2)) ∪
      regionBetween (fun x ↦ -g (Real.exp (x / 2))) (fun x ↦ -g √(max (2 - Real.exp x) 0))
        (Ioo 0 (2 * Real.log 2)) := by
    ext ⟨x, y⟩
    simp only [hR, Set.mem_ofPred_eq, Set.mem_union, regionBetween, Set.mem_Ioo]
    constructor
    · rintro ⟨hx, hy₂, hy₁ | hlx⟩
      · rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg hy] at hy₁ hy₂
          exact Or.inl (Or.inl ⟨hx, hy₁, hy₂⟩)
        · rw [abs_of_neg hy] at hy₁ hy₂
          exact Or.inr ⟨hx, by linarith, by linarith⟩
      · rw [abs_lt] at hy₂
        exact Or.inl (Or.inr ⟨⟨hlx, hx.2⟩, hy₂⟩)
    · rintro ((⟨hx, hy₁, hy₂⟩ | ⟨hx, hy₁, hy₂⟩) | ⟨hx, hy₁, hy₂⟩)
      · have hy : 0 < y := (g_sqrt_nonneg hx.1.le).trans_lt hy₁
        rw [abs_of_pos hy]
        exact ⟨hx, hy₂, Or.inl hy₁⟩
      · exact ⟨⟨hl2.trans hx.1, hx.2⟩, abs_lt.2 ⟨hy₁, hy₂⟩, Or.inr hx.1⟩
      · have hy : y < 0 := hy₂.trans_le (neg_nonpos.2 (g_sqrt_nonneg hx.1.le))
        rw [abs_of_neg hy]
        exact ⟨hx, by linarith, Or.inl (by linarith)⟩
  have hRc : IsPreconnected R := by
    -- 共通点 (x₀, ±y₀)（x₀ = (3/2) log 2，y₀ = g(e^{x₀/2})/2）
    obtain ⟨x₀, hx₀def⟩ : ∃ x₀ : ℝ, x₀ = 3 / 2 * Real.log 2 := ⟨_, rfl⟩
    have hx₀ : x₀ ∈ Ioo 0 (2 * Real.log 2) := ⟨by rw [hx₀def]; positivity, by linarith⟩
    have hx₀' : x₀ ∈ Ioo (Real.log 2) (2 * Real.log 2) := ⟨by linarith, by linarith⟩
    have hy₀ := g_exp_pos hx₀
    have h₁ := g_sqrt_eq_zero hx₀'.1.le
    rw [hRU]
    refine IsPreconnected.union (x₀, -(g (Real.exp (x₀ / 2)) / 2))
      (Or.inr ⟨hx₀', by simp only; linarith, by simp only; linarith⟩)
      ⟨hx₀, by simp only; linarith, by simp only; linarith⟩
      (IsPreconnected.union (x₀, g (Real.exp (x₀ / 2)) / 2)
        ⟨hx₀, by simp only; linarith, by simp only; linarith⟩
        ⟨hx₀', by simp only; linarith, by simp only; linarith⟩ ?_ ?_) ?_
    · exact isPreconnected_regionBetween continuous_g_sqrt continuous_g_exp
        fun x hx ↦ g_sqrt_lt_g_exp hx
    · exact isPreconnected_regionBetween (u := fun x ↦ -g (Real.exp (x / 2)))
        continuous_g_exp.neg continuous_g_exp
        fun x hx ↦ by linarith [g_exp_pos ⟨hl2.trans hx.1, hx.2⟩]
    · exact isPreconnected_regionBetween (u := fun x ↦ -g (Real.exp (x / 2)))
        (v := fun x ↦ -g √(max (2 - Real.exp x) 0)) continuous_g_exp.neg continuous_g_sqrt.neg
        fun x hx ↦ neg_lt_neg (g_sqrt_lt_g_exp hx)
  -- R は有界
  have hRb : Bornology.IsBounded R := by
    refine (isBounded_between continuous_g_exp.neg continuous_g_exp 0 (2 * Real.log 2)).subset ?_
    rintro ⟨x, y⟩ ⟨hx, hy₂, -⟩
    exact ⟨Ioo_subset_Icc_self hx, (abs_le.1 hy₂.le)⟩
  ext p
  constructor
  · rintro ⟨hpC, hb⟩
    by_contra hpR
    revert hb
    -- R の外の点は遠くへ行ける
    obtain ⟨x, y⟩ := p
    have hle : ∀ q ∈ C, 0 ≤ q.1 ∧ q.1 ≤ 2 * Real.log 2 ∧ |q.2| ≤ g (Real.exp (q.1 / 2)) := by
      intro q hq
      rcases (mem_C_iff_abs q).1 hq with ⟨hx, h⟩ | ⟨hx, h⟩
      · have hx' : q.1 ∈ Icc 0 (2 * Real.log 2) := ⟨hx.1, by linarith [hx.2]⟩
        exact ⟨hx.1, hx'.2, h ▸ g_sqrt_le_g_exp hx'⟩
      · exact ⟨hx.1, hx.2, h.le⟩
    rcases lt_or_ge x 0 with hx | hx₀
    · exact not_isBounded_connectedComponentIn_of_left fun q hq _ ↦ hx.trans_le (hle q hq).1
    rcases lt_or_ge (2 * Real.log 2) x with hx | hx₁
    · exact not_isBounded_connectedComponentIn_of_right fun q hq _ ↦
        (hle q hq).2.1.trans_lt hx
    rcases lt_or_ge (g (Real.exp (x / 2))) |y| with hy | hy₂
    · -- |y| > g(e^{x/2}) なら上または下へ
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy
        refine not_isBounded_connectedComponentIn_of_above fun q hq hqx ↦ ?_
        have := (hle q hq).2.2
        rw [hqx] at this
        exact (le_abs_self _).trans_lt (this.trans_lt hy)
      · rw [abs_of_neg hy0] at hy
        refine not_isBounded_connectedComponentIn_of_below fun q hq hqx ↦ ?_
        have := (hle q hq).2.2
        rw [hqx] at this
        linarith [neg_abs_le q.2]
    rcases lt_or_ge |y| (g √(max (2 - Real.exp x) 0)) with hy | hy₁
    · -- |y| < g(√(2 - eˣ)) なら左へ（C₁ の左側は y 軸の左へ抜けている）
      refine not_isBounded_connectedComponentIn_of_left fun q hq hqy ↦ ?_
      dsimp only at hqy ⊢
      by_contra hqx
      push Not at hqx
      have hq0 := (hle q hq).1
      have hanti := g_sqrt_anti hq0 hqx
      rcases (mem_C_iff_abs q).1 hq with ⟨-, h⟩ | ⟨hx', h⟩
      · rw [hqy] at h
        linarith
      · rw [hqy] at h
        linarith [g_sqrt_le_g_exp hx']
    · exact absurd (hCK ⟨hpC, ⟨hx₀, hx₁⟩, hy₁, hy₂⟩) hpR
  · intro hp
    refine ⟨hRC hp, ?_⟩
    rw [connectedComponentIn_eq_of_isOpen hRo hKc hRK hRC hCK hRc hp]
    exact hRb

/-- E は 0 ≤ x ≤ 2 log 2，g(√(2 - eˣ)) ≤ |y| ≤ g(e^{x/2}) の表す図形。 -/
theorem E_eq : E = {p : ℝ × ℝ | p.1 ∈ Icc 0 (2 * Real.log 2) ∧
    g √(max (2 - Real.exp p.1) 0) ≤ |p.2| ∧ |p.2| ≤ g (Real.exp (p.1 / 2))} := by
  have hl2 := Real.log_pos one_lt_two
  rw [E, enclosed, enclosed_C_eq]
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (continuous_g_sqrt.comp continuous_fst)
        (continuous_abs.comp continuous_snd)).inter
        (isClosed_le (continuous_abs.comp continuous_snd) (continuous_g_exp.comp continuous_fst))))
    rintro ⟨x, y⟩ ⟨hx, hy₂, hy₁⟩
    refine ⟨Ioo_subset_Icc_self hx, ?_, hy₂.le⟩
    rcases hy₁ with h | h
    · exact h.le
    · rw [g_sqrt_eq_zero h.le]
      exact abs_nonneg y
  · -- y ≥ 0 の部分は C₁ と C₂ の間の部分の閉包，y ≤ 0 の部分はその対称移動の閉包
    have hU := closure_regionBetween continuous_g_sqrt continuous_g_exp
      (mul_pos two_pos hl2) fun x hx ↦ g_sqrt_lt_g_exp hx
    have hL := closure_regionBetween (u := fun x ↦ -g (Real.exp (x / 2)))
      (v := fun x ↦ -g √(max (2 - Real.exp x) 0)) continuous_g_exp.neg continuous_g_sqrt.neg
      (mul_pos two_pos hl2) fun x hx ↦ neg_lt_neg (g_sqrt_lt_g_exp hx)
    rintro ⟨x, y⟩ ⟨hx, hy₁, hy₂⟩
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy] at hy₁ hy₂
      have : (x, y) ∈ closure (regionBetween (fun x ↦ g √(max (2 - Real.exp x) 0))
          (fun x ↦ g (Real.exp (x / 2))) (Ioo 0 (2 * Real.log 2))) := by
        rw [hU]
        exact ⟨hx, hy₁, hy₂⟩
      refine closure_mono ?_ this
      rintro ⟨x, y⟩ ⟨hx, hy₁, hy₂⟩
      have hy : 0 < y := (g_sqrt_nonneg hx.1.le).trans_lt hy₁
      exact ⟨hx, by rwa [abs_of_pos hy], Or.inl (by rwa [abs_of_pos hy])⟩
    · rw [abs_of_neg hy] at hy₁ hy₂
      have : (x, y) ∈ closure (regionBetween (fun x ↦ -g (Real.exp (x / 2)))
          (fun x ↦ -g √(max (2 - Real.exp x) 0)) (Ioo 0 (2 * Real.log 2))) := by
        rw [hL]
        exact ⟨hx, by simp only; linarith, by simp only; linarith⟩
      refine closure_mono ?_ this
      rintro ⟨x, y⟩ ⟨hx, hy₁, hy₂⟩
      have hy : y < 0 := hy₂.trans_le (neg_nonpos.2 (g_sqrt_nonneg hx.1.le))
      simp only at hy₁ hy₂
      exact ⟨hx, by rw [abs_of_neg hy]; linarith, Or.inl (by rw [abs_of_neg hy]; linarith)⟩

/-- (6) E の面積は T = 40/9 - (8√2/3) log(1 + √2)。 -/
theorem part6 :
    (volume E).toReal = 40 / 9 - 8 * √2 / 3 * Real.log (1 + √2) := by
  have hl2 := Real.log_pos one_lt_two
  -- E は x 軸に関して対称なので，T = 2 × (y ≥ 0 の部分の面積)
  have hsymm : ∀ p ∈ E, (p.1, -p.2) ∈ E := by
    rw [E_eq]
    rintro ⟨x, y⟩ ⟨hx, hy₁, hy₂⟩
    exact ⟨hx, by rwa [abs_neg], by rwa [abs_neg]⟩
  have hm : NullMeasurableSet E := by
    rw [E_eq]
    exact ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (continuous_g_sqrt.comp continuous_fst)
        (continuous_abs.comp continuous_snd)).inter
        (isClosed_le (continuous_abs.comp continuous_snd)
          (continuous_g_exp.comp continuous_fst)))).measurableSet.nullMeasurableSet
  -- y ≥ 0 の部分は 0 ≤ x ≤ 2 log 2，g(√(2 - eˣ)) ≤ y ≤ g(e^{x/2})
  have hupper : E ∩ {p | 0 ≤ p.2} = {p : ℝ × ℝ | p.1 ∈ Icc 0 (2 * Real.log 2) ∧
      p.2 ∈ Icc (g √(max (2 - Real.exp p.1) 0)) (g (Real.exp (p.1 / 2)))} := by
    rw [E_eq]
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx, hy₁, hy₂⟩, hy⟩
      rw [abs_of_nonneg hy] at hy₁ hy₂
      exact ⟨hx, hy₁, hy₂⟩
    · rintro ⟨hx, hy₁, hy₂⟩
      have hy : 0 ≤ y := (g_sqrt_nonneg hx.1).trans hy₁
      rw [abs_of_nonneg hy]
      exact ⟨⟨hx, hy₁, hy₂⟩, hy⟩
  rw [volume_eq_two_mul_of_symm_xAxis' hsymm hm, hupper, ENNReal.toReal_mul,
    area_between continuous_g_sqrt.measurable continuous_g_exp.measurable
      (mul_pos two_pos hl2).le continuous_g_sqrt.integrableOn_Icc
      continuous_g_exp.integrableOn_Icc fun x hx ↦ g_sqrt_le_g_exp hx,
    intervalIntegral.integral_sub (continuous_g_exp.intervalIntegrable _ _)
      (continuous_g_sqrt.intervalIntegrable _ _), integral_g_exp,
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_g_sqrt.intervalIntegrable 0 (Real.log 2))
      (continuous_g_sqrt.intervalIntegrable (Real.log 2) (2 * Real.log 2))]
  -- log 2 ≤ x ≤ 2 log 2 では g(√(2 - eˣ)) = 0
  have hzero : ∫ x in Real.log 2..2 * Real.log 2, g √(max (2 - Real.exp x) 0) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (by linarith)] at hx
    exact g_sqrt_eq_zero hx.1
  rw [hzero, integral_g_sqrt, integral_g_mul_div]
  norm_num
  ring

namespace Alt.DirectIntegral

/-- (5) 別解（x で直接積分）：C₂ は y = g(e^{x/2}) = (4/3)e^{x/2} - (1/3)e^{3x/2} のグラフなので，
S₂ = ∫₀^{2 log 2} {(4/3)e^{x/2} - (1/3)e^{3x/2}} dx
= [(8/3)e^{x/2} - (2/9)e^{3x/2}]₀^{2 log 2} = 10/9。 -/
theorem part5 : (volume D₂).toReal = 10 / 9 := by
  rw [D₂_eq, area_between measurable_const continuous_g_exp.measurable
    (mul_pos two_pos (Real.log_pos one_lt_two)).le continuous_const.integrableOn_Icc
    (continuous_g_exp.integrableOn_Icc) fun _ hx ↦ g_exp_nonneg hx]
  simp only [sub_zero]
  -- 原始関数 F(x) = (8/3)e^{x/2} - (2/9)e^{3x/2}
  have hderiv : ∀ x ∈ uIcc 0 (2 * Real.log 2), HasDerivAt
      (fun x ↦ 8 / 3 * Real.exp (x / 2) - 2 / 9 * Real.exp (3 * x / 2))
      (g (Real.exp (x / 2))) x := by
    intro x _
    have h₁ := ((((hasDerivAt_id x).div_const 2).exp).const_mul (8 / 3)).sub
      ((((hasDerivAt_id x).const_mul 3).div_const 2).exp.const_mul (2 / 9))
    refine h₁.congr_deriv ?_
    have h3 : Real.exp (3 * x / 2) = Real.exp (x / 2) ^ 3 := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    simp only [id, h3, g]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_g_exp.intervalIntegrable _ _)]
  have h₂ : Real.exp (2 * Real.log 2 / 2) = 2 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log two_pos]
  have h₃ : Real.exp (3 * (2 * Real.log 2) / 2) = 8 := by
    rw [show 3 * (2 * Real.log 2) / 2 = 3 * Real.log 2 by ring, ← Real.log_rpow two_pos,
      Real.exp_log (by positivity)]
    norm_num
  simp only [h₂, h₃, mul_zero, zero_div, Real.exp_zero]
  norm_num

end Alt.DirectIntegral

end NyushiMath.UEC.Y2025.LateScience.Problem02
