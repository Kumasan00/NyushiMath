module

public import Mathlib
import NyushiMath.Lib.Antiderivative
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Volume

/-!
# 電気通信大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/Science/Problem01/README.md)

f, g は ℝ 上の関数として定義し，定義域 -π/2 < x < π/2 は各主張の仮定・集合で制限する。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.Science.Problem01

open MeasureTheory Set Real

/-- f(x) = tan x + (√3/2) cos x（-π/2 < x < π/2 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := tan x + √3 / 2 * cos x

/-- g(x) = (√3/2) cos x + (2/√3) sin x（-π/2 < x < π/2 で考える）。 -/
noncomputable def g (x : ℝ) : ℝ := √3 / 2 * cos x + 2 / √3 * sin x

/-- -π/2 < x < π/2 では cos x > 0。 -/
theorem cos_pos_of_mem {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo hx

/-- h(x) = g(x) - f(x) = sin x (2/√3 - 1/cos x)（cos x ≠ 0）。 -/
theorem g_sub_f {x : ℝ} (hc : cos x ≠ 0) : g x - f x = sin x * (2 / √3 - 1 / cos x) := by
  have h3 : √3 ≠ 0 := by positivity
  simp only [f, g, tan_eq_sin_div_cos]
  field_simp
  ring

/-- cos x > 0 のとき，2/√3 - 1/cos x ≥ 0 ⟺ cos x ≥ √3/2。 -/
theorem factor_nonneg_iff {x : ℝ} (hc : 0 < cos x) :
    0 ≤ 2 / √3 - 1 / cos x ↔ √3 / 2 ≤ cos x := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [sub_nonneg, div_le_div_iff₀ hc h3, div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- cos x > 0 のとき，2/√3 - 1/cos x ≤ 0 ⟺ cos x ≤ √3/2。 -/
theorem factor_nonpos_iff {x : ℝ} (hc : 0 < cos x) :
    2 / √3 - 1 / cos x ≤ 0 ↔ cos x ≤ √3 / 2 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [sub_nonpos, div_le_div_iff₀ h3 hc, le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- -π/2 < x < π/2 で，cos x ≥ √3/2 ⟺ |x| ≤ π/6。 -/
theorem sqrt3_div_two_le_cos_iff {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    √3 / 2 ≤ cos x ↔ |x| ≤ π / 6 := by
  rw [← cos_pi_div_six, ← cos_abs x]
  have hx' : |x| < π / 2 := abs_lt.2 hx
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) h'
    linarith
  · intro h
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [pi_pos]) h

/-- -π/2 < x < π/2 で，cos x ≤ √3/2 ⟺ |x| ≥ π/6。 -/
theorem cos_le_sqrt3_div_two_iff {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    cos x ≤ √3 / 2 ↔ π / 6 ≤ |x| := by
  rw [← cos_pi_div_six, ← cos_abs x]
  have hx' : |x| < π / 2 := abs_lt.2 hx
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [pi_pos]) h'
    linarith
  · intro h
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) h

/-- -π/2 < x < π/2 で，sin x ≥ 0 ⟺ x ≥ 0。 -/
theorem sin_nonneg_iff {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) : 0 ≤ sin x ↔ 0 ≤ x := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    linarith [sin_neg_of_neg_of_neg_pi_lt h' (by linarith [hx.1, pi_pos])]
  · intro h
    exact sin_nonneg_of_nonneg_of_le_pi h (by linarith [hx.2, pi_pos])

/-- -π/2 < x < π/2 で，sin x ≤ 0 ⟺ x ≤ 0。 -/
theorem sin_nonpos_iff {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) : sin x ≤ 0 ↔ x ≤ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    linarith [sin_pos_of_pos_of_lt_pi h' (by linarith [hx.2, pi_pos])]
  · intro h
    exact sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [hx.1, pi_pos])

/-- (1) f(x) ≤ g(x) をみたす x の範囲は -π/2 < x ≤ -π/6 または 0 ≤ x ≤ π/6。 -/
theorem part1 :
    {x | x ∈ Ioo (-(π / 2)) (π / 2) ∧ f x ≤ g x} = Ioc (-(π / 2)) (-(π / 6)) ∪ Icc 0 (π / 6) := by
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨hx, hfg⟩
    have hc := cos_pos_of_mem hx
    have h := sub_nonneg.2 hfg
    rw [g_sub_f hc.ne', mul_nonneg_iff, sin_nonneg_iff hx, factor_nonneg_iff hc,
      sqrt3_div_two_le_cos_iff hx, sin_nonpos_iff hx, factor_nonpos_iff hc,
      cos_le_sqrt3_div_two_iff hx] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [abs_of_nonneg h₁] at h₂
      exact Or.inr ⟨h₁, h₂⟩
    · rw [abs_of_nonpos h₁] at h₂
      exact Or.inl ⟨hx.1, by linarith⟩
  · intro h
    have hx : x ∈ Ioo (-(π / 2)) (π / 2) := by
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨h₁, by linarith [pi_pos]⟩
      · exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have hc := cos_pos_of_mem hx
    refine ⟨hx, sub_nonneg.1 ?_⟩
    rw [g_sub_f hc.ne', mul_nonneg_iff, sin_nonneg_iff hx, factor_nonneg_iff hc,
      sqrt3_div_two_le_cos_iff hx, sin_nonpos_iff hx, factor_nonpos_iff hc,
      cos_le_sqrt3_div_two_iff hx]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have h0 : x ≤ 0 := by linarith [pi_pos]
      exact Or.inr ⟨h0, by rw [abs_of_nonpos h0]; linarith⟩
    · exact Or.inl ⟨h₁, by rw [abs_of_nonneg h₁]; exact h₂⟩

/-- f は -π/2 < x < π/2 で連続。 -/
theorem continuousOn_f : ContinuousOn f (Ioo (-(π / 2)) (π / 2)) := by
  intro x hx
  have hc := (cos_pos_of_mem hx).ne'
  refine ContinuousAt.continuousWithinAt ?_
  unfold f
  exact (continuousAt_tan.2 hc).add (by fun_prop)

/-- 曲線 y = f(x) と x 軸の共有点が存在する。 -/
theorem exists_alpha : ∃ α ∈ Ioo (-(π / 2)) (π / 2), f α = 0 := by
  -- f(-π/3) = -√3 + √3/4 < 0 < √3/2 = f(0) と中間値の定理
  have h3 : (0 : ℝ) < √3 := by positivity
  have hsub : Icc (-(π / 3)) 0 ⊆ Ioo (-(π / 2)) (π / 2) := fun x hx ↦
    ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
  have hl : f (-(π / 3)) ≤ 0 := by
    simp only [f, tan_neg, cos_neg, tan_pi_div_three, cos_pi_div_three]
    linarith
  have hr : 0 ≤ f 0 := by
    simp only [f, tan_zero, cos_zero, mul_one, zero_add]
    positivity
  obtain ⟨α, hα, hfα⟩ := intermediate_value_Icc (by linarith [pi_pos])
    (continuousOn_f.mono hsub) ⟨hl, hr⟩
  exact ⟨α, hsub hα, hfα⟩

/-- 曲線 y = g(x) と x 軸の共有点が存在する。 -/
theorem exists_beta : ∃ β ∈ Ioo (-(π / 2)) (π / 2), g β = 0 := by
  -- g(-π/3) = √3/4 - 1 < 0 < √3/2 = g(0) と中間値の定理
  have h3 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3' : (0 : ℝ) < √3 := by positivity
  have hsub : Icc (-(π / 3)) 0 ⊆ Ioo (-(π / 2)) (π / 2) := fun x hx ↦
    ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
  have hl : g (-(π / 3)) ≤ 0 := by
    simp only [g, sin_neg, cos_neg, sin_pi_div_three, cos_pi_div_three]
    have : 2 / √3 * -(√3 / 2) = -1 := by field_simp
    linarith
  have hr : 0 ≤ g 0 := by
    simp only [g, cos_zero, sin_zero, mul_one, mul_zero, add_zero]
    positivity
  obtain ⟨β, hβ, hgβ⟩ := intermediate_value_Icc (by linarith [pi_pos])
    (by unfold g; fun_prop : Continuous g).continuousOn ⟨hl, hr⟩
  exact ⟨β, hsub hβ, hgβ⟩

/-- f(α) = 0 のとき，s = sin α は √3 s² - 2s - √3 = 0（両辺に cos α を掛け，cos² α = 1 - sin² α）。 -/
theorem sin_alpha_quadratic {α : ℝ} (hα : α ∈ Ioo (-(π / 2)) (π / 2)) (hfα : f α = 0) :
    √3 * sin α ^ 2 - 2 * sin α - √3 = 0 := by
  have hc := (cos_pos_of_mem hα).ne'
  simp only [f, tan_eq_sin_div_cos] at hfα
  field_simp at hfα
  linear_combination (-1) * hfα + √3 * sin_sq_add_cos_sq α

/-- f(α) = 0 のとき sin α = -√3/3（解の公式で sin α = √3 または -1/√3，sin α < 1 < √3）。 -/
theorem sin_alpha {α : ℝ} (hα : α ∈ Ioo (-(π / 2)) (π / 2)) (hfα : f α = 0) :
    sin α = -(√3 / 3) := by
  have hq := sin_alpha_quadratic hα hfα
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h1 : 1 < √3 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfac : (√3 * sin α + 1) * (sin α - √3) = 0 := by linear_combination hq - sin α * h3
  rcases mul_eq_zero.1 hfac with h | h
  · have : √3 * (sin α + √3 / 3) = 0 := by linear_combination h + h3 / 3
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · linarith [sin_le_one α]

/-- g(β) = 0 のとき tan β = -3/4。 -/
theorem tan_beta {β : ℝ} (hβ : β ∈ Ioo (-(π / 2)) (π / 2)) (hgβ : g β = 0) :
    tan β = -(3 / 4) := by
  have hc := (cos_pos_of_mem hβ).ne'
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  simp only [g] at hgβ
  rw [tan_eq_sin_div_cos]
  field_simp at hgβ ⊢
  linear_combination hgβ - cos β * h3

/-- tan θ = t のとき cos² θ = 1/(1 + t²)（1 + tan² θ = 1/cos² θ）。 -/
theorem cos_sq_of_tan {θ t : ℝ} (hc : 0 < cos θ) (ht : tan θ = t) :
    cos θ ^ 2 = 1 / (1 + t ^ 2) := by
  rw [← inv_one_add_tan_sq hc.ne', ht, one_div]

/-- g(β) = 0 のとき sin β = -3/5（cos² β = 16/25，cos β = 4/5，sin β = cos β tan β）。 -/
theorem sin_beta {β : ℝ} (hβ : β ∈ Ioo (-(π / 2)) (π / 2)) (hgβ : g β = 0) :
    sin β = -(3 / 5) := by
  have hc := cos_pos_of_mem hβ
  have ht := tan_beta hβ hgβ
  have hsq := cos_sq_of_tan hc ht
  have hcos : cos β = 4 / 5 := by nlinarith
  have : sin β = cos β * tan β := by
    rw [tan_eq_sin_div_cos]
    field_simp
  rw [this, ht, hcos]
  norm_num

/-- (2) 曲線 y = f(x) と x 軸の共有点の x 座標を α，曲線 y = g(x) と x 軸の共有点の x 座標を β と
するとき，sin α = -√3/3，sin β = -3/5。 -/
theorem part2 (α β : ℝ) (hα : α ∈ Ioo (-(π / 2)) (π / 2)) (hfα : f α = 0)
    (hβ : β ∈ Ioo (-(π / 2)) (π / 2)) (hgβ : g β = 0) :
    sin α = -(√3 / 3) ∧ sin β = -(3 / 5) :=
  ⟨sin_alpha hα hfα, sin_beta hβ hgβ⟩

/-- g'(x) = -(√3/2) sin x + (2/√3) cos x。 -/
theorem hasDerivAt_g (x : ℝ) : HasDerivAt g (-(√3 / 2) * sin x + 2 / √3 * cos x) x := by
  have hg : g = fun y ↦ √3 / 2 * cos y + 2 / √3 * sin y := rfl
  rw [hg]
  exact (((hasDerivAt_cos x).const_mul (√3 / 2)).add
    ((hasDerivAt_sin x).const_mul (2 / √3))).congr_deriv (by ring)

/-- g(x) ≤ 5/(2√3)（g(x)² ≤ (3/4 + 4/3)(cos² x + sin² x) = 25/12）。 -/
theorem g_le (x : ℝ) : g x ≤ 5 / (2 * √3) := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have hsq : g x ^ 2 ≤ (5 / (2 * √3)) ^ 2 := by
    have hab : (√3 / 2) ^ 2 + (2 / √3) ^ 2 = (5 / (2 * √3)) ^ 2 := by
      rw [div_pow, div_pow, div_pow, mul_pow, h3]
      norm_num
    have key : (5 / (2 * √3)) ^ 2 - g x ^ 2 = (2 / √3 * cos x - √3 / 2 * sin x) ^ 2 := by
      simp only [g]
      linear_combination (-1) * hab - ((√3 / 2) ^ 2 + (2 / √3) ^ 2) * sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (2 / √3 * cos x - √3 / 2 * sin x)]
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

/-- g は -π/2 < x < π/2 のある点で極値をとる。 -/
theorem exists_gamma : ∃ γ ∈ Ioo (-(π / 2)) (π / 2), IsLocalExtr g γ := by
  -- γ = arcsin(4/5) で g は最大値 5/(2√3) をとる
  refine ⟨arcsin (4 / 5), ⟨neg_pi_div_two_lt_arcsin.2 (by norm_num),
    arcsin_lt_pi_div_two.2 (by norm_num)⟩, Or.inr (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  have hs : sin (arcsin (4 / 5)) = 4 / 5 := sin_arcsin (by norm_num) (by norm_num)
  have hc : cos (arcsin (4 / 5)) = 3 / 5 := by
    rw [cos_arcsin, show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have : g (arcsin (4 / 5)) = 5 / (2 * √3) := by
    simp only [g, hs, hc]
    field_simp
    nlinarith
  rw [this]
  exact g_le x

/-- g が x = γ で極値をとるとき g'(γ) = 0 から tan γ = 4/3。 -/
theorem tan_gamma {γ : ℝ} (hγ : γ ∈ Ioo (-(π / 2)) (π / 2)) (hext : IsLocalExtr g γ) :
    tan γ = 4 / 3 := by
  have hc := (cos_pos_of_mem hγ).ne'
  have h0 := hext.hasDerivAt_eq_zero (hasDerivAt_g γ)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  rw [tan_eq_sin_div_cos]
  field_simp at h0 ⊢
  linear_combination (-1) * h0 - sin γ * h3

/-- (3) g(x) が x = γ で極値をとるとき，sin γ = 4/5。 -/
theorem part3 (γ : ℝ) (hγ : γ ∈ Ioo (-(π / 2)) (π / 2)) (hext : IsLocalExtr g γ) :
    sin γ = 4 / 5 := by
  -- cos² γ = 9/25，cos γ = 3/5，sin γ = cos γ tan γ
  have hc := cos_pos_of_mem hγ
  have ht := tan_gamma hγ hext
  have hsq := cos_sq_of_tan hc ht
  have hcos : cos γ = 3 / 5 := by nlinarith
  have : sin γ = cos γ * tan γ := by
    rw [tan_eq_sin_div_cos]
    field_simp
  rw [this, ht, hcos]
  norm_num

/-- tan² x = 1/cos² x - 1。 -/
theorem tan_sq_eq {x : ℝ} (hc : cos x ≠ 0) : tan x ^ 2 = 1 / cos x ^ 2 - 1 := by
  rw [tan_eq_sin_div_cos]
  field_simp
  linarith [sin_sq_add_cos_sq x]

/-- (tan x - x)' = 1/cos² x - 1 = tan² x（-π/2 < x < π/2）。 -/
theorem hasDerivAt_tan_sub_id {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun x ↦ tan x - x) (tan x ^ 2) x := by
  have hc := (cos_pos_of_mem hx).ne'
  rw [tan_sq_eq hc]
  exact (hasDerivAt_tan hc).sub (hasDerivAt_id x)

/-- (4) I = ∫ tan² x dx = tan x - x + C（C は積分定数）：-π/2 < x < π/2 で F' = tan² x となる
F は tan x - x + C の形の関数に限る。 -/
theorem part4 (F : ℝ → ℝ) :
    (∀ x ∈ Ioo (-(π / 2)) (π / 2), HasDerivAt F (tan x ^ 2) x) ↔
      ∃ C, ∀ x ∈ Ioo (-(π / 2)) (π / 2), F x = tan x - x + C :=
  NyushiMath.hasDerivAt_iff_exists_eq_add isOpen_Ioo isPreconnected_Ioo
    fun _ hx ↦ hasDerivAt_tan_sub_id hx

/-- 曲線 y = f(x)（0 ≤ x < π/2）。 -/
def curveF : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 0 (π / 2) ∧ p.2 = f p.1}

/-- 曲線 y = g(x)（0 ≤ x < π/2）。 -/
def curveG : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 0 (π / 2) ∧ p.2 = g p.1}

/-- 0 ≤ x < π/2 の範囲で曲線 y = f(x) と y = g(x) で囲まれた部分 D：2曲線（0 ≤ x < π/2 の部分）の
いずれの上にもない点のうち，これらを横切らずに行ける範囲（2曲線の和集合の補集合の連結成分）が
有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def D : Set (ℝ × ℝ) :=
  closure {p | p ∉ curveF ∪ curveG ∧
    Bornology.IsBounded (connectedComponentIn (curveF ∪ curveG)ᶜ p)}

/-- D を x 軸のまわりに1回転させてできる立体：D の点 (x, y) を x 軸のまわりに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- 0 < x < π/6 では f(x) < g(x)（sin x > 0，cos x > √3/2 より 2/√3 - 1/cos x > 0）。 -/
theorem f_lt_g {x : ℝ} (hx : x ∈ Ioo 0 (π / 6)) : f x < g x := by
  have hx' : x ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
  have hc := cos_pos_of_mem hx'
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
  have hcos : √3 / 2 < cos x := by
    rw [← cos_pi_div_six]
    exact cos_lt_cos_of_nonneg_of_le_pi hx.1.le (by linarith [pi_pos]) hx.2
  have h3 : (0 : ℝ) < √3 := by positivity
  have hfac : 0 < 2 / √3 - 1 / cos x := by
    rw [sub_pos, div_lt_div_iff₀ hc h3]
    linarith
  have := g_sub_f hc.ne'
  nlinarith [mul_pos hs hfac]

/-- f(0) = g(0) = √3/2。 -/
theorem f_zero_eq_g_zero : f 0 = g 0 := by
  simp [f, g]

/-- f(π/6) = g(π/6)（g(π/6) - f(π/6) = sin(π/6)(2/√3 - 1/cos(π/6)) = 0）。 -/
theorem f_pi_div_six_eq_g : f (π / 6) = g (π / 6) := by
  have hc : cos (π / 6) ≠ 0 := by rw [cos_pi_div_six]; positivity
  have := g_sub_f hc
  have h3 : √3 ≠ 0 := by positivity
  rw [cos_pi_div_six, show 2 / √3 - 1 / (√3 / 2) = 0 by field_simp; ring, mul_zero] at this
  linarith

/-- 0 ≤ x ≤ π/6 では f(x) ≤ g(x)（(1) より）。 -/
theorem f_le_g {x : ℝ} (hx : x ∈ Icc 0 (π / 6)) : f x ≤ g x := by
  have : x ∈ Ioc (-(π / 2)) (-(π / 6)) ∪ Icc 0 (π / 6) := Or.inr hx
  rw [← part1] at this
  exact this.2

/-- π/6 < x < π/2 では g(x) < f(x)（(1) より）。 -/
theorem g_lt_f {x : ℝ} (hx : x ∈ Ioo (π / 6) (π / 2)) : g x < f x := by
  have hx' : x ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hx.1, pi_pos], hx.2⟩
  by_contra h
  push Not at h
  have : x ∈ {x | x ∈ Ioo (-(π / 2)) (π / 2) ∧ f x ≤ g x} := ⟨hx', h⟩
  rw [part1] at this
  rcases this with h' | h'
  · linarith [h'.2, hx.1, pi_pos]
  · linarith [h'.2, hx.1]

/-- 0 ≤ x ≤ π/6 では f(x) ≥ 0（D は x 軸より上にある）。 -/
theorem f_nonneg {x : ℝ} (hx : x ∈ Icc 0 (π / 6)) : 0 ≤ f x := by
  have hx' : x ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
  have := tan_nonneg_of_nonneg_of_le_pi_div_two hx.1 (by linarith [hx.2, pi_pos])
  have := (cos_pos_of_mem hx').le
  unfold f
  positivity

/-- g(x) < 3/2（g(x) ≤ 5/(2√3) < 3/2）。 -/
theorem g_lt_three_halves (x : ℝ) : g x < 3 / 2 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have : 5 / (2 * √3) < 3 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [g_le x]

/-- π/3 ≤ x < π/2 では f(x) > 3/2（tan x ≥ tan(π/3) = √3 > 3/2，cos x > 0）。 -/
theorem three_halves_lt_f {x : ℝ} (hx : x ∈ Ico (π / 3) (π / 2)) : 3 / 2 < f x := by
  have hx' : x ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hx.1, pi_pos], hx.2⟩
  have ht : √3 ≤ tan x := by
    rw [← tan_pi_div_three]
    exact strictMonoOn_tan.monotoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx' hx.1
  have hc := (cos_pos_of_mem hx').le
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have : 3 / 2 < √3 := by nlinarith
  unfold f
  nlinarith [mul_nonneg h3'.le hc]

/-- f を 0 ≤ x ≤ π/6 に制限して両側に定数でのばした関数（D を2つの連続なグラフで挟むのに使う）は
連続。 -/
theorem continuous_f_clamp : Continuous fun x ↦ f (max 0 (min x (π / 6))) := by
  refine (continuousOn_f.mono fun y (hy : y ∈ Icc 0 (π / 6)) ↦ ?_).comp_continuous
    (by fun_prop) fun x ↦ ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩
  exact ⟨by linarith [hy.1, pi_pos], by linarith [hy.2, pi_pos]⟩

/-- 0 ≤ x ≤ π/6 では，のばした関数の値は f(x)。 -/
theorem f_clamp_eq {x : ℝ} (hx : x ∈ Icc 0 (π / 6)) : f (max 0 (min x (π / 6))) = f x := by
  rw [min_eq_left hx.2, max_eq_right hx.1]

/-- D は 0 ≤ x ≤ π/6，f(x) ≤ y ≤ g(x) の表す図形（2曲線は x = 0，π/6 で交わり，その間で f < g。
π/6 < x < π/2 の2曲線の間の部分は x = π/2 の先へ抜けられるので有界でない）。 -/
theorem D_eq : D = {p | p.1 ∈ Icc 0 (π / 6) ∧ p.2 ∈ Icc (f p.1) (g p.1)} := by
  set u : ℝ → ℝ := fun x ↦ f (max 0 (min x (π / 6))) with hu_def
  have hu : Continuous u := continuous_f_clamp
  have hg : Continuous g := by unfold g; fun_prop
  have hpi := pi_pos
  have hIcc {x : ℝ} (hx : x ∈ Icc 0 (π / 6)) : u x = f x := f_clamp_eq hx
  have hIoo {x : ℝ} (hx : x ∈ Ioo 0 (π / 6)) : u x = f x := hIcc (Ioo_subset_Icc_self hx)
  -- x 座標が 0 ≤ x < π/2 の点は，2曲線のいずれかの上にあることと y = f(x) または y = g(x) が同じ
  have hmemS {q : ℝ × ℝ} : q ∈ curveF ∪ curveG ↔ q.1 ∈ Ico 0 (π / 2) ∧
      (q.2 = f q.1 ∨ q.2 = g q.1) := by
    simp only [curveF, curveG, mem_union, mem_ofPred_eq]
    tauto
  have huv : ∀ x ∈ Ioo 0 (π / 6), u x < g x := fun x hx ↦ (hIoo hx) ▸ f_lt_g hx
  have hS : ∀ q : ℝ × ℝ, q ∈ (curveF ∪ curveG)ᶜ → q.1 ∈ Ico 0 (π / 2) →
      q.2 ≠ f q.1 ∧ q.2 ≠ g q.1 := fun q hq hx ↦
    ⟨fun h ↦ hq (hmemS.2 ⟨hx, Or.inl h⟩), fun h ↦ hq (hmemS.2 ⟨hx, Or.inr h⟩)⟩
  have hb := closure_enclosed_eq_between (S := curveF ∪ curveG) hu hg
    (by positivity : (0 : ℝ) < π / 6)
    huv ?hRS ?hKS ?hout
  case hRS =>
    rintro q ⟨hx, h₁, h₂⟩ hq
    rw [hIoo hx] at h₁
    rcases (hmemS.1 hq).2 with h | h <;> rw [h] at h₁ h₂ <;> linarith
  case hKS =>
    rintro q hx ⟨h₁, h₂⟩ hq
    have hx' : q.1 ∈ Ico 0 (π / 2) := ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨hf, hg'⟩ := hS q hq hx'
    rw [hIcc hx] at h₁
    have h₁' := lt_of_le_of_ne h₁ (Ne.symm hf)
    have h₂' := lt_of_le_of_ne h₂ hg'
    have h0 : q.1 ≠ 0 := fun h ↦ by rw [h, f_zero_eq_g_zero] at h₁'; rw [h] at h₂'; linarith
    have h6 : q.1 ≠ π / 6 := fun h ↦ by
      rw [h, f_pi_div_six_eq_g] at h₁'; rw [h] at h₂'; linarith
    have hxo : q.1 ∈ Ioo 0 (π / 6) := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h6⟩
    exact ⟨hxo, by rw [hIoo hxo]; exact h₁', h₂'⟩
  case hout =>
    intro p hp hpR
    by_cases hx : p.1 ∈ Ico 0 (π / 2)
    · obtain ⟨hf, hg'⟩ := hS p hp hx
      -- p と x 座標が等しい S の点は (x, f(x)) と (x, g(x)) だけ
      have hvert : ∀ q ∈ curveF ∪ curveG, q.1 = p.1 → q.2 = f p.1 ∨ q.2 = g p.1 := by
        intro q hq hqp
        rw [← hqp]
        exact (hmemS.1 hq).2
      by_cases hle : p.1 ≤ π / 6
      · have hxI : p.1 ∈ Icc 0 (π / 6) := ⟨hx.1, hle⟩
        have hfg := f_le_g hxI
        by_cases hlt : p.2 < f p.1
        · exact not_isBounded_connectedComponentIn_of_below fun q hq hqp ↦ by
            rcases hvert q hq hqp with h | h <;> rw [h] <;> linarith
        · have hgt : g p.1 < p.2 := by
            by_contra hgt
            push Not at hlt hgt
            exact hpR (by
              have h₁ := lt_of_le_of_ne hlt (Ne.symm hf)
              have h₂ := lt_of_le_of_ne hgt hg'
              have h0 : p.1 ≠ 0 := fun h ↦ by
                rw [h, f_zero_eq_g_zero] at h₁; rw [h] at h₂; linarith
              have h6 : p.1 ≠ π / 6 := fun h ↦ by
                rw [h, f_pi_div_six_eq_g] at h₁; rw [h] at h₂; linarith
              have hxo : p.1 ∈ Ioo 0 (π / 6) :=
                ⟨lt_of_le_of_ne hxI.1 (Ne.symm h0), lt_of_le_of_ne hxI.2 h6⟩
              exact ⟨hxo, by rw [hIoo hxo]; exact h₁, h₂⟩)
          exact not_isBounded_connectedComponentIn_of_above fun q hq hqp ↦ by
            rcases hvert q hq hqp with h | h <;> rw [h] <;> linarith
      · push Not at hle
        have hxI : p.1 ∈ Ioo (π / 6) (π / 2) := ⟨hle, hx.2⟩
        have hgf := g_lt_f hxI
        by_cases hlt : p.2 < g p.1
        · exact not_isBounded_connectedComponentIn_of_below fun q hq hqp ↦ by
            rcases hvert q hq hqp with h | h <;> rw [h] <;> linarith
        by_cases hgt : f p.1 < p.2
        · exact not_isBounded_connectedComponentIn_of_above fun q hq hqp ↦ by
            rcases hvert q hq hqp with h | h <;> rw [h] <;> linarith
        -- g(x) < y < f(x) のとき：2曲線の間を通って点 (π/3, 3/2) へ行け，そこから右へ遠くへ行ける
        push Not at hlt hgt
        set R := regionBetween g f (Ioo (π / 6) (π / 2))
        have hR : IsPreconnected R := isPreconnected_regionBetween_of_continuousOn
          hg.continuousOn (continuousOn_f.mono fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩)
          fun x hx ↦ g_lt_f hx
        have hRS : R ⊆ (curveF ∪ curveG)ᶜ := by
          rintro q ⟨hqx, h₁, h₂⟩ hq
          rcases (hmemS.1 hq).2 with h | h <;> rw [h] at h₁ h₂ <;> linarith
        have hpR' : p ∈ R :=
          ⟨hxI, lt_of_le_of_ne hlt (Ne.symm hg'), lt_of_le_of_ne hgt hf⟩
        have hq₀ : ((π / 3, 3 / 2) : ℝ × ℝ) ∈ R :=
          ⟨⟨by linarith, by linarith⟩, g_lt_three_halves _,
            three_halves_lt_f ⟨le_rfl, by linarith⟩⟩
        rw [connectedComponentIn_eq (hR.subset_connectedComponentIn hpR' hRS hq₀)]
        refine not_isBounded_connectedComponentIn_of_right fun q hq hq2 ↦ ?_
        obtain ⟨hqx, h | h⟩ := hmemS.1 hq
        · by_contra hlt'
          push Not at hlt'
          have := three_halves_lt_f ⟨hlt', hqx.2⟩
          simp only at hq2 hlt'
          linarith
        · simp only at hq2
          linarith [g_lt_three_halves q.1]
    · -- 0 ≤ x < π/2 の外では，縦の直線は S と交わらない
      exact not_isBounded_connectedComponentIn_of_above fun q hq hqp ↦
        absurd (hqp ▸ (hmemS.1 hq).1) hx
  rw [D, hb]
  ext p
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hx, by rw [← hIcc hx]; exact hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx, by rw [hIcc hx]; exact hy⟩

/-- g(x)² - f(x)² = sin 2x + 2/3 - (2/3)cos 2x - tan² x - √3 sin x（cos x ≠ 0）。 -/
theorem g_sq_sub_f_sq {x : ℝ} (hc : cos x ≠ 0) :
    g x ^ 2 - f x ^ 2 = sin (2 * x) + 2 / 3 - 2 / 3 * cos (2 * x) - tan x ^ 2 - √3 * sin x := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have htc : tan x * cos x = sin x := by rw [tan_eq_sin_div_cos]; field_simp
  have h3' : √3 ≠ 0 := by positivity
  have h2 : 2 / √3 = 2 * √3 / 3 := by field_simp; rw [h3]
  rw [sin_two_mul, cos_two_mul]
  simp only [f, g, h2]
  linear_combination (4 / 3) * sin_sq_add_cos_sq x - √3 * htc +
    (2 / 3 * cos x * sin x + 4 / 9 * sin x ^ 2) * h3

/-- -π/2 < x < π/2 で
(-(1/2)cos 2x + (2/3)x - (1/3)sin 2x - tan x + x + √3 cos x)' = g(x)² - f(x)²。 -/
theorem hasDerivAt_antideriv {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun x ↦ -(1 / 2) * cos (2 * x) + 2 / 3 * x - 1 / 3 * sin (2 * x) - tan x + x +
      √3 * cos x) (g x ^ 2 - f x ^ 2) x := by
  have hc := (cos_pos_of_mem hx).ne'
  rw [g_sq_sub_f_sq hc, tan_sq_eq hc]
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have := ((((((h2.cos.const_mul (-(1 / 2))).add ((hasDerivAt_id x).const_mul (2 / 3))).sub
    (h2.sin.const_mul (1 / 3))).sub (hasDerivAt_tan hc)).add (hasDerivAt_id x)).add
    ((hasDerivAt_cos x).const_mul √3))
  refine this.congr_deriv ?_
  ring

/-- (5) D を x 軸のまわりに1回転させてできる立体の体積は V = π(7/4 + 5π/18 - 3√3/2)。 -/
theorem part5 : (volume solid).toReal = π * (7 / 4 + 5 * π / 18 - 3 * √3 / 2) := by
  have hpi := pi_pos
  have hsub : uIcc 0 (π / 6) ⊆ Ioo (-(π / 2)) (π / 2) := by
    rw [uIcc_of_le (by positivity)]
    exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- V = π∫_0^{π/6} (g(x)² - f(x)²) dx
  have hsolid : solid = {q : ℝ × ℝ × ℝ | q.1 ∈ Icc 0 (π / 6) ∧
      f (max 0 (min q.1 (π / 6))) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧
      q.2.1 ^ 2 + q.2.2 ^ 2 ≤ g q.1 ^ 2} := by
    rw [solid, D_eq, NyushiMath.solid_of_revolution_Icc_eq_of_nonneg (fun _ hx ↦ f_nonneg hx)
      fun _ hx ↦ f_le_g hx]
    ext q
    simp only [mem_ofPred_eq]
    exact and_congr_right fun hx ↦ by rw [f_clamp_eq hx]
  have hg : Continuous g := by unfold g; fun_prop
  rw [hsolid, NyushiMath.volume_solid_of_revolution hg continuous_f_clamp (by positivity)
    (fun _ hx ↦ by rw [f_clamp_eq hx]; exact f_nonneg hx)
    (fun _ hx ↦ by rw [f_clamp_eq hx]; exact f_le_g hx)]
  rw [intervalIntegral.integral_congr (g := fun x ↦ g x ^ 2 - f x ^ 2) fun x hx ↦ by
    rw [uIcc_of_le (by positivity)] at hx
    simp only [f_clamp_eq hx]]
  -- 原始関数で計算する
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hasDerivAt_antideriv (hsub hx))
    (ContinuousOn.intervalIntegrable ((hg.continuousOn.pow 2).sub
      ((continuousOn_f.mono hsub).pow 2)))]
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  rw [show 2 * (π / 6) = π / 3 by ring, cos_pi_div_three, sin_pi_div_three, tan_pi_div_six,
    cos_pi_div_six]
  simp only [mul_zero, cos_zero, sin_zero, tan_zero]
  congr 1
  field_simp
  linear_combination (1728 + 2592 * √3) * h3

end NyushiMath.UEC.Y2025.Science.Problem01
