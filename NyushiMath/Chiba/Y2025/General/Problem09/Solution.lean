module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 千葉大学 2025年度入試 文理共通 第9問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem09/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem09

/-- 関数 f の条件：3 次導関数 f'''(x) をもち（f，f'，f'' が微分可能），f'(0) = 0 であり，
すべての実数 x に対して f''(x) > 0，f'''(x) < 0。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Differentiable ℝ (deriv (deriv f)) ∧
    deriv f 0 = 0 ∧ (∀ x, 0 < deriv (deriv f) x) ∧ ∀ x, deriv (deriv (deriv f)) x < 0

/-- 条件を満たす関数 f が存在する。 -/
theorem exists_isF : ∃ f, IsF f := by
  -- f(x) = x + e^{-x} は f'(x) = 1 - e^{-x}，f''(x) = e^{-x}，f'''(x) = -e^{-x}
  have h1 : ∀ x : ℝ, HasDerivAt (fun x ↦ x + Real.exp (-x)) (1 - Real.exp (-x)) x := by
    intro x
    exact ((hasDerivAt_id' x).add (hasDerivAt_neg x).exp).congr_deriv (by ring)
  have h2 : ∀ x : ℝ, HasDerivAt (fun x ↦ 1 - Real.exp (-x)) (Real.exp (-x)) x := by
    intro x
    exact ((hasDerivAt_neg x).exp.const_sub 1).congr_deriv (by ring)
  have h3 : ∀ x : ℝ, HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-x)) x := by
    intro x
    exact (hasDerivAt_neg x).exp.congr_deriv (by ring)
  have d1 : deriv (fun x ↦ x + Real.exp (-x)) = fun x ↦ 1 - Real.exp (-x) :=
    funext fun x ↦ (h1 x).deriv
  have d2 : deriv (fun x ↦ 1 - Real.exp (-x)) = fun x ↦ Real.exp (-x) :=
    funext fun x ↦ (h2 x).deriv
  have d3 : deriv (fun x ↦ Real.exp (-x)) = fun x ↦ -Real.exp (-x) :=
    funext fun x ↦ (h3 x).deriv
  refine ⟨fun x ↦ x + Real.exp (-x), fun x ↦ (h1 x).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d1]; exact fun x ↦ (h2 x).differentiableAt
  · rw [d1, d2]; exact fun x ↦ (h3 x).differentiableAt
  · rw [d1]; simp
  · rw [d1, d2]; exact fun x ↦ Real.exp_pos _
  · rw [d1, d2, d3]; exact fun x ↦ neg_neg_of_pos (Real.exp_pos _)

/-- F = (f(b) + f(a))/2 · (b - a) - ∫_a^b f(x) dx。 -/
noncomputable def F (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (f b + f a) / 2 * (b - a) - ∫ x in a..b, f x

/-- f''(x) > 0 より f'(x) は単調増加。 -/
theorem deriv_strictMono {f : ℝ → ℝ} (hf : IsF f) : StrictMono (deriv f) :=
  strictMono_of_deriv_pos hf.2.2.2.2.1

/-- f'''(x) < 0 より f''(x) は単調減少。 -/
theorem deriv2_strictAnti {f : ℝ → ℝ} (hf : IsF f) : StrictAnti (deriv (deriv f)) :=
  strictAnti_of_deriv_neg hf.2.2.2.2.2

/-- 平均値の定理：x < y のとき，φ(y) - φ(x) = φ'(c)(y - x)，x < c < y を満たす c が存在する。 -/
theorem exists_sub_eq_deriv_mul {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {x y : ℝ} (hxy : x < y) :
    ∃ c ∈ Set.Ioo x y, φ y - φ x = deriv φ c * (y - x) := by
  obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope φ hxy hφ.continuous.continuousOn
    hφ.differentiableOn
  refine ⟨c, hc, ?_⟩
  rw [h, div_mul_cancel₀ _ (sub_pos.2 hxy).ne']

/-- 増減：φ'(t) > 0（t > a）で φ(a) = 0 なら，b > a で φ(b) > 0。 -/
theorem pos_of_hasDerivAt_pos {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hpos : ∀ t, a < t → 0 < φ' t) (h0 : φ a = 0) :
    0 < φ b := by
  obtain ⟨c, ⟨hc₁, _⟩, h⟩ := exists_hasDerivAt_eq_slope φ φ' hab
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ t)
  have hba : 0 < b - a := sub_pos.2 hab
  have : φ b = φ' c * (b - a) := by
    rw [h, div_mul_cancel₀ _ hba.ne', h0, sub_zero]
  rw [this]
  exact mul_pos (hpos c hc₁) hba

/-- (1) F を b で微分すると dF/db = f'(b)/2 · (b - a) - (f(b) - f(a))/2。 -/
theorem hasDerivAt_F {f : ℝ → ℝ} (hf : IsF f) (a t : ℝ) :
    HasDerivAt (F f a) (deriv f t / 2 * (t - a) - (f t - f a) / 2) t := by
  have h1 : HasDerivAt (fun t ↦ (f t + f a) / 2 * (t - a))
      ((deriv f t + 0) / 2 * (t - a) + (f t + f a) / 2 * 1) t :=
    (((hf.1 t).hasDerivAt.add (hasDerivAt_const t (f a))).div_const 2).mul
      ((hasDerivAt_id' t).sub_const a)
  have h2 : HasDerivAt (fun t ↦ ∫ x in a..t, f x) (f t) t :=
    (hf.1.continuous.integral_hasStrictDerivAt a t).hasDerivAt
  exact (h1.sub h2).congr_deriv (by ring)

/-- (1) dF/db を b で微分すると d²F/db² = f''(b)/2 · (b - a)。 -/
theorem hasDerivAt_dF {f : ℝ → ℝ} (hf : IsF f) (a t : ℝ) :
    HasDerivAt (fun t ↦ deriv f t / 2 * (t - a) - (f t - f a) / 2)
      (deriv (deriv f) t / 2 * (t - a)) t := by
  have h1 : HasDerivAt (fun t ↦ deriv f t / 2 * (t - a))
      (deriv (deriv f) t / 2 * (t - a) + deriv f t / 2 * 1) t :=
    (((hf.2.1 t).hasDerivAt).div_const 2).mul ((hasDerivAt_id' t).sub_const a)
  have h2 : HasDerivAt (fun t ↦ (f t - f a) / 2) ((deriv f t - 0) / 2) t :=
    ((hf.1 t).hasDerivAt.sub (hasDerivAt_const t (f a))).div_const 2
  exact (h1.sub h2).congr_deriv (by ring)

/-- (1) d²F/db² > 0 で b = a のとき dF/db = 0 だから，b > a で dF/db > 0。 -/
theorem dF_pos {f : ℝ → ℝ} (hf : IsF f) {a t : ℝ} (hat : a < t) :
    0 < deriv f t / 2 * (t - a) - (f t - f a) / 2 :=
  pos_of_hasDerivAt_pos (φ := fun t ↦ deriv f t / 2 * (t - a) - (f t - f a) / 2) hat
    (hasDerivAt_dF hf a)
    (fun s hs ↦ mul_pos (half_pos (hf.2.2.2.2.1 s)) (sub_pos.2 hs)) (by ring)

/-- (1) F > 0。 -/
theorem part1 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (_ha : 0 < a) (hab : a < b) : 0 < F f a b := by
  -- dF/db > 0 で b = a のとき F = 0
  refine pos_of_hasDerivAt_pos hab (hasDerivAt_F hf a) (fun t ht ↦ dF_pos hf ht) ?_
  simp [F]

/-- (2) G = (1/2){f(a) - 2f((a + b)/2) + f(b)}(b - a) - F = ∫_a^b f(x) dx - (b - a)f((a + b)/2)。 -/
theorem G_eq (f : ℝ → ℝ) (a b : ℝ) :
    1 / 2 * (f a - 2 * f ((a + b) / 2) + f b) * (b - a) - F f a b =
      (∫ x in a..b, f x) - (b - a) * f ((a + b) / 2) := by
  unfold F
  ring

/-- (2) G を b で微分すると dG/db = f(b) - f((a + b)/2) - (b - a)/2 · f'((a + b)/2)。 -/
theorem hasDerivAt_G {f : ℝ → ℝ} (hf : IsF f) (a t : ℝ) :
    HasDerivAt (fun t ↦ (∫ x in a..t, f x) - (t - a) * f ((a + t) / 2))
      (f t - f ((a + t) / 2) - (t - a) / 2 * deriv f ((a + t) / 2)) t := by
  have h1 : HasDerivAt (fun t ↦ ∫ x in a..t, f x) (f t) t :=
    (hf.1.continuous.integral_hasStrictDerivAt a t).hasDerivAt
  have hm : HasDerivAt (fun t ↦ (a + t) / 2) ((0 + 1) / 2) t :=
    ((hasDerivAt_const t a).add (hasDerivAt_id t)).div_const 2
  have h2 : HasDerivAt (fun t ↦ f ((a + t) / 2)) (deriv f ((a + t) / 2) * ((0 + 1) / 2)) t :=
    (hf.1 ((a + t) / 2)).hasDerivAt.comp t hm
  have h3 := ((hasDerivAt_id' t).sub_const a).mul h2
  exact (h1.sub h3).congr_deriv (by ring)

/-- (2) 平均値の定理と f'' > 0 より，b > a で dG/db > 0。 -/
theorem dG_pos {f : ℝ → ℝ} (hf : IsF f) {a t : ℝ} (hat : a < t) :
    0 < f t - f ((a + t) / 2) - (t - a) / 2 * deriv f ((a + t) / 2) := by
  have hm : (a + t) / 2 < t := by linarith
  obtain ⟨c, ⟨hc, _⟩, h⟩ := exists_sub_eq_deriv_mul hf.1 hm
  have hlt : deriv f ((a + t) / 2) < deriv f c := deriv_strictMono hf hc
  have : f t - f ((a + t) / 2) - (t - a) / 2 * deriv f ((a + t) / 2) =
      (t - a) / 2 * (deriv f c - deriv f ((a + t) / 2)) := by
    rw [h]
    ring
  rw [this]
  exact mul_pos (by linarith) (sub_pos.2 hlt)

/-- (2) F < (1/2){f(a) - 2f((a + b)/2) + f(b)}(b - a)。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (_ha : 0 < a) (hab : a < b) :
    F f a b < 1 / 2 * (f a - 2 * f ((a + b) / 2) + f b) * (b - a) := by
  -- dG/db > 0 で b = a のとき G = 0
  have := pos_of_hasDerivAt_pos
    (φ := fun t ↦ (∫ x in a..t, f x) - (t - a) * f ((a + t) / 2)) hab (hasDerivAt_G hf a)
    (fun t ht ↦ dG_pos hf ht) (by simp)
  rw [← G_eq] at this
  linarith

/-- (3) 平均値の定理より，a < c₁ < (a + b)/2 < c₂ < b を満たす c₁，c₂ で
f(a) - 2f((a + b)/2) + f(b) = (b - a)/2 · {f'(c₂) - f'(c₁)}。 -/
theorem exists_second_diff_eq {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (hab : a < b) :
    ∃ c₁ c₂, a < c₁ ∧ c₁ < (a + b) / 2 ∧ (a + b) / 2 < c₂ ∧ c₂ < b ∧
      f a - 2 * f ((a + b) / 2) + f b = (b - a) / 2 * (deriv f c₂ - deriv f c₁) := by
  obtain ⟨c₁, ⟨h₁, h₂⟩, e₁⟩ := exists_sub_eq_deriv_mul hf.1 (by linarith : a < (a + b) / 2)
  obtain ⟨c₂, ⟨h₃, h₄⟩, e₂⟩ := exists_sub_eq_deriv_mul hf.1 (by linarith : (a + b) / 2 < b)
  refine ⟨c₁, c₂, h₁, h₂, h₃, h₄, ?_⟩
  linear_combination e₂ - e₁

/-- (3) f(a) - 2f((a + b)/2) + f(b) < (b - a)/2 · f'(b)。 -/
theorem part3 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    f a - 2 * f ((a + b) / 2) + f b < (b - a) / 2 * deriv f b := by
  obtain ⟨c₁, c₂, h₁, -, -, h₄, e⟩ := exists_second_diff_eq hf hab
  -- f'(c₁) > f'(0) = 0，f'(c₂) < f'(b)
  have hc₁ : 0 < deriv f c₁ := hf.2.2.2.1 ▸ deriv_strictMono hf (ha.trans h₁)
  have hc₂ : deriv f c₂ < deriv f b := deriv_strictMono hf h₄
  rw [e]
  exact mul_lt_mul_of_pos_left (by linarith) (by linarith)

/-- (4) 平均値の定理と f''' < 0 より，f(a) - 2f((a + b)/2) + f(b) < (b - a)/2 · (b - a) · f''(a)。 -/
theorem second_diff_lt {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (hab : a < b) :
    f a - 2 * f ((a + b) / 2) + f b < (b - a) / 2 * (b - a) * deriv (deriv f) a := by
  obtain ⟨c₁, c₂, h₁, h₂, h₃, h₄, e⟩ := exists_second_diff_eq hf hab
  -- f'(c₂) - f'(c₁) = f''(c₃)(c₂ - c₁)，c₁ < c₃ < c₂
  obtain ⟨c₃, ⟨h₅, _⟩, e₃⟩ := exists_sub_eq_deriv_mul hf.2.1 (h₂.trans h₃)
  -- a < c₃ より 0 < f''(c₃) < f''(a)，また 0 < c₂ - c₁ < b - a
  have hlt : deriv (deriv f) c₃ < deriv (deriv f) a := deriv2_strictAnti hf (h₁.trans h₅)
  have hpos : 0 < deriv (deriv f) c₃ := hf.2.2.2.2.1 c₃
  have hd : 0 < c₂ - c₁ := by linarith
  have hd' : c₂ - c₁ < b - a := by linarith
  have : deriv f c₂ - deriv f c₁ < (b - a) * deriv (deriv f) a := by
    rw [e₃]
    calc deriv (deriv f) c₃ * (c₂ - c₁) < deriv (deriv f) a * (c₂ - c₁) :=
          mul_lt_mul_of_pos_right hlt hd
      _ < deriv (deriv f) a * (b - a) := mul_lt_mul_of_pos_left hd' (hpos.trans hlt)
      _ = (b - a) * deriv (deriv f) a := mul_comm _ _
  rw [e, mul_assoc]
  exact mul_lt_mul_of_pos_left this (by linarith)

/-- (4) F < (b - a)³/4 · f''(a)。 -/
theorem part4 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    F f a b < (b - a) ^ 3 / 4 * deriv (deriv f) a := by
  -- (2) と合わせる
  have h := mul_lt_mul_of_pos_right (second_diff_lt hf hab)
    (by linarith : (0 : ℝ) < 1 / 2 * (b - a))
  calc F f a b < 1 / 2 * (f a - 2 * f ((a + b) / 2) + f b) * (b - a) := part2 hf ha hab
    _ = (f a - 2 * f ((a + b) / 2) + f b) * (1 / 2 * (b - a)) := by ring
    _ < (b - a) / 2 * (b - a) * deriv (deriv f) a * (1 / 2 * (b - a)) := h
    _ = (b - a) ^ 3 / 4 * deriv (deriv f) a := by ring


namespace Alt.Convexity

/-- 別解（グラフの凸性）：f'' > 0 だから a < x < b でグラフは2点 (a, f(a))，(b, f(b)) を結ぶ
線分より下にある。 -/
theorem lt_chord {f : ℝ → ℝ} (hf : IsF f) {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    f x < f a + (f b - f a) / (b - a) * (x - a) := by
  obtain ⟨c₁, ⟨_, hc₁⟩, e₁⟩ := exists_sub_eq_deriv_mul hf.1 hax
  obtain ⟨c₂, ⟨hc₂, _⟩, e₂⟩ := exists_sub_eq_deriv_mul hf.1 hxb
  have hba : 0 < b - a := by linarith
  have hlt : deriv f c₁ < deriv f c₂ := deriv_strictMono hf (hc₁.trans hc₂)
  -- (f(b) - f(a))(x - a) - (f(x) - f(a))(b - a) = (x - a)(b - x){f'(c₂) - f'(c₁)} > 0
  have key : (f b - f a) * (x - a) - (f x - f a) * (b - a) =
      (x - a) * (b - x) * (deriv f c₂ - deriv f c₁) := by
    rw [show f b - f a = (f b - f x) + (f x - f a) by ring, e₁, e₂]
    ring
  have hpos : 0 < (x - a) * (b - x) * (deriv f c₂ - deriv f c₁) :=
    mul_pos (mul_pos (sub_pos.2 hax) (sub_pos.2 hxb)) (sub_pos.2 hlt)
  rw [← sub_lt_iff_lt_add', div_mul_eq_mul_div, lt_div_iff₀ hba]
  linarith

/-- 別解（グラフの凸性）：線分の下の部分の面積（台形の面積）
∫_a^b {f(a) + (f(b) - f(a))/(b - a) · (x - a)} dx = (f(b) + f(a))/2 · (b - a)。 -/
theorem integral_chord (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, (f a + (f b - f a) / (b - a) * (x - a)) = (f b + f a) / 2 * (b - a) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x ↦ x)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul, sub_self]
  field_simp
  ring

/-- (1) 別解（グラフの凸性）：F > 0。 -/
theorem part1 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (_ha : 0 < a) (hab : a < b) : 0 < F f a b := by
  -- ∫_a^b f(x) dx < (台形の面積)
  have hlt : ∫ x in a..b, f x < ∫ x in a..b, (f a + (f b - f a) / (b - a) * (x - a)) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      hf.1.continuous.continuousOn (by fun_prop) ?_ ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
        lt_chord hf (by linarith) (by linarith)⟩
    rintro x ⟨hax, hxb⟩
    rcases hxb.lt_or_eq with hxb | hxb
    · exact (lt_chord hf hax hxb).le
    · rw [hxb, div_mul_cancel₀ _ (sub_pos.2 hab).ne']
      linarith
  rw [integral_chord f hab] at hlt
  unfold F
  linarith

/-- 別解（グラフの凸性）：f'' > 0 だから x ≠ m でグラフは x = m における接線より上にある。 -/
theorem tangent_lt {f : ℝ → ℝ} (hf : IsF f) {m x : ℝ} (hx : x ≠ m) :
    f m + deriv f m * (x - m) < f x := by
  rcases hx.lt_or_gt with hx | hx
  · -- x < c < m で f(m) - f(x) = f'(c)(m - x)，f'(c) < f'(m)
    obtain ⟨c, ⟨_, hc⟩, e⟩ := exists_sub_eq_deriv_mul hf.1 hx
    have hlt : deriv f c < deriv f m := deriv_strictMono hf hc
    nlinarith [mul_lt_mul_of_pos_right hlt (sub_pos.2 hx)]
  · -- m < c < x で f(x) - f(m) = f'(c)(x - m)，f'(m) < f'(c)
    obtain ⟨c, ⟨hc, _⟩, e⟩ := exists_sub_eq_deriv_mul hf.1 hx
    have hlt : deriv f m < deriv f c := deriv_strictMono hf hc
    nlinarith [mul_lt_mul_of_pos_right hlt (sub_pos.2 hx)]

/-- 別解（グラフの凸性）：接線の下の部分の面積
∫_a^b {f(m) + f'(m)(x - m)} dx = (b - a)f(m)（m = (a + b)/2）。 -/
theorem integral_tangent (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in a..b, (f ((a + b) / 2) + deriv f ((a + b) / 2) * (x - (a + b) / 2)) =
      (b - a) * f ((a + b) / 2) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x ↦ x)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- (2) 別解（グラフの凸性）：F < (1/2){f(a) - 2f((a + b)/2) + f(b)}(b - a)。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (_ha : 0 < a) (hab : a < b) :
    F f a b < 1 / 2 * (f a - 2 * f ((a + b) / 2) + f b) * (b - a) := by
  -- (b - a)f((a + b)/2) = (接線の下の面積) < ∫_a^b f(x) dx
  have hlt : ∫ x in a..b, (f ((a + b) / 2) + deriv f ((a + b) / 2) * (x - (a + b) / 2)) <
      ∫ x in a..b, f x := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (by fun_prop) hf.1.continuous.continuousOn ?_ ⟨b, ⟨hab.le, le_rfl⟩,
        tangent_lt hf (by linarith)⟩
    rintro x -
    rcases eq_or_ne x ((a + b) / 2) with rfl | hx
    · simp
    · exact (tangent_lt hf hx).le
  rw [integral_tangent] at hlt
  have := G_eq f a b
  linarith

end Alt.Convexity

namespace Alt.IntegrationByParts

/-- 部分積分（1回目）：F = ∫_a^b (x - (a + b)/2) f'(x) dx。 -/
theorem F_eq_integral_deriv {f : ℝ → ℝ} (hf : IsF f) (a b : ℝ) :
    F f a b = ∫ x in a..b, (x - (a + b) / 2) * deriv f x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hasDerivAt_id' x).sub_const ((a + b) / 2)) (fun x _ ↦ (hf.1 x).hasDerivAt)
    intervalIntegrable_const (hf.2.1.continuous.intervalIntegrable _ _)]
  simp only [one_mul, F]
  ring

/-- 部分積分（2回目）：{(x - a)(b - x)}' = -2(x - (a + b)/2) で，(x - a)(b - x) は x = a，b で 0
だから，F = (1/2)∫_a^b (x - a)(b - x) f''(x) dx。 -/
theorem F_eq_integral_deriv2 {f : ℝ → ℝ} (hf : IsF f) (a b : ℝ) :
    F f a b = 1 / 2 * ∫ x in a..b, (x - a) * (b - x) * deriv (deriv f) x := by
  have hu : ∀ x, HasDerivAt (fun x ↦ (x - a) * (b - x)) (-2 * (x - (a + b) / 2)) x := fun x ↦
    (((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).const_sub b)).congr_deriv (by ring)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hu x)
    (fun x _ ↦ (hf.2.1 x).hasDerivAt)
    ((by fun_prop : Continuous fun x ↦ -2 * (x - (a + b) / 2)).intervalIntegrable _ _)
    (hf.2.2.1.continuous.intervalIntegrable _ _), F_eq_integral_deriv hf]
  simp_rw [mul_assoc (-2 : ℝ)]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- (1) 別解（部分積分）：a < x < b で (x - a)(b - x) > 0，f''(x) > 0 だから F > 0。 -/
theorem part1 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (_ha : 0 < a) (hab : a < b) : 0 < F f a b := by
  have hc := hf.2.2.1.continuous
  rw [F_eq_integral_deriv2 hf]
  refine mul_pos (by norm_num) (intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun x ↦ (x - a) * (b - x) * deriv (deriv f) x).intervalIntegrable
      _ _) (fun x hx ↦ ?_) hab)
  exact mul_pos (mul_pos (sub_pos.2 hx.1) (sub_pos.2 hx.2)) (hf.2.2.2.2.1 x)

/-- f''' < 0 より x > a で f''(x) < f''(a) だから，
∫_a^b (x - a)(b - x) f''(x) dx < f''(a) ∫_a^b (x - a)(b - x) dx。 -/
theorem integral_lt {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, (x - a) * (b - x) * deriv (deriv f) x <
      ∫ x in a..b, (x - a) * (b - x) * deriv (deriv f) a := by
  have hc := hf.2.2.1.continuous
  have h : ∀ x, a < x → deriv (deriv f) x < deriv (deriv f) a := fun x hx ↦ deriv2_strictAnti hf hx
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (by fun_prop) (by fun_prop) (fun x hx ↦ ?_)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_left (h x hx.1).le
      (mul_nonneg (sub_nonneg.2 hx.1.le) (sub_nonneg.2 hx.2))
  · exact mul_lt_mul_of_pos_left (h _ (by linarith)) (mul_pos (by linarith) (by linarith))

/-- ∫_a^b (x - a)(b - x) dx = (b - a)³/6 より F < (b - a)³/12 · f''(a)（(4) より強い評価）。 -/
theorem F_lt {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (hab : a < b) :
    F f a b < (b - a) ^ 3 / 12 * deriv (deriv f) a := by
  have h := integral_lt hf hab
  have h6 : ∫ x in a..b, (x - a) * (b - x) = (b - a) ^ 3 / 6 := by
    rw [show (fun x ↦ (x - a) * (b - x)) = fun x ↦ -((x - a) * (x - b)) by ext; ring,
      intervalIntegral.integral_neg, NyushiMath.integral_sub_mul_sub]
    ring
  rw [intervalIntegral.integral_mul_const, h6] at h
  rw [F_eq_integral_deriv2 hf]
  linarith

/-- (4) 別解（部分積分）：F < (b - a)³/12 · f''(a) < (b - a)³/4 · f''(a)。 -/
theorem part4 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (_ha : 0 < a) (hab : a < b) :
    F f a b < (b - a) ^ 3 / 4 * deriv (deriv f) a := by
  have hpos : 0 < (b - a) ^ 3 * deriv (deriv f) a :=
    mul_pos (pow_pos (sub_pos.2 hab) 3) (hf.2.2.2.2.1 a)
  linarith [F_lt hf hab]

end Alt.IntegrationByParts

end NyushiMath.Chiba.Y2025.General.Problem09
