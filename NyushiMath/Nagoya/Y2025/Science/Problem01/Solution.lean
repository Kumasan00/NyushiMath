module

public import Mathlib

/-!
# 名古屋大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Science.Problem01

open Filter Topology Real

/-! ### (1) g を最大にする点の一意存在 -/

/-- f の条件：f は導関数 f'(x) および第2次導関数 f''(x) をもち，すべての x に対し f''(x) > 0。 -/
def HasPosSecondDeriv (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ ∀ x, 0 < deriv (deriv f) x

/-- 関数 g(x) = cx - f(x)。 -/
def g (f : ℝ → ℝ) (c x : ℝ) : ℝ := c * x - f x

/-- f'' > 0 より f' は狭義単調増加。 -/
theorem strictMono_deriv {f : ℝ → ℝ} (hf : HasPosSecondDeriv f) : StrictMono (deriv f) :=
  strictMono_of_deriv_pos hf.2.2

/-- g'(x) = c - f'(x)。 -/
theorem hasDerivAt_g {f : ℝ → ℝ} (hf : HasPosSecondDeriv f) (c x : ℝ) :
    HasDerivAt (g f c) (c - deriv f x) x := by
  have := ((hasDerivAt_id x).const_mul c).sub (hf.1 x).hasDerivAt
  rw [mul_one] at this
  exact this

/-- 中間値の定理より，f'(x₀) = c となる x₀ が存在する。 -/
theorem exists_deriv_eq {f : ℝ → ℝ} (hf : HasPosSecondDeriv f) {a b : ℝ}
    (ha : Tendsto (deriv f) atBot (𝓝 a)) (hb : Tendsto (deriv f) atTop (𝓝 b))
    {c : ℝ} (hac : a < c) (hcb : c < b) : ∃ x₀, deriv f x₀ = c := by
  obtain ⟨x, hx⟩ := (ha.eventually (gt_mem_nhds hac)).exists
  obtain ⟨y, hy⟩ := (hb.eventually (lt_mem_nhds hcb)).exists
  have hxy : x ≤ y := ((strictMono_deriv hf).lt_iff_lt.1 (hx.trans hy)).le
  obtain ⟨x₀, -, hx₀⟩ :=
    intermediate_value_Icc hxy hf.2.1.continuous.continuousOn ⟨hx.le, hy.le⟩
  exact ⟨x₀, hx₀⟩

/-- f'(x₀) = c ならば，g は x ≤ x₀ で増加，x ≥ x₀ で減少するので，x = x₀ で最大。 -/
theorem isMax_of_deriv_eq {f : ℝ → ℝ} (hf : HasPosSecondDeriv f) {c x₀ : ℝ}
    (hx₀ : deriv f x₀ = c) (x : ℝ) : g f c x ≤ g f c x₀ := by
  have hd : Differentiable ℝ (g f c) := fun x ↦ (hasDerivAt_g hf c x).differentiableAt
  rcases le_total x x₀ with h | h
  · refine monotoneOn_of_deriv_nonneg (convex_Iic x₀) hd.continuous.continuousOn
      hd.differentiableOn (fun y hy ↦ ?_) h le_rfl h
    rw [interior_Iic] at hy
    rw [(hasDerivAt_g hf c y).deriv, sub_nonneg, ← hx₀]
    exact (strictMono_deriv hf hy).le
  · refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) hd.continuous.continuousOn
      hd.differentiableOn (fun y hy ↦ ?_) le_rfl h h
    rw [interior_Ici] at hy
    rw [(hasDerivAt_g hf c y).deriv, sub_nonpos, ← hx₀]
    exact (strictMono_deriv hf hy).le

/-- g を最大にする点 x₁ では g'(x₁) = 0，すなわち f'(x₁) = c。 -/
theorem deriv_eq_of_isMax {f : ℝ → ℝ} (hf : HasPosSecondDeriv f) {c x₁ : ℝ}
    (h : ∀ x, g f c x ≤ g f c x₁) : deriv f x₁ = c := by
  have : IsLocalMax (g f c) x₁ := Filter.Eventually.of_forall h
  have h0 := this.deriv_eq_zero
  rw [(hasDerivAt_g hf c x₁).deriv] at h0
  linarith

/-- f'(x₀) = c ならば，g を最大にする点は x₀ に限る（f' は単射）。 -/
theorem isMax_iff {f : ℝ → ℝ} (hf : HasPosSecondDeriv f) {c x₀ : ℝ} (hx₀ : deriv f x₀ = c)
    (x₁ : ℝ) : (∀ x, g f c x ≤ g f c x₁) ↔ x₁ = x₀ := by
  constructor
  · intro h
    exact (strictMono_deriv hf).injective ((deriv_eq_of_isMax hf h).trans hx₀.symm)
  · rintro rfl
    exact isMax_of_deriv_eq hf hx₀

/-- (1) f'' > 0 で lim_{x→-∞} f'(x) = a，lim_{x→∞} f'(x) = b（a < b）のとき，a < c < b ならば
g(x) = cx - f(x) の値を最大にする x = x₀ がただひとつ存在する。 -/
theorem part1 (f : ℝ → ℝ) (hf : HasPosSecondDeriv f) (a b : ℝ)
    (ha : Tendsto (deriv f) atBot (𝓝 a)) (hb : Tendsto (deriv f) atTop (𝓝 b)) (_hab : a < b)
    (c : ℝ) (hac : a < c) (hcb : c < b) :
    ∃! x₀, ∀ x, g f c x ≤ g f c x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_deriv_eq hf ha hb hac hcb
  exact ⟨x₀, isMax_of_deriv_eq hf hx₀, fun x₁ h ↦ (isMax_iff hf hx₀ x₁).1 h⟩

/-! ### (2) f(x) = log((eˣ + e⁻ˣ)/2) の f'' と極限値 -/

/-- 関数 f(x) = log((eˣ + e⁻ˣ)/2)。 -/
noncomputable def f (x : ℝ) : ℝ := log ((exp x + exp (-x)) / 2)

/-- eˣ · e⁻ˣ = 1。 -/
theorem exp_mul_exp_neg (x : ℝ) : exp x * exp (-x) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

/-- f'(x) = (eˣ - e⁻ˣ)/(eˣ + e⁻ˣ)。 -/
theorem hasDerivAt_f (x : ℝ) :
    HasDerivAt f ((exp x - exp (-x)) / (exp x + exp (-x))) x := by
  have h₁ : HasDerivAt (fun x ↦ (exp x + exp (-x)) / 2) ((exp x - exp (-x)) / 2) x := by
    have := ((hasDerivAt_exp x).add ((hasDerivAt_neg x).exp)).div_const 2
    convert this using 2
    ring
  have hpos : 0 < (exp x + exp (-x)) / 2 := by positivity
  convert h₁.log hpos.ne' using 1
  · rfl
  · rw [div_div_div_cancel_right₀ two_ne_zero]

/-- f' の式。 -/
theorem deriv_f : deriv f = fun x ↦ (exp x - exp (-x)) / (exp x + exp (-x)) :=
  funext fun x ↦ (hasDerivAt_f x).deriv

/-- f''(x) = 4/(eˣ + e⁻ˣ)²。 -/
theorem hasDerivAt_deriv_f (x : ℝ) :
    HasDerivAt (deriv f) (4 / (exp x + exp (-x)) ^ 2) x := by
  rw [deriv_f]
  have hpos : 0 < exp x + exp (-x) := by positivity
  have hn : HasDerivAt (fun x ↦ exp x - exp (-x)) (exp x + exp (-x)) x := by
    have := (hasDerivAt_exp x).sub ((hasDerivAt_neg x).exp)
    convert this using 1
    ring
  have hd : HasDerivAt (fun x ↦ exp x + exp (-x)) (exp x - exp (-x)) x := by
    have := (hasDerivAt_exp x).add ((hasDerivAt_neg x).exp)
    convert this using 1
    ring
  convert hn.div hd hpos.ne' using 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-4 * (exp x + exp (-x)) ^ 2) * exp_mul_exp_neg x

/-- x → ∞ のとき f'(x) = (1 - e⁻²ˣ)/(1 + e⁻²ˣ) → 1。 -/
theorem tendsto_deriv_f_atTop : Tendsto (deriv f) atTop (𝓝 1) := by
  have h : ∀ x, deriv f x = (1 - exp (-x) ^ 2) / (1 + exp (-x) ^ 2) := by
    intro x
    rw [deriv_f, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * exp (-x)) * exp_mul_exp_neg x
  rw [funext h]
  have ht := tendsto_exp_neg_atTop_nhds_zero
  convert ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow 2)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (ht.pow 2)) (by norm_num) using 2
  norm_num

/-- x → -∞ のとき f'(x) = (e²ˣ - 1)/(e²ˣ + 1) → -1。 -/
theorem tendsto_deriv_f_atBot : Tendsto (deriv f) atBot (𝓝 (-1)) := by
  have h : ∀ x, deriv f x = (exp x ^ 2 - 1) / (exp x ^ 2 + 1) := by
    intro x
    rw [deriv_f, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * exp x) * exp_mul_exp_neg x
  rw [funext h]
  have ht := tendsto_exp_atBot
  convert ((ht.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).div
    ((ht.pow 2).add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num) using 2
  norm_num

/-- (2) すべての x に対し f''(x) > 0 であり，極限値は a = -1，b = 1。 -/
theorem part2 :
    (∀ x, 0 < deriv (deriv f) x) ∧
      Tendsto (deriv f) atBot (𝓝 (-1)) ∧ Tendsto (deriv f) atTop (𝓝 1) := by
  refine ⟨fun x ↦ ?_, tendsto_deriv_f_atBot, tendsto_deriv_f_atTop⟩
  rw [(hasDerivAt_deriv_f x).deriv]
  positivity

/-! ### (3) x₀ と g(x₀) -/

/-- (3) の対象：(2) の f に対し g(x) = cx - f(x) の値を最大にする x₀ 全体（(1) の x₀）。 -/
def maximizers (c : ℝ) : Set ℝ := {x₀ | ∀ x, g f c x ≤ g f c x₀}

/-- (2) の f は (1) の条件をみたす。 -/
theorem hasPosSecondDeriv_f : HasPosSecondDeriv f :=
  ⟨fun x ↦ (hasDerivAt_f x).differentiableAt, fun x ↦ (hasDerivAt_deriv_f x).differentiableAt,
    part2.1⟩

/-- x₀ = (1/2) log((1 + c)/(1 - c)) とおくと，u = log(1 + c)，v = log(1 - c) を用いて
e^{x₀} = e^{-(u+v)/2}(1 + c)，e^{-x₀} = e^{-(u+v)/2}(1 - c)。 -/
theorem exp_x₀ {c : ℝ} (hc₁ : -1 < c) (hc₂ : c < 1) :
    exp (1 / 2 * log ((1 + c) / (1 - c))) =
        exp (-(log (1 + c) + log (1 - c)) / 2) * (1 + c) ∧
      exp (-(1 / 2 * log ((1 + c) / (1 - c)))) =
        exp (-(log (1 + c) + log (1 - c)) / 2) * (1 - c) := by
  have h₁ : 0 < 1 + c := by linarith
  have h₂ : 0 < 1 - c := by linarith
  have e₁ := exp_log h₁
  have e₂ := exp_log h₂
  rw [log_div h₁.ne' h₂.ne']
  set u := log (1 + c)
  set v := log (1 - c)
  constructor
  · rw [← e₁, ← exp_add]
    ring_nf
  · rw [← e₂, ← exp_add]
    ring_nf

/-- x₀ = (1/2) log((1 + c)/(1 - c)) のとき f'(x₀) = c。 -/
theorem deriv_f_x₀ {c : ℝ} (hc₁ : -1 < c) (hc₂ : c < 1) :
    deriv f (1 / 2 * log ((1 + c) / (1 - c))) = c := by
  obtain ⟨e₁, e₂⟩ := exp_x₀ hc₁ hc₂
  rw [deriv_f]
  dsimp only
  rw [e₁, e₂]
  have : 0 < exp (-(log (1 + c) + log (1 - c)) / 2) := exp_pos _
  field_simp
  ring

/-- g(x₀) = (1/2){(1 + c) log(1 + c) + (1 - c) log(1 - c)}。 -/
theorem g_x₀ {c : ℝ} (hc₁ : -1 < c) (hc₂ : c < 1) :
    g f c (1 / 2 * log ((1 + c) / (1 - c))) =
      1 / 2 * ((1 + c) * log (1 + c) + (1 - c) * log (1 - c)) := by
  obtain ⟨e₁, e₂⟩ := exp_x₀ hc₁ hc₂
  have h₁ : 0 < 1 + c := by linarith
  have h₂ : 0 < 1 - c := by linarith
  have : (exp (1 / 2 * log ((1 + c) / (1 - c))) +
      exp (-(1 / 2 * log ((1 + c) / (1 - c))))) / 2 =
      exp (-(log (1 + c) + log (1 - c)) / 2) := by
    rw [e₁, e₂]
    ring
  rw [g, f, this, log_exp, log_div h₁.ne' h₂.ne']
  ring

/-- (3) -1 < c < 1（(2) の a = -1，b = 1 を代入）のとき，x₀ = (1/2) log((1 + c)/(1 - c))，
g(x₀) = (1/2){(1 + c) log(1 + c) + (1 - c) log(1 - c)}。 -/
theorem part3 (c : ℝ) (hc₁ : -1 < c) (hc₂ : c < 1) :
    maximizers c = {1 / 2 * log ((1 + c) / (1 - c))} ∧
      ∀ x₀ ∈ maximizers c, g f c x₀ = 1 / 2 * ((1 + c) * log (1 + c) + (1 - c) * log (1 - c)) := by
  have hm : maximizers c = {1 / 2 * log ((1 + c) / (1 - c))} := by
    ext x₁
    exact isMax_iff hasPosSecondDeriv_f (deriv_f_x₀ hc₁ hc₂) x₁
  refine ⟨hm, fun x₀ hx₀ ↦ ?_⟩
  rw [hm, Set.mem_singleton_iff] at hx₀
  rw [hx₀, g_x₀ hc₁ hc₂]

end NyushiMath.Nagoya.Y2025.Science.Problem01
