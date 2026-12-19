module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateHumanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateHumanities.Problem01

open Set

/-- f の条件：f は微分可能で，すべての実数 x に対して f(x) = -6x + (6x³ - 1)/3 ∫_{-1}^{1} f'(t) dt
をみたす。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x, f x = -6 * x + (6 * x ^ 3 - 1) / 3 * ∫ t in (-1)..1, deriv f t

/-- (2) における実数解を小さい順に α，β，γ とする：方程式 f(x) = 0 の -1 < x < 1 の範囲の
実数解全体が {α, β, γ} で，α < β < γ。 -/
def IsRoots (f : ℝ → ℝ) (α β γ : ℝ) : Prop :=
  α < β ∧ β < γ ∧ {x | x ∈ Ioo (-1) 1 ∧ f x = 0} = {α, β, γ}

/-- f(x) = -6x + (6x³ - 1)C/3 のとき，f'(t) = 6Ct² - 6。 -/
theorem hasDerivAt_of_eq (C t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -6 * x + (6 * x ^ 3 - 1) / 3 * C) (6 * C * t ^ 2 - 6) t := by
  have := (((hasDerivAt_id t).const_mul (-6)).add
    ((((hasDerivAt_pow 3 t).const_mul 6).sub_const 1).div_const 3 |>.mul_const C))
  convert this using 1
  · funext x; simp
  · simp; ring

/-- ∫_{-1}^{1} (6Ct² - 6) dt = 4C - 12。 -/
theorem integral_eq (C : ℝ) : ∫ t in (-1)..1, (6 * C * t ^ 2 - 6) = 4 * C - 12 := by
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const]
  · norm_num; ring
  · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  · exact intervalIntegrable_const

/-- (1) 条件をみたす f は f(x) = 8x³ - 6x - 4/3 である。 -/
theorem part1 (f : ℝ → ℝ) : IsF f ↔ f = fun x ↦ 8 * x ^ 3 - 6 * x - 4 / 3 := by
  constructor
  · rintro ⟨-, hf⟩
    -- C = ∫_{-1}^{1} f'(t) dt とおく
    set C := ∫ t in (-1)..1, deriv f t with hC
    have hfC : f = fun x ↦ -6 * x + (6 * x ^ 3 - 1) / 3 * C := funext hf
    have hderiv : deriv f = fun t ↦ 6 * C * t ^ 2 - 6 := by
      funext t
      rw [hfC]
      exact (hasDerivAt_of_eq C t).deriv
    -- C = 4C - 12 より C = 4
    have h4 : C = 4 := by
      have h := integral_eq C
      rw [← hderiv] at h
      change C = 4 * C - 12 at h
      linarith
    rw [hfC, h4]
    funext x
    ring
  · rintro rfl
    have hderiv : deriv (fun x : ℝ ↦ 8 * x ^ 3 - 6 * x - 4 / 3) = fun t ↦ 6 * 4 * t ^ 2 - 6 := by
      funext t
      have := hasDerivAt_of_eq 4 t
      convert this.deriv using 2
      funext x
      ring
    refine ⟨by fun_prop, fun x ↦ ?_⟩
    rw [hderiv, integral_eq]
    ring

/-- f'(x) = 24x² - 6 = 6(2x + 1)(2x - 1)。 -/
theorem deriv_f (x : ℝ) :
    deriv (fun x : ℝ ↦ 8 * x ^ 3 - 6 * x - 4 / 3) x = 6 * (2 * x + 1) * (2 * x - 1) := by
  have := (((hasDerivAt_pow 3 x).const_mul 8).sub ((hasDerivAt_id x).const_mul 6)).sub_const
    (4 / 3 : ℝ)
  convert this.deriv using 1
  · simp
  · simp; ring

/-- 増減表：f は x ≦ -1/2 で増加する。 -/
theorem strictMonoOn_Iic :
    StrictMonoOn (fun x : ℝ ↦ 8 * x ^ 3 - 6 * x - 4 / 3) (Iic (-1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Iic, mem_Iio] at hx
  rw [deriv_f, mul_assoc]
  exact mul_pos (by norm_num) (mul_pos_of_neg_of_neg (by linarith) (by linarith))

/-- 増減表：f は -1/2 ≦ x ≦ 1/2 で減少する。 -/
theorem strictAntiOn_Icc :
    StrictAntiOn (fun x : ℝ ↦ 8 * x ^ 3 - 6 * x - 4 / 3) (Icc (-1 / 2) (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc, mem_Ioo] at hx
  rw [deriv_f, mul_assoc]
  exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- 増減表：f は x ≧ 1/2 で増加する。 -/
theorem strictMonoOn_Ici :
    StrictMonoOn (fun x : ℝ ↦ 8 * x ^ 3 - 6 * x - 4 / 3) (Ici (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [deriv_f, mul_assoc]
  exact mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))

/-- f(-1) = -10/3 < 0，f(-1/2) = 2/3 > 0，f(1/2) = -10/3 < 0，f(1) = 2/3 > 0 より，
f(x) = 0 は -1 < x < -1/2，-1/2 < x < 1/2，1/2 < x < 1 にそれぞれ解をもつ。 -/
theorem exists_roots : ∃ a b c : ℝ, a ∈ Ioo (-1) (-1 / 2) ∧ b ∈ Ioo (-1 / 2) (1 / 2) ∧
    c ∈ Ioo (1 / 2) 1 ∧ 8 * a ^ 3 - 6 * a - 4 / 3 = 0 ∧ 8 * b ^ 3 - 6 * b - 4 / 3 = 0 ∧
      8 * c ^ 3 - 6 * c - 4 / 3 = 0 := by
  have hcont : Continuous (fun x : ℝ ↦ 8 * x ^ 3 - 6 * x - 4 / 3) := by fun_prop
  obtain ⟨a, ha, ha0⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ -1 / 2)
    hcont.continuousOn (show (0 : ℝ) ∈ Ioo _ _ by norm_num)
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Ioo' (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    hcont.continuousOn (show (0 : ℝ) ∈ Ioo _ _ by norm_num)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hcont.continuousOn (show (0 : ℝ) ∈ Ioo _ _ by norm_num)
  exact ⟨a, b, c, ha, hb, hc, ha0, hb0, hc0⟩

/-- 増減表より，-1 < x < 1 における f(x) = 0 の解は，-1 < x < -1/2，-1/2 < x < 1/2，
1/2 < x < 1 の各範囲の解 a，b，c だけである。 -/
theorem rootSet_eq {f : ℝ → ℝ} (hf : IsF f) {a b c : ℝ} (ha : a ∈ Ioo (-1) (-1 / 2))
    (hb : b ∈ Ioo (-1 / 2) (1 / 2)) (hc : c ∈ Ioo (1 / 2) 1)
    (ha0 : 8 * a ^ 3 - 6 * a - 4 / 3 = 0) (hb0 : 8 * b ^ 3 - 6 * b - 4 / 3 = 0)
    (hc0 : 8 * c ^ 3 - 6 * c - 4 / 3 = 0) :
    {x | x ∈ Ioo (-1) 1 ∧ f x = 0} = {a, b, c} := by
  obtain rfl := (part1 f).1 hf
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, hx0⟩
    rcases le_or_gt x (-1 / 2) with h | h
    · exact Or.inl (strictMonoOn_Iic.injOn h ha.2.le (hx0.trans ha0.symm))
    rcases le_or_gt x (1 / 2) with h' | h'
    · exact Or.inr (Or.inl (strictAntiOn_Icc.injOn ⟨h.le, h'⟩ ⟨hb.1.le, hb.2.le⟩
        (hx0.trans hb0.symm)))
    · exact Or.inr (Or.inr (strictMonoOn_Ici.injOn h'.le hc.1.le (hx0.trans hc0.symm)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨ha.1, by linarith [ha.2]⟩, ha0⟩
    · exact ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, hb0⟩
    · exact ⟨⟨by linarith [hc.1], hc.2⟩, hc0⟩

/-- (2) 方程式 f(x) = 0 は -1 < x < 1 の範囲に異なる3つの実数解をもつ。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f) : {x | x ∈ Ioo (-1) 1 ∧ f x = 0}.encard = 3 := by
  obtain ⟨a, b, c, ha, hb, hc, ha0, hb0, hc0⟩ := exists_roots
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbc : b < c := by linarith [hb.2, hc.1]
  rw [rootSet_eq hf ha hb hc ha0 hb0 hc0, encard_insert_of_notMem, encard_pair hbc.ne]
  · norm_num
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hab.ne, (hab.trans hbc).ne⟩

/-- (2) の3つの実数解は，小さい順に α < β < γ と並べられる。 -/
theorem exists_isRoots {f : ℝ → ℝ} (hf : IsF f) : ∃ α β γ, IsRoots f α β γ := by
  obtain ⟨a, b, c, ha, hb, hc, ha0, hb0, hc0⟩ := exists_roots
  exact ⟨a, b, c, by linarith [ha.2, hb.1], by linarith [hb.2, hc.1],
    rootSet_eq hf ha hb hc ha0 hb0 hc0⟩

/-- 小さい順に並べた3数 a < b < c と α < β < γ が集合として等しければ，α = a，β = b，
γ = c である。 -/
theorem eq_of_insert_eq {a b c α β γ : ℝ} (hab : a < b) (hbc : b < c) (hαβ : α < β)
    (hβγ : β < γ) (h : ({a, b, c} : Set ℝ) = {α, β, γ}) : α = a ∧ β = b ∧ γ = c := by
  have hα : α ∈ ({a, b, c} : Set ℝ) := h ▸ by simp
  have hβ : β ∈ ({a, b, c} : Set ℝ) := h ▸ by simp
  have hγ : γ ∈ ({a, b, c} : Set ℝ) := h ▸ by simp
  have ha : a ∈ ({α, β, γ} : Set ℝ) := h.symm ▸ by simp
  have hc : c ∈ ({α, β, γ} : Set ℝ) := h.symm ▸ by simp
  simp only [mem_insert_iff, mem_singleton_iff] at hα hβ hγ ha hc
  -- 最小のものどうし，最大のものどうしが等しい
  have hαa : α = a := by
    apply le_antisymm
    · rcases ha with h | h | h <;> linarith
    · rcases hα with h | h | h <;> linarith
  have hγc : γ = c := by
    apply le_antisymm
    · rcases hγ with h | h | h <;> linarith
    · rcases hc with h | h | h <;> linarith
  refine ⟨hαa, ?_, hγc⟩
  rcases hβ with h | h | h
  · linarith
  · exact h
  · linarith

/-- 増減表より，α ∈ (-1, -1/2)，β ∈ (-1/2, 1/2)，γ ∈ (1/2, 1) である。 -/
theorem mem_Ioo_of_isRoots {f : ℝ → ℝ} {α β γ : ℝ} (hf : IsF f) (h : IsRoots f α β γ) :
    α ∈ Ioo (-1) (-1 / 2) ∧ β ∈ Ioo (-1 / 2) (1 / 2) ∧ γ ∈ Ioo (1 / 2) 1 := by
  obtain ⟨a, b, c, ha, hb, hc, ha0, hb0, hc0⟩ := exists_roots
  obtain ⟨hαβ, hβγ, hS⟩ := h
  rw [rootSet_eq hf ha hb hc ha0 hb0 hc0] at hS
  obtain ⟨rfl, rfl, rfl⟩ :=
    eq_of_insert_eq (by linarith [ha.2, hb.1]) (by linarith [hb.2, hc.1]) hαβ hβγ hS
  exact ⟨ha, hb, hc⟩

/-- 解と係数の関係：8x³ - 6x - 4/3 = 0 の異なる3つの解 α，β，γ について α + β + γ = 0。 -/
theorem add_add_eq_zero {α β γ : ℝ} (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ)
    (hα : 8 * α ^ 3 - 6 * α - 4 / 3 = 0) (hβ : 8 * β ^ 3 - 6 * β - 4 / 3 = 0)
    (hγ : 8 * γ ^ 3 - 6 * γ - 4 / 3 = 0) : α + β + γ = 0 := by
  -- f(α) - f(β) = (α - β)(8(α² + αβ + β²) - 6)
  have h₁ : 8 * (α ^ 2 + α * β + β ^ 2) - 6 = 0 := by
    have : (α - β) * (8 * (α ^ 2 + α * β + β ^ 2) - 6) = 0 := by linear_combination hα - hβ
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hαβ)
  have h₂ : 8 * (β ^ 2 + β * γ + γ ^ 2) - 6 = 0 := by
    have : (β - γ) * (8 * (β ^ 2 + β * γ + γ ^ 2) - 6) = 0 := by linear_combination hβ - hγ
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hβγ)
  -- 差をとると (α - γ)(α + β + γ) = 0
  have : (α - γ) * (α + β + γ) = 0 := by linear_combination (h₁ - h₂) / 8
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hαγ)

/-- α，β，γ は f(x) = 0 の解である。 -/
theorem eq_zero_of_isRoots {f : ℝ → ℝ} {α β γ : ℝ} (h : IsRoots f α β γ) :
    f α = 0 ∧ f β = 0 ∧ f γ = 0 := by
  obtain ⟨-, -, hS⟩ := h
  have hα : α ∈ {x | x ∈ Ioo (-1) 1 ∧ f x = 0} := hS ▸ by simp
  have hβ : β ∈ {x | x ∈ Ioo (-1) 1 ∧ f x = 0} := hS ▸ by simp
  have hγ : γ ∈ {x | x ∈ Ioo (-1) 1 ∧ f x = 0} := hS ▸ by simp
  exact ⟨hα.2, hβ.2, hγ.2⟩

/-- (3) α + β + γ = 0 である。 -/
theorem part3 {f : ℝ → ℝ} {α β γ : ℝ} (hf : IsF f) (h : IsRoots f α β γ) :
    α + β + γ = 0 := by
  obtain ⟨hα, hβ, hγ⟩ := eq_zero_of_isRoots h
  obtain rfl := (part1 f).1 hf
  exact add_add_eq_zero h.1.ne h.2.1.ne (h.1.trans h.2.1).ne hα hβ hγ

/-- f(0) = -4/3 < 0 より β < 0。 -/
theorem beta_neg {f : ℝ → ℝ} {α β γ : ℝ} (hf : IsF f) (h : IsRoots f α β γ) : β < 0 := by
  obtain ⟨-, hβ, -⟩ := mem_Ioo_of_isRoots hf h
  obtain ⟨-, hβ0, -⟩ := eq_zero_of_isRoots h
  obtain rfl := (part1 f).1 hf
  refine (StrictAntiOn.lt_iff_gt strictAntiOn_Icc (by norm_num) ⟨hβ.1.le, hβ.2.le⟩).1 ?_
  change 8 * 0 ^ 3 - 6 * 0 - 4 / 3 < (fun x : ℝ ↦ 8 * x ^ 3 - 6 * x - 4 / 3) β
  rw [hβ0]
  norm_num

/-- (4) |β| < |α| < |γ| である。 -/
theorem part4 {f : ℝ → ℝ} {α β γ : ℝ} (hf : IsF f) (h : IsRoots f α β γ) :
    |β| < |α| ∧ |α| < |γ| := by
  obtain ⟨hα, hβ, hγ⟩ := mem_Ioo_of_isRoots hf h
  have hβ0 := beta_neg hf h
  have hsum := part3 hf h
  -- -1/2 < β < 0，-1 < α < -1/2 で，α + γ = -β > 0 より γ > -α > 0
  rw [abs_of_neg hβ0, abs_of_neg (by linarith [hα.2]), abs_of_pos (by linarith [hγ.1])]
  constructor <;> linarith [hα.2, hβ.1]

namespace Alt.Trig

open Real

/-- 3倍角の公式：x = cos θ とおくと 8x³ - 6x - 4/3 = 2cos 3θ - 4/3。 -/
theorem f_cos (θ : ℝ) : 8 * cos θ ^ 3 - 6 * cos θ - 4 / 3 = 2 * cos (3 * θ) - 4 / 3 := by
  rw [cos_three_mul]
  ring

/-- φ = arccos(2/3) は 0 < φ < π/2 をみたし，cos φ = 2/3。 -/
theorem arccos_two_thirds : arccos (2 / 3) ∈ Ioo 0 (π / 2) ∧ cos (arccos (2 / 3)) = 2 / 3 :=
  ⟨⟨arccos_pos.2 (by norm_num), arccos_lt_pi_div_two.2 (by norm_num)⟩,
    cos_arccos (by norm_num) (by norm_num)⟩

/-- 0 < φ < π/2 のとき，0 < t < 3π で cos t = cos φ となる t は φ，2π - φ，2π + φ。 -/
theorem cos_eq_cos_iff_of_mem {φ t : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) (ht : t ∈ Ioo 0 (3 * π)) :
    cos t = cos φ ↔ t = φ ∨ t = 2 * π - φ ∨ t = 2 * π + φ := by
  obtain ⟨hφ0, hφ1⟩ := hφ
  obtain ⟨ht0, ht1⟩ := ht
  have hπ := pi_pos
  constructor
  · rw [cos_eq_cos_iff]
    rintro ⟨k, hk | hk⟩
    · -- t = φ - 2kπ で，0 < t < 3π より k = 0, -1
      have h1 : (k : ℝ) < 1 := by
        by_contra! h
        nlinarith
      have h2 : (-2 : ℝ) < k := by
        by_contra! h
        nlinarith
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : -2 < k := by exact_mod_cast h2
      interval_cases k
      · right; right; push_cast at hk; linarith
      · left; push_cast at hk; linarith
    · -- t = 2kπ - φ で，0 < t < 3π より k = 1
      have h1 : (0 : ℝ) < k := by
        by_contra! h
        nlinarith
      have h2 : (k : ℝ) < 2 := by
        by_contra! h
        nlinarith
      have h1' : 0 < k := by exact_mod_cast h1
      have h2' : k < 2 := by exact_mod_cast h2
      interval_cases k
      right; left; push_cast at hk; linarith
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact cos_two_pi_sub φ
    · rw [add_comm, cos_add_two_pi]

/-- 0 < θ < π のとき -1 < cos θ < 1。 -/
theorem cos_mem_Ioo {θ : ℝ} (h : θ ∈ Ioo 0 π) : cos θ ∈ Ioo (-1) 1 := by
  have hθ : θ ∈ Icc 0 π := ⟨h.1.le, h.2.le⟩
  constructor
  · have := strictAntiOn_cos hθ ⟨pi_pos.le, le_rfl⟩ h.2
    rwa [cos_pi] at this
  · have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ hθ h.1
    rwa [cos_zero] at this

/-- φ = arccos(2/3) として，-1 < x < 1 における f(x) = 0 の解は cos((2π + φ)/3)，
cos((2π - φ)/3)，cos(φ/3) である（x = cos θ（0 < θ < π）とおくと cos 3θ = 2/3）。 -/
theorem rootSet_eq {f : ℝ → ℝ} (hf : IsF f) :
    {x | x ∈ Ioo (-1) 1 ∧ f x = 0} = {cos ((2 * π + arccos (2 / 3)) / 3),
      cos ((2 * π - arccos (2 / 3)) / 3), cos (arccos (2 / 3) / 3)} := by
  obtain rfl := (part1 f).1 hf
  obtain ⟨⟨hφ0, hφ1⟩, hcosφ⟩ := arccos_two_thirds
  set φ := arccos (2 / 3)
  have hπ := pi_pos
  -- x = cos θ（0 < θ < π）のとき，f(x) = 0 ⇔ cos 3θ = cos φ
  have key : ∀ θ ∈ Ioo 0 π, (8 * cos θ ^ 3 - 6 * cos θ - 4 / 3 = 0 ↔
      3 * θ = φ ∨ 3 * θ = 2 * π - φ ∨ 3 * θ = 2 * π + φ) := by
    intro θ hθ
    rw [← cos_eq_cos_iff_of_mem ⟨hφ0, hφ1⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, f_cos,
      hcosφ]
    constructor <;> intro h <;> linarith
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hx0⟩
    have hθ : arccos x ∈ Ioo 0 π := ⟨arccos_pos.2 hx.2, arccos_lt_pi.2 hx.1⟩
    rw [← cos_arccos hx.1.le hx.2.le] at hx0 ⊢
    rcases (key _ hθ).1 hx0 with h | h | h
    · right; right; congr 1; linarith
    · right; left; congr 1; linarith
    · left; congr 1; linarith
  · rintro (rfl | rfl | rfl)
    · have hθ : (2 * π + φ) / 3 ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
      exact ⟨cos_mem_Ioo hθ, (key _ hθ).2 (Or.inr (Or.inr (by ring)))⟩
    · have hθ : (2 * π - φ) / 3 ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
      exact ⟨cos_mem_Ioo hθ, (key _ hθ).2 (Or.inr (Or.inl (by ring)))⟩
    · have hθ : φ / 3 ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
      exact ⟨cos_mem_Ioo hθ, (key _ hθ).2 (Or.inl (by ring))⟩

/-- φ = arccos(2/3) として，cos((2π + φ)/3) < -1/2 < cos((2π - φ)/3) < 0 で，
-cos((2π + φ)/3) = cos((π - φ)/3) < cos(φ/3)。 -/
theorem cos_bounds :
    cos ((2 * π + arccos (2 / 3)) / 3) < -1 / 2 ∧ -1 / 2 < cos ((2 * π - arccos (2 / 3)) / 3) ∧
      cos ((2 * π - arccos (2 / 3)) / 3) < 0 ∧
        -cos ((2 * π + arccos (2 / 3)) / 3) < cos (arccos (2 / 3) / 3) := by
  obtain ⟨⟨hφ0, hφ1⟩, -⟩ := arccos_two_thirds
  set φ := arccos (2 / 3)
  have hπ := pi_pos
  -- cos(2π/3) = -1/2
  have h23 : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    norm_num
  have mem : ∀ θ, 0 ≤ θ → θ ≤ π → θ ∈ Icc 0 π := fun θ h₁ h₂ ↦ ⟨h₁, h₂⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h23]
    exact strictAntiOn_cos (mem _ (by linarith) (by linarith)) (mem _ (by linarith) (by linarith))
      (by linarith)
  · rw [← h23]
    exact strictAntiOn_cos (mem _ (by linarith) (by linarith)) (mem _ (by linarith) (by linarith))
      (by linarith)
  · rw [← cos_pi_div_two]
    exact strictAntiOn_cos (mem _ (by linarith) (by linarith)) (mem _ (by linarith) (by linarith))
      (by linarith)
  · rw [← cos_pi_sub, show π - (2 * π + φ) / 3 = (π - φ) / 3 by ring]
    exact strictAntiOn_cos (mem _ (by linarith) (by linarith)) (mem _ (by linarith) (by linarith))
      (by linarith)

/-- (2) 別解（三角関数の置き換え）：方程式 f(x) = 0 は -1 < x < 1 の範囲に異なる3つの実数解を
もつ。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f) : {x | x ∈ Ioo (-1) 1 ∧ f x = 0}.encard = 3 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cos_bounds
  rw [rootSet_eq hf, encard_insert_of_notMem, encard_pair (by linarith)]
  · norm_num
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    constructor <;> intro h <;> linarith

/-- (4) 別解（三角関数の置き換え）：|β| < |α| < |γ| である。 -/
theorem part4 {f : ℝ → ℝ} {α β γ : ℝ} (hf : IsF f) (h : IsRoots f α β γ) :
    |β| < |α| ∧ |α| < |γ| := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cos_bounds
  obtain ⟨hαβ, hβγ, hS⟩ := h
  rw [rootSet_eq hf] at hS
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_insert_eq (by linarith) (by linarith) hαβ hβγ hS
  rw [abs_of_neg h₃, abs_of_neg (by linarith), abs_of_pos (by linarith)]
  constructor <;> linarith

end Alt.Trig

end NyushiMath.YNU.Y2026.LateHumanities.Problem01
