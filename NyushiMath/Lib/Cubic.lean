module

public import Mathlib

/-!
# 3次関数の極限と3次方程式の実数解

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 3次関数 f(x) = ax³ + bx² + cx + d（a > 0）は x → ∞ で ∞，x → -∞ で -∞ に発散する（a < 0 なら逆）。
- 実数係数の3次方程式は実数解をもつ。a > 0 で f(x₀) ≧ 0 なら x ≦ x₀ に，f(x₀) ≦ 0 なら x ≧ x₀ に
  実数解をもつ。
- 3次方程式の実数解の個数：f'(x) = 0 が相異なる2解 α < β をもつとき，f(x) = 0 の実数解の個数は
  極大値と極小値の積 f(α)f(β) が負なら3個，0 なら2個，正なら1個。f' の判別式 b² - 3ac ≦ 0 なら
  （f は単調で）1個。

Mathlib には多項式 `Polynomial` の値の極限（`Polynomial.tendsto_atTop_of_leadingCoeff_nonneg`・
`Polynomial.tendsto_atBot_of_leadingCoeff_nonpos`）はあるが，実数の式で書いた3次関数の形と，
x → -∞ での極限，実数解の存在・個数の形はない。
-/

@[expose] public section

namespace NyushiMath

open Filter Topology Set

/-- 3次関数の極限（x → ∞）：a > 0 のとき，x → ∞ で ax³ + bx² + cx + d → ∞。 -/
theorem tendsto_cubic_atTop {a b c d : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) atTop atTop := by
  have h := (Cubic.toPoly ⟨a, b, c, d⟩).tendsto_atTop_of_leadingCoeff_nonneg
    (by rw [Cubic.degree_of_a_ne_zero' ha.ne']; norm_num)
    (by rw [Cubic.leadingCoeff_of_a_ne_zero' ha.ne']; exact ha.le)
  simpa [Cubic.toPoly] using h

/-- 3次関数の極限（x → -∞）：a > 0 のとき，x → -∞ で ax³ + bx² + cx + d → -∞。 -/
theorem tendsto_cubic_atBot {a b c d : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) atBot atBot := by
  have h := (Cubic.toPoly ⟨-a, b, -c, d⟩).tendsto_atBot_of_leadingCoeff_nonpos
    (by rw [Cubic.degree_of_a_ne_zero' (neg_ne_zero.2 ha.ne')]; norm_num)
    (by rw [Cubic.leadingCoeff_of_a_ne_zero' (neg_ne_zero.2 ha.ne')]; linarith)
  refine (h.comp tendsto_neg_atBot_atTop).congr fun x ↦ ?_
  simp [Cubic.toPoly]
  ring

/-- 3次関数の極限（a < 0，x → ∞）：a < 0 のとき，x → ∞ で ax³ + bx² + cx + d → -∞。
`tendsto_cubic_atTop` を -f に使う。 -/
theorem tendsto_cubic_atTop_of_neg {a b c d : ℝ} (ha : a < 0) :
    Tendsto (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) atTop atBot := by
  refine (tendsto_neg_atTop_atBot.comp
    (tendsto_cubic_atTop (b := -b) (c := -c) (d := -d) (neg_pos.2 ha))).congr fun x ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- 3次関数の極限（a < 0，x → -∞）：a < 0 のとき，x → -∞ で ax³ + bx² + cx + d → ∞。
`tendsto_cubic_atBot` を -f に使う。 -/
theorem tendsto_cubic_atBot_of_neg {a b c d : ℝ} (ha : a < 0) :
    Tendsto (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) atBot atTop := by
  refine (tendsto_neg_atBot_atTop.comp
    (tendsto_cubic_atBot (b := -b) (c := -c) (d := -d) (neg_pos.2 ha))).congr fun x ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- 3次方程式の実数解（x₀ 以下の解）：a > 0 で f(x) = ax³ + bx² + cx + d が f(x₀) ≧ 0 を満たすなら，
f(x) = 0 は x ≦ x₀ に実数解をもつ（x → -∞ で f(x) → -∞ と中間値の定理）。 -/
theorem exists_le_cubic_eq_zero {a b c d x₀ : ℝ} (ha : 0 < a)
    (h : 0 ≤ a * x₀ ^ 3 + b * x₀ ^ 2 + c * x₀ + d) :
    ∃ x ≤ x₀, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 := by
  obtain ⟨y, hy⟩ := ((tendsto_cubic_atBot (b := b) (c := c) (d := d) ha).eventually
    (eventually_le_atBot 0)).and (eventually_le_atBot x₀) |>.exists
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hy.2
    (f := fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) (by fun_prop) ⟨hy.1, h⟩
  exact ⟨x, hx.2, hx'⟩

/-- 3次方程式の実数解（x₀ 以上の解）：a > 0 で f(x) = ax³ + bx² + cx + d が f(x₀) ≦ 0 を満たすなら，
f(x) = 0 は x ≧ x₀ に実数解をもつ（x → ∞ で f(x) → ∞ と中間値の定理）。 -/
theorem exists_ge_cubic_eq_zero {a b c d x₀ : ℝ} (ha : 0 < a)
    (h : a * x₀ ^ 3 + b * x₀ ^ 2 + c * x₀ + d ≤ 0) :
    ∃ x ≥ x₀, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 := by
  obtain ⟨y, hy⟩ := ((tendsto_cubic_atTop (b := b) (c := c) (d := d) ha).eventually
    (eventually_ge_atTop 0)).and (eventually_ge_atTop x₀) |>.exists
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hy.2
    (f := fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) (by fun_prop) ⟨h, hy.1⟩
  exact ⟨x, hx.1, hx'⟩

/-- 実数係数の3次方程式は実数解をもつ：a ≠ 0 のとき，ax³ + bx² + cx + d = 0 は実数解をもつ。
a > 0 なら `exists_le_cubic_eq_zero` で，f(x₀) ≧ 0 となる x₀ を x → ∞ の極限からとる。 -/
theorem exists_cubic_eq_zero {a b c d : ℝ} (ha : a ≠ 0) :
    ∃ x, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 := by
  -- a < 0 なら両辺に -1 を掛けて a > 0 の場合に帰着する。
  wlog hpos : 0 < a generalizing a b c d
  · obtain ⟨x, hx⟩ := this (a := -a) (b := -b) (c := -c) (d := -d) (neg_ne_zero.2 ha)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) ha))
    exact ⟨x, by linear_combination -hx⟩
  obtain ⟨y, hy⟩ := ((tendsto_cubic_atTop (b := b) (c := c) (d := d) hpos).eventually
    (eventually_ge_atTop 0)).exists
  obtain ⟨x, -, hx⟩ := exists_le_cubic_eq_zero hpos hy
  exact ⟨x, hx⟩
/-! ### 3次方程式の実数解の個数 -/

/-- 3次方程式の実数解の個数：a ≠ 0，f(x) = ax³ + bx² + cx + d とし，f'(x) = 3ax² + 2bx + c = 0 が
相異なる2解 α < β をもつ（f が x = α，β で極値をとる）とき，f(x) = 0 の実数解の個数は，
極値の積 f(α)f(β) が負なら3個，0 なら2個，正なら1個。増減表（x ≦ α，α ≦ x ≦ β，x ≧ β の
それぞれで単調）と中間値の定理による。 -/
theorem encard_cubic_eq_zero {a b c d α β : ℝ} (ha : a ≠ 0) (hαβ : α < β)
    (hα : 3 * a * α ^ 2 + 2 * b * α + c = 0) (hβ : 3 * a * β ^ 2 + 2 * b * β + c = 0) :
    {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0}.encard =
      if (a * α ^ 3 + b * α ^ 2 + c * α + d) * (a * β ^ 3 + b * β ^ 2 + c * β + d) < 0 then 3
      else if (a * α ^ 3 + b * α ^ 2 + c * α + d) * (a * β ^ 3 + b * β ^ 2 + c * β + d) = 0 then 2
      else 1 := by
  -- a < 0 なら係数をすべて -1 倍して a > 0 の場合に帰着する（解の集合も f(α)f(β) も変わらない）。
  wlog hpos : 0 < a generalizing a b c d
  · have h := this (a := -a) (b := -b) (c := -c) (d := -d) (neg_ne_zero.2 ha)
      (by linear_combination -hα) (by linear_combination -hβ)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) ha))
    have hS : {x : ℝ | -a * x ^ 3 + -b * x ^ 2 + -c * x + -d = 0} =
        {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} := by
      ext x
      simp only [mem_ofPred_eq]
      constructor <;> intro h <;> linear_combination -h
    rwa [hS, show (-a * α ^ 3 + -b * α ^ 2 + -c * α + -d) *
        (-a * β ^ 3 + -b * β ^ 2 + -c * β + -d) =
      (a * α ^ 3 + b * α ^ 2 + c * α + d) * (a * β ^ 3 + b * β ^ 2 + c * β + d) by ring] at h
  set f : ℝ → ℝ := fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d with hf
  change {x | f x = 0}.encard = if f α * f β < 0 then 3 else if f α * f β = 0 then 2 else 1
  -- f'(x) = 3a(x - α)(x - β)。
  have hb : 2 * b = -3 * a * (α + β) := by
    have h : (α - β) * (3 * a * (α + β) + 2 * b) = 0 := by linear_combination hα - hβ
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hαβ.ne)
  have hc : c = 3 * a * α * β := by linear_combination hα - α * hb
  have hd (x : ℝ) : deriv f x = 3 * a * (x - α) * (x - β) := by
    have h : HasDerivAt f (a * (3 * x ^ 2) + b * (2 * x) + c * 1) x := by
      have := ((((hasDerivAt_pow 3 x).const_mul a).fun_add
        ((hasDerivAt_pow 2 x).const_mul b)).fun_add ((hasDerivAt_id' x).const_mul c)).add_const d
      convert this using 1
      norm_num
    rw [h.deriv]
    linear_combination x * hb + hc
  have hcont : Continuous f := by fun_prop
  -- 増減：x ≦ α で増加，α ≦ x ≦ β で減少，x ≧ β で増加。
  have h₁ : StrictMonoOn f (Iic α) := strictMonoOn_of_deriv_pos (convex_Iic α) hcont.continuousOn
    fun x hx ↦ by
      rw [interior_Iic, mem_Iio] at hx
      rw [hd]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) (by linarith))
        (by linarith)
  have h₂ : StrictAntiOn f (Icc α β) := strictAntiOn_of_deriv_neg (convex_Icc α β)
    hcont.continuousOn fun x hx ↦ by
      rw [interior_Icc, mem_Ioo] at hx
      rw [hd]
      exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith)) (by linarith)
  have h₃ : StrictMonoOn f (Ici β) := strictMonoOn_of_deriv_pos (convex_Ici β) hcont.continuousOn
    fun x hx ↦ by
      rw [interior_Ici, mem_Ioi] at hx
      rw [hd]
      exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have hαβf : f β < f α := h₂ ⟨le_rfl, hαβ.le⟩ ⟨hαβ.le, le_rfl⟩ hαβ
  -- 各区間の解は高々1つ。
  have u₁ {x y : ℝ} (hx : x ≤ α) (hy : y ≤ α) (h : f x = 0) (h' : f y = 0) : x = y :=
    h₁.injOn hx hy (h.trans h'.symm)
  have u₂ {x y : ℝ} (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) (h : f x = 0) (h' : f y = 0) : x = y :=
    h₂.injOn hx hy (h.trans h'.symm)
  have u₃ {x y : ℝ} (hx : β ≤ x) (hy : β ≤ y) (h : f x = 0) (h' : f y = 0) : x = y :=
    h₃.injOn hx hy (h.trans h'.symm)
  -- 解 x の位置：x ≦ α なら f(α) ≧ 0，α ≦ x ≦ β なら f(β) ≦ 0 ≦ f(α)，x ≧ β なら f(β) ≦ 0。
  have l₁ {x : ℝ} (hx : x ≤ α) (h : f x = 0) : 0 ≤ f α := h ▸ h₁.monotoneOn hx (mem_Iic.2 le_rfl) hx
  have l₃ {x : ℝ} (hx : β ≤ x) (h : f x = 0) : f β ≤ 0 := h ▸ h₃.monotoneOn (mem_Ici.2 le_rfl) hx hx
  have l₂ {x : ℝ} (hx : x ∈ Icc α β) (h : f x = 0) : f β ≤ 0 ∧ 0 ≤ f α :=
    ⟨h ▸ h₂.antitoneOn hx ⟨hαβ.le, le_rfl⟩ hx.2, h ▸ h₂.antitoneOn ⟨le_rfl, hαβ.le⟩ hx hx.1⟩
  -- 解の存在：f(α) ≧ 0 なら x ≦ α に，f(β) ≦ 0 なら x ≧ β に，f(β) ≦ 0 ≦ f(α) なら α ≦ x ≦ β に解がある。
  have e₁ (h : 0 ≤ f α) : ∃ x ≤ α, f x = 0 := exists_le_cubic_eq_zero hpos h
  have e₃ (h : f β ≤ 0) : ∃ x ≥ β, f x = 0 := exists_ge_cubic_eq_zero hpos h
  have e₂ (h : f β ≤ 0) (h' : 0 ≤ f α) : ∃ x ∈ Icc α β, f x = 0 :=
    intermediate_value_Icc' hαβ.le hcont.continuousOn ⟨h, h'⟩
  split_ifs with hn hz
  -- f(α) > 0 > f(β)：3個。
  · have hα0 : 0 < f α := by nlinarith
    have hβ0 : f β < 0 := by nlinarith
    obtain ⟨x, hx, hfx⟩ := e₁ hα0.le
    obtain ⟨y, hy, hfy⟩ := e₂ hβ0.le hα0.le
    obtain ⟨z, hz, hfz⟩ := e₃ hβ0.le
    have hx' : x < α := lt_of_le_of_ne hx (by rintro rfl; linarith)
    have hy₁ : α < y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
    have hy₂ : y < β := lt_of_le_of_ne hy.2 (by rintro rfl; linarith)
    have hz' : β < z := lt_of_le_of_ne hz (by rintro rfl; linarith)
    rw [encard_eq_three]
    refine ⟨x, y, z, by linarith, by linarith, by linarith, ?_⟩
    ext t
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ht ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
    rcases le_total t α with h | h
    · exact Or.inl (u₁ h hx ht hfx)
    rcases le_total t β with h' | h'
    · exact Or.inr (Or.inl (u₂ ⟨h, h'⟩ hy ht hfy))
    · exact Or.inr (Or.inr (u₃ h' hz ht hfz))
  -- f(α) = 0 または f(β) = 0：2個。
  · rw [encard_eq_two]
    rcases mul_eq_zero.1 hz with h0 | h0
    · obtain ⟨z, hz, hfz⟩ := e₃ (by linarith)
      have hz' : β < z := lt_of_le_of_ne hz (by rintro rfl; linarith)
      refine ⟨α, z, by linarith, ?_⟩
      ext t
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ht ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
      rcases le_total t α with h | h
      · exact Or.inl (u₁ h le_rfl ht h0)
      rcases le_total t β with h' | h'
      · exact Or.inl (u₂ ⟨h, h'⟩ ⟨le_rfl, hαβ.le⟩ ht h0)
      · exact Or.inr (u₃ h' hz ht hfz)
    · obtain ⟨x, hx, hfx⟩ := e₁ (by linarith)
      have hx' : x < α := lt_of_le_of_ne hx (by rintro rfl; linarith)
      refine ⟨x, β, by linarith, ?_⟩
      ext t
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ht ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
      rcases le_total t α with h | h
      · exact Or.inl (u₁ h hx ht hfx)
      rcases le_total t β with h' | h'
      · exact Or.inr (u₂ ⟨h, h'⟩ ⟨hαβ.le, le_rfl⟩ ht h0)
      · exact Or.inr (u₃ h' le_rfl ht h0)
  -- f(α)，f(β) が同符号：1個。
  · rw [encard_eq_one]
    have hp : 0 < f α * f β := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hz)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp with ⟨hα0, hβ0⟩ | ⟨hα0, hβ0⟩
    · obtain ⟨x, hx, hfx⟩ := e₁ hα0.le
      refine ⟨x, ?_⟩
      ext t
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ht ↦ ?_, by rintro rfl; exact hfx⟩
      rcases le_total t α with h | h
      · exact u₁ h hx ht hfx
      rcases le_total t β with h' | h'
      · linarith [(l₂ ⟨h, h'⟩ ht).1]
      · linarith [l₃ h' ht]
    · obtain ⟨z, hz, hfz⟩ := e₃ hβ0.le
      refine ⟨z, ?_⟩
      ext t
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ht ↦ ?_, by rintro rfl; exact hfz⟩
      rcases le_total t α with h | h
      · linarith [l₁ h ht]
      rcases le_total t β with h' | h'
      · linarith [(l₂ ⟨h, h'⟩ ht).2]
      · exact u₃ h' hz ht hfz

/-- 3次方程式の実数解の個数（極値をもたない場合）：a ≠ 0 で，f'(x) = 3ax² + 2bx + c の判別式
D/4 = b² - 3ac が D/4 ≦ 0 なら，f は単調で，ax³ + bx² + cx + d = 0 の実数解はただ1個。 -/
theorem encard_cubic_eq_zero_of_discrim_nonpos {a b c d : ℝ} (ha : a ≠ 0)
    (hD : b ^ 2 - 3 * a * c ≤ 0) : {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0}.encard = 1 := by
  wlog hpos : 0 < a generalizing a b c d
  · have h := this (a := -a) (b := -b) (c := -c) (d := -d) (neg_ne_zero.2 ha) (by linarith)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) ha))
    have hS : {x : ℝ | -a * x ^ 3 + -b * x ^ 2 + -c * x + -d = 0} =
        {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} := by
      ext x
      simp only [mem_ofPred_eq]
      constructor <;> intro h <;> linear_combination -h
    rwa [hS] at h
  obtain ⟨x, hx⟩ := exists_cubic_eq_zero (b := b) (c := c) (d := d) ha
  rw [encard_eq_one]
  refine ⟨x, Set.ext fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ (mem_singleton_iff.1 ht) ▸ hx⟩⟩
  -- f(t) - f(x) = (t - x)Q，12aQ = (3a(t + x) + 2b)² + 4(3ac - b²) + 3a²(t - x)² > 0（t ≠ x）。
  by_contra hne
  have hne' : t - x ≠ 0 := sub_ne_zero.2 hne
  have h : (t - x) * (a * (t ^ 2 + t * x + x ^ 2) + b * (t + x) + c) = 0 := by
    rw [mem_ofPred_eq] at ht
    linear_combination ht - hx
  have hQ : 0 < a * (t ^ 2 + t * x + x ^ 2) + b * (t + x) + c := by
    nlinarith [sq_nonneg (3 * a * (t + x) + 2 * b),
      mul_pos (mul_pos hpos hpos) (pow_pos (abs_pos.2 hne') 2), sq_abs (t - x)]
  exact hne' ((mul_eq_zero.1 h).resolve_right hQ.ne')

/-- 3次方程式が異なる3つの実数解をもつ条件：a ≠ 0，f(x) = ax³ + bx² + cx + d とし，
f'(x) = 0 が相異なる2解 α < β をもつとき，f(x) = 0 が異なる3つの実数解をもつのは，
極大値と極小値が異符号 f(α)f(β) < 0 のとき。`encard_cubic_eq_zero` で個数が3の場合。 -/
theorem encard_cubic_eq_zero_eq_three_iff {a b c d α β : ℝ} (ha : a ≠ 0) (hαβ : α < β)
    (hα : 3 * a * α ^ 2 + 2 * b * α + c = 0) (hβ : 3 * a * β ^ 2 + 2 * b * β + c = 0) :
    {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0}.encard = 3 ↔
      (a * α ^ 3 + b * α ^ 2 + c * α + d) * (a * β ^ 3 + b * β ^ 2 + c * β + d) < 0 := by
  rw [encard_cubic_eq_zero ha hαβ hα hβ]
  split_ifs with h h' <;> simp [h]

end NyushiMath
