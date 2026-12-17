module

public import Mathlib

/-!
# 北海道大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Science.Problem03

open Complex ComplexConjugate Real

/-- 原点 O を中心とする半径 1 の円 C。 -/
def C : Set ℂ := {z | ‖z‖ = 1}

/-- α = x + yi とおくと，α が C 上にあることは x² + y² = 1 と同値。 -/
theorem mem_C_iff (α : ℂ) : α ∈ C ↔ α.re ^ 2 + α.im ^ 2 = 1 := by
  rw [C, Set.mem_ofPred_eq, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
    normSq_apply, one_pow, sq, sq]

/-- α = x + yi とおくと α + ᾱ = 2x，α - ᾱ = 2yi なので，|α + ᾱ| = |α - ᾱ| は |x| = |y| と
同値。 -/
theorem norm_add_conj_eq_norm_sub_conj_iff (α : ℂ) :
    ‖α + conj α‖ = ‖α - conj α‖ ↔ |α.re| = |α.im| := by
  rw [add_conj, sub_conj, norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  constructor <;> intro h <;> linarith

/-- 偏角 θ が π/2 < θ < π を満たすことは，点が第2象限にある（実部が負で虚部が正）ことと
同値。 -/
theorem arg_mem_Ioo_iff (α : ℂ) : arg α ∈ Set.Ioo (π / 2) π ↔ α.re < 0 ∧ 0 < α.im := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hre : α.re < 0 := by
      by_contra h
      have := abs_arg_le_pi_div_two_iff.2 (not_lt.1 h)
      linarith [le_abs_self (arg α)]
    refine ⟨hre, ?_⟩
    rcases (arg_nonneg_iff.1 (by linarith [pi_pos])).lt_or_eq with h | h
    · exact h
    · exact absurd (arg_eq_pi_iff.2 ⟨hre, h.symm⟩) h₂.ne
  · rintro ⟨hre, him⟩
    refine ⟨?_, arg_lt_pi_iff.2 (Or.inr him.ne')⟩
    have h1 : ¬|arg α| ≤ π / 2 := fun h ↦ (abs_arg_le_pi_div_two_iff.1 h).not_gt hre
    rw [abs_of_nonneg (arg_nonneg_iff.2 him.le)] at h1
    exact not_le.1 h1

/-- (1) C 上の点 α が |α + ᾱ| = |α - ᾱ| を満たし，偏角 θ が π/2 < θ < π を満たすのは
α = (-1 + i)/√2 のときに限る（Mathlib の arg は -π < arg ≤ π にとるが，この範囲は
0 ≤ arg < 2π にとっても同じ）。 -/
theorem part1 (α : ℂ) :
    (α ∈ C ∧ ‖α + conj α‖ = ‖α - conj α‖ ∧ arg α ∈ Set.Ioo (π / 2) π) ↔
      α = (-1 + I) / √2 := by
  rw [mem_C_iff, norm_add_conj_eq_norm_sub_conj_iff, arg_mem_Ioo_iff]
  have hs : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨h₁, h₂, hre, him⟩
    rw [abs_of_neg hre, abs_of_pos him] at h₂
    -- y = -x を円の式に代入して 2x² = 1，x < 0 より x√2 = -1
    have hx : α.re * √2 = -1 := by
      have h : (α.re * √2) ^ 2 = 1 := by rw [mul_pow, hs2]; nlinarith
      have hneg : α.re * √2 < 0 := mul_neg_of_neg_of_pos hre hs
      nlinarith
    have hy : α.im * √2 = 1 := by rw [← h₂, neg_mul, hx, neg_neg]
    rw [eq_div_iff (by exact_mod_cast hs.ne')]
    apply Complex.ext <;> simp <;> linarith
  · rintro rfl
    have hre : ((-1 + I) / √2 : ℂ).re = -1 / √2 := by simp
    have him : ((-1 + I) / √2 : ℂ).im = 1 / √2 := by simp
    rw [hre, him, div_pow, div_pow, hs2, neg_div, abs_neg]
    exact ⟨by norm_num, rfl, neg_lt_zero.2 (by positivity), by positivity⟩

/-- (2) の β の条件：虚部が正で β³ = 1。 -/
def IsBeta (β : ℂ) : Prop := 0 < β.im ∧ β ^ 3 = 1

/-- 虚部が正で β³ = 1 を満たす β が存在する。 -/
theorem exists_isBeta : ∃ β, IsBeta β := by
  refine ⟨(-1 + √3 * I) / 2, by simp, ?_⟩
  have hI : I ^ 2 = -1 := I_sq
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linear_combination (1 / 8) * ((√3 : ℂ) ^ 3 * I - 3 * (√3 : ℂ) ^ 2) * hI +
    (1 / 8) * (3 - (√3 : ℂ) * I) * hs

/-- β³ = 1 より |β|³ = 1 なので |β| = 1。 -/
theorem norm_eq_one {β : ℂ} (hβ : IsBeta β) : ‖β‖ = 1 := by
  have h : ‖β‖ ^ 3 = 1 := by rw [← norm_pow, hβ.2, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h

/-- β³ - 1 = (β - 1)(β² + β + 1) で，虚部が正なので β ≠ 1，よって β² + β + 1 = 0。 -/
theorem sq_add_add_one_eq_zero {β : ℂ} (hβ : IsBeta β) : β ^ 2 + β + 1 = 0 := by
  have h : (β - 1) * (β ^ 2 + β + 1) = 0 := by linear_combination hβ.2
  have hne : β - 1 ≠ 0 := by
    intro h1
    have := congrArg im h1
    simp at this
    linarith [hβ.1]
  exact (mul_eq_zero.1 h).resolve_left hne

/-- β² + β + 1 = 0 で虚部が正なので，β = (-1 + √3 i)/2。 -/
theorem eq_of_isBeta {β : ℂ} (hβ : IsBeta β) : β = (-1 + √3 * I) / 2 := by
  have h := sq_add_add_one_eq_zero hβ
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sq, add_re, mul_re, one_re, zero_re, add_im, mul_im, one_im, add_zero,
    zero_im] at hre him
  have ha : β.re = -1 / 2 := by
    have : β.im * (2 * β.re + 1) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hβ.1.ne'
    linarith
  have hb : β.im = √3 / 2 := by
    have : β.im ^ 2 = (√3 / 2) ^ 2 := by
      rw [ha] at hre
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    exact (pow_left_inj₀ hβ.1.le (by positivity) (by norm_num)).1 this
  apply Complex.ext <;> simp [ha, hb]

/-- |β| = 1 で w ≠ 0 のとき，z = β + 1/w が C 上にあることは |w + β̄| = |w|（w が 0 と -β̄ から
等距離）と同値。|β + 1/w| = 1 の両辺に |w| を掛けて |βw + 1| = |w|，βw + 1 = β(w + β̄) による。 -/
theorem add_inv_mem_C_iff {β w : ℂ} (hβ : ‖β‖ = 1) (hw : w ≠ 0) :
    β + w⁻¹ ∈ C ↔ ‖w + conj β‖ = ‖w‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h₁ : ‖β + w⁻¹‖ * ‖w‖ = ‖β * w + 1‖ := by
    rw [← norm_mul, add_mul, inv_mul_cancel₀ hw]
  have h₂ : ‖β * w + 1‖ = ‖w + conj β‖ := by
    have : β * (w + conj β) = β * w + 1 := by
      rw [mul_add, mul_conj, normSq_eq_norm_sq, hβ]
      simp
    rw [← this, norm_mul, hβ, one_mul]
  rw [C, Set.mem_ofPred_eq, ← h₂, ← h₁]
  constructor
  · intro h
    rw [h, one_mul]
  · intro h
    exact mul_right_cancel₀ hw'.ne' (h.trans (one_mul _).symm)

/-- β = (-1 + √3 i)/2 のとき，w = u + vi とおくと |w + β̄| = |w| は u + √3 v = 1 と同値
（0 と -β̄ を結ぶ線分の垂直二等分線）。 -/
theorem norm_add_conj_eq_norm_iff (w : ℂ) :
    ‖w + conj ((-1 + √3 * I) / 2)‖ = ‖w‖ ↔ w.re + √3 * w.im = 1 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : conj ((-1 + √3 * I) / 2 : ℂ) = (-1 - √3 * I) / 2 := by
    rw [map_div₀, map_add, map_neg, map_one, map_mul, conj_ofReal, conj_I, map_ofNat]
    ring
  have hre : (w + conj ((-1 + √3 * I) / 2)).re = w.re - 1 / 2 := by rw [hc]; simp; ring
  have him : (w + conj ((-1 + √3 * I) / 2)).im = w.im - √3 / 2 := by rw [hc]; simp; ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply, hre, him]
  constructor <;> intro h <;> nlinarith

/-- (2) z が β を除く C 上を動くとき，w(z - β) = 1 を満たす点 w が描く図形は，
w = u + vi として直線 u + √3 v = 1 の全体。 -/
theorem part2 (β : ℂ) (hβ : IsBeta β) :
    {w : ℂ | ∃ z ∈ C \ {β}, w * (z - β) = 1} = {w | w.re + √3 * w.im = 1} := by
  have hβ₁ := norm_eq_one hβ
  have hβv := eq_of_isBeta hβ
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz, -⟩, h⟩
    -- w(z - β) = 1 より w ≠ 0 で z = β + 1/w
    have hw : w ≠ 0 := left_ne_zero_of_mul_eq_one h
    have hz' : z = β + w⁻¹ := by
      rw [← eq_inv_of_mul_eq_one_right h]
      ring
    rwa [hz', add_inv_mem_C_iff hβ₁ hw, hβv, norm_add_conj_eq_norm_iff] at hz
  · intro h
    -- 直線は原点を通らないので w ≠ 0，z = β + 1/w とおけばよい
    have hw : w ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨β + w⁻¹, ⟨?_, ?_⟩, ?_⟩
    · rwa [add_inv_mem_C_iff hβ₁ hw, hβv, norm_add_conj_eq_norm_iff]
    · simpa using hw
    · rw [add_sub_cancel_left, mul_inv_cancel₀ hw]

namespace Alt.Polar

/-- C 上の点 α は，偏角を θ として α = cos θ + i sin θ と表される。 -/
theorem eq_cos_add_sin_mul_I {α : ℂ} (h : α ∈ C) :
    α = (Real.cos (arg α) : ℂ) + Real.sin (arg α) * I := by
  have := norm_mul_cos_add_sin_mul_I α
  rw [show ‖α‖ = 1 from h, ofReal_one, one_mul] at this
  rw [ofReal_cos, ofReal_sin]
  exact this.symm

/-- α = cos θ + i sin θ のとき α + ᾱ = 2cos θ，α - ᾱ = 2i sin θ なので，|α + ᾱ| = |α - ᾱ| は
|cos θ| = |sin θ| と同値。 -/
theorem norm_add_conj_eq_iff_abs_cos_eq_abs_sin (θ : ℝ) :
    ‖((Real.cos θ : ℂ) + Real.sin θ * I) + conj ((Real.cos θ : ℂ) + Real.sin θ * I)‖ =
        ‖((Real.cos θ : ℂ) + Real.sin θ * I) - conj ((Real.cos θ : ℂ) + Real.sin θ * I)‖ ↔
      |Real.cos θ| = |Real.sin θ| := by
  have h₁ : ((Real.cos θ : ℂ) + Real.sin θ * I) + conj ((Real.cos θ : ℂ) + Real.sin θ * I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
    push_cast
    ring
  have h₂ : ((Real.cos θ : ℂ) + Real.sin θ * I) - conj ((Real.cos θ : ℂ) + Real.sin θ * I) =
      ((2 * Real.sin θ : ℝ) : ℂ) * I := by
    rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
    push_cast
    ring
  rw [h₁, h₂, norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  constructor <;> intro h <;> linarith

/-- π/2 < θ < π で |cos θ| = |sin θ| ならば，cos θ < 0 < sin θ より -cos θ = sin θ，すなわち
tan θ = -1 で，θ = 3π/4。 -/
theorem eq_three_pi_div_four {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / 2) π)
    (h : |Real.cos θ| = |Real.sin θ|) : θ = 3 * π / 4 := by
  have hcos : Real.cos θ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, pi_pos])
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, pi_pos]) hθ.2
  rw [abs_of_neg hcos, abs_of_pos hsin] at h
  have htan : Real.tan θ = -1 := by
    rw [Real.tan_eq_sin_div_cos, ← h, neg_div, div_self hcos.ne]
  -- tan は -π/2 < x < π/2 で単射で，tan(θ - π) = -1 = tan(-π/4)
  have h₁ : Real.tan (θ - π) = Real.tan (-(π / 4)) := by
    rw [Real.tan_periodic.sub_eq, htan, Real.tan_neg, Real.tan_pi_div_four]
  have := Real.injOn_tan ⟨by linarith [hθ.1], by linarith [hθ.2, pi_pos]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ h₁
  linarith

/-- cos(3π/4) = -1/√2，sin(3π/4) = 1/√2 なので cos(3π/4) + i sin(3π/4) = (-1 + i)/√2。 -/
theorem cos_add_sin_three_pi_div_four :
    (Real.cos (3 * π / 4) : ℂ) + Real.sin (3 * π / 4) * I = (-1 + I) / √2 := by
  have h : 3 * π / 4 = π - π / 4 := by ring
  have hs : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hs2 : (√2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rw [h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four,
    eq_div_iff hs]
  push_cast
  linear_combination (-1 / 2 + I / 2) * hs2

/-- (1) 別解（極形式）：C 上の点 α が |α + ᾱ| = |α - ᾱ| を満たし，偏角 θ が π/2 < θ < π を
満たすのは α = (-1 + i)/√2 のときに限る。 -/
theorem part1 (α : ℂ) :
    (α ∈ C ∧ ‖α + conj α‖ = ‖α - conj α‖ ∧ arg α ∈ Set.Ioo (π / 2) π) ↔
      α = (-1 + I) / √2 := by
  constructor
  · rintro ⟨hC, h, hθ⟩
    have hα := eq_cos_add_sin_mul_I hC
    rw [hα, norm_add_conj_eq_iff_abs_cos_eq_abs_sin] at h
    rw [hα, eq_three_pi_div_four hθ h, cos_add_sin_three_pi_div_four]
  · rintro rfl
    rw [← cos_add_sin_three_pi_div_four]
    have h3 : 3 * π / 4 = π - π / 4 := by ring
    refine ⟨?_, (norm_add_conj_eq_iff_abs_cos_eq_abs_sin _).2 ?_, ?_⟩
    · change ‖_‖ = 1
      rw [ofReal_cos, ofReal_sin]
      exact norm_cos_add_sin_mul_I _
    · rw [h3, Real.cos_pi_sub, Real.sin_pi_sub, abs_neg, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
    · rw [ofReal_cos, ofReal_sin,
        arg_cos_add_sin_mul_I ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
      constructor <;> linarith [pi_pos]

end Alt.Polar

end NyushiMath.Hokkaido.Y2026.Science.Problem03
