module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# 京都大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem03

open scoped InnerProductSpace

/-- f(x) = x² log x（問題文では x > 1/√e で定義）。 -/
noncomputable def f (x : ℝ) : ℝ := x ^ 2 * Real.log x

/-- g(x) = x² log x - 1/(1 + 2 log x)（問題文では x > 1/√e で定義）。 -/
noncomputable def g (x : ℝ) : ℝ := x ^ 2 * Real.log x - 1 / (1 + 2 * Real.log x)

/-- 直線 l_t：点 (t, g(t)) を通り，曲線 y = f(x) の点 (t, f(t)) における接線に垂直な直線。
ベクトル (X - t, Y - g(t)) が接線の方向ベクトル (1, f'(t)) と直交する点 (X, Y) 全体。 -/
noncomputable def l (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {X | ⟪X - !₂[t, g t], !₂[1, deriv f t]⟫_ℝ = 0}

/-- 内積を成分で書くと，点 (x, y) が l_t 上にある条件は (x - t)·1 + (y - g(t))·f'(t) = 0。 -/
theorem mem_l_iff_coord (t x y : ℝ) :
    !₂[x, y] ∈ l t ↔ (x - t) * 1 + (y - g t) * deriv f t = 0 := by
  rw [l, Set.mem_ofPred_eq, NyushiMath.vec_sub_fin_two, NyushiMath.vec_inner_fin_two]

/-- t > 0 のとき f'(t) = 2t log t + t。 -/
theorem deriv_f {t : ℝ} (ht : 0 < t) : deriv f t = 2 * t * Real.log t + t := by
  have h : HasDerivAt f (2 * t * Real.log t + t) t := by
    convert (hasDerivAt_pow 2 t).mul (Real.hasDerivAt_log ht.ne') using 1
    · funext x
      simp only [f, Pi.mul_apply]
    · norm_num
      field_simp
  exact h.deriv

/-- 1/√e = e^(-1/2)。 -/
theorem one_div_sqrt_exp_one : 1 / Real.sqrt (Real.exp 1) = Real.exp (-1 / 2) := by
  rw [← Real.exp_half, one_div, ← Real.exp_neg]
  norm_num

/-- t > 1/√e ならば log t > -1/2 なので 1 + 2 log t > 0。 -/
theorem one_add_two_mul_log_pos {t : ℝ} (ht : 1 / Real.sqrt (Real.exp 1) < t) :
    0 < 1 + 2 * Real.log t := by
  rw [one_div_sqrt_exp_one] at ht
  have := Real.log_lt_log (Real.exp_pos _) ht
  rw [Real.log_exp] at this
  linarith

/-- t > 1/√e のとき，l_t と x 軸の交点はただ1つで，その x 座標は p(t) = t³ log t (1 + 2 log t)。 -/
theorem mem_l_iff {t : ℝ} (ht : 1 / Real.sqrt (Real.exp 1) < t) (x : ℝ) :
    !₂[x, 0] ∈ l t ↔ x = t ^ 3 * Real.log t * (1 + 2 * Real.log t) := by
  have ht₀ : 0 < t := lt_trans (by positivity) ht
  have hL := one_add_two_mul_log_pos ht
  have key : (x - t) * 1 + (0 - g t) * deriv f t =
      x - t ^ 3 * Real.log t * (1 + 2 * Real.log t) := by
    have h : 1 / (1 + 2 * Real.log t) * (1 + 2 * Real.log t) = 1 := one_div_mul_cancel hL.ne'
    rw [deriv_f ht₀, g]
    linear_combination t * h
  rw [mem_l_iff_coord, key, sub_eq_zero]

/-- p'(t) = t² (6 log t + 1)(log t + 1)。 -/
theorem hasDerivAt_p {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ t ^ 3 * Real.log t * (1 + 2 * Real.log t))
      (t ^ 2 * (6 * Real.log t + 1) * (Real.log t + 1)) t := by
  have h := ((hasDerivAt_pow 3 t).mul (Real.hasDerivAt_log ht.ne')).mul
    ((hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_log ht.ne').const_mul 2))
  convert h using 1
  simp only [Pi.mul_apply, Pi.add_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- p(t) は t > 0 で連続。 -/
theorem continuousOn_p {s : Set ℝ} (hs : ∀ t ∈ s, 0 < t) :
    ContinuousOn (fun t ↦ t ^ 3 * Real.log t * (1 + 2 * Real.log t)) s :=
  fun t ht ↦ (hasDerivAt_p (hs t ht)).continuousAt.continuousWithinAt

/-- e^(-1/2) ≤ t ≤ e^(-1/6) では p'(t) ≤ 0 なので p(t) は減少する。 -/
theorem antitoneOn_p :
    AntitoneOn (fun t ↦ t ^ 3 * Real.log t * (1 + 2 * Real.log t))
      (Set.Icc (Real.exp (-1 / 2)) (Real.exp (-1 / 6))) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (continuousOn_p fun t ht ↦ (Real.exp_pos _).trans_le ht.1)
  · intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_p ((Real.exp_pos _).trans ht.1)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht₀ : 0 < t := (Real.exp_pos _).trans ht.1
    rw [(hasDerivAt_p ht₀).deriv]
    have h₁ := Real.log_lt_log (Real.exp_pos _) ht.1
    have h₂ := Real.log_lt_log ht₀ ht.2
    rw [Real.log_exp] at h₁ h₂
    have : 0 ≤ t ^ 2 * (Real.log t + 1) := mul_nonneg (sq_nonneg t) (by linarith)
    nlinarith

/-- e^(-1/6) ≤ t ≤ e では p'(t) ≥ 0 なので p(t) は増加する。 -/
theorem monotoneOn_p :
    MonotoneOn (fun t ↦ t ^ 3 * Real.log t * (1 + 2 * Real.log t))
      (Set.Icc (Real.exp (-1 / 6)) (Real.exp 1)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (continuousOn_p fun t ht ↦ (Real.exp_pos _).trans_le ht.1)
  · intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_p ((Real.exp_pos _).trans ht.1)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht₀ : 0 < t := (Real.exp_pos _).trans ht.1
    rw [(hasDerivAt_p ht₀).deriv]
    have h₁ := Real.log_lt_log (Real.exp_pos _) ht.1
    rw [Real.log_exp] at h₁
    have : 0 ≤ t ^ 2 * (Real.log t + 1) := mul_nonneg (sq_nonneg t) (by linarith)
    nlinarith

/-- p(1/√e) = p(e^(-1/2)) = 0。 -/
theorem p_exp_neg_half :
    Real.exp (-1 / 2) ^ 3 * Real.log (Real.exp (-1 / 2)) *
      (1 + 2 * Real.log (Real.exp (-1 / 2))) = 0 := by
  rw [Real.log_exp]
  ring

/-- p(e^(-1/6)) = -1/(9√e)。 -/
theorem p_exp_neg_one_sixth :
    Real.exp (-1 / 6) ^ 3 * Real.log (Real.exp (-1 / 6)) * (1 + 2 * Real.log (Real.exp (-1 / 6))) =
      -1 / (9 * Real.sqrt (Real.exp 1)) := by
  rw [Real.log_exp, ← Real.exp_half, ← Real.exp_natCast_mul,
    show ((3 : ℕ) : ℝ) * (-1 / 6) = -(1 / 2) by norm_num, Real.exp_neg]
  field_simp
  ring

/-- p(e) = 3e³。 -/
theorem p_exp_one :
    Real.exp 1 ^ 3 * Real.log (Real.exp 1) * (1 + 2 * Real.log (Real.exp 1)) =
      3 * Real.exp 1 ^ 3 := by
  rw [Real.log_exp]
  ring

/-- 1/√e < t ≤ e において p(t) ≥ -1/(9√e)（等号は t = e^(-1/6)）。 -/
theorem p_ge {t : ℝ} (ht : t ∈ Set.Ioc (1 / Real.sqrt (Real.exp 1)) (Real.exp 1)) :
    -1 / (9 * Real.sqrt (Real.exp 1)) ≤ t ^ 3 * Real.log t * (1 + 2 * Real.log t) := by
  rw [← p_exp_neg_one_sixth]
  rw [one_div_sqrt_exp_one] at ht
  have h₁ : Real.exp (-1 / 2) ≤ Real.exp (-1 / 6) := Real.exp_le_exp.2 (by norm_num)
  have h₂ : Real.exp (-1 / 6) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
  rcases le_total t (Real.exp (-1 / 6)) with h | h
  · exact antitoneOn_p ⟨ht.1.le, h⟩ ⟨h₁, le_rfl⟩ h
  · exact monotoneOn_p ⟨le_rfl, h₂⟩ ⟨h, ht.2⟩ h

/-- 1/√e < t ≤ e において p(t) ≤ 3e³（等号は t = e）。 -/
theorem p_le {t : ℝ} (ht : t ∈ Set.Ioc (1 / Real.sqrt (Real.exp 1)) (Real.exp 1)) :
    t ^ 3 * Real.log t * (1 + 2 * Real.log t) ≤ 3 * Real.exp 1 ^ 3 := by
  rw [one_div_sqrt_exp_one] at ht
  have h₁ : Real.exp (-1 / 2) ≤ Real.exp (-1 / 6) := Real.exp_le_exp.2 (by norm_num)
  have h₂ : Real.exp (-1 / 6) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
  rcases le_total t (Real.exp (-1 / 6)) with h | h
  · calc t ^ 3 * Real.log t * (1 + 2 * Real.log t)
        ≤ Real.exp (-1 / 2) ^ 3 * Real.log (Real.exp (-1 / 2)) *
            (1 + 2 * Real.log (Real.exp (-1 / 2))) :=
          antitoneOn_p ⟨le_rfl, h₁⟩ ⟨ht.1.le, h⟩ ht.1.le
      _ = 0 := p_exp_neg_half
      _ ≤ 3 * Real.exp 1 ^ 3 := by positivity
  · rw [← p_exp_one]
    exact monotoneOn_p ⟨h, ht.2⟩ ⟨h₂, le_rfl⟩ ht.2

/-- p(t) のとりうる値の範囲は -1/(9√e) ≤ p(t) ≤ 3e³。 -/
theorem main (p : ℝ) :
    (∃ t, t ∈ Set.Ioc (1 / Real.sqrt (Real.exp 1)) (Real.exp 1) ∧ !₂[p, 0] ∈ l t) ↔
      p ∈ Set.Icc (-1 / (9 * Real.sqrt (Real.exp 1))) (3 * Real.exp 1 ^ 3) := by
  constructor
  · rintro ⟨t, ht, hl⟩
    rw [(mem_l_iff ht.1 p).1 hl]
    exact ⟨p_ge ht, p_le ht⟩
  · intro hp
    have h₂ : Real.exp (-1 / 6) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    rw [← p_exp_neg_one_sixth, ← p_exp_one] at hp
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc h₂
      (continuousOn_p fun t ht ↦ (Real.exp_pos _).trans_le ht.1) hp
    have h₁ : 1 / Real.sqrt (Real.exp 1) < t := by
      rw [one_div_sqrt_exp_one]
      exact (Real.exp_lt_exp.2 (by norm_num)).trans_le ht.1
    exact ⟨t, ⟨h₁, ht.2⟩, (mem_l_iff h₁ _).2 rfl⟩

end NyushiMath.Kyoto.Y2025.Science.Problem03
