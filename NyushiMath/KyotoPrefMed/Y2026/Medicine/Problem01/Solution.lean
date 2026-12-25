module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween

/-!
# 京都府立医科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2026/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem01

open MeasureTheory Real

/-- 曲線 C₁: y = e^(ax)。 -/
def C₁ (a : ℝ) : Set (ℝ × ℝ) := {p | p.2 = exp (a * p.1)}

/-- 曲線 C₂: y = √x（x ≧ 0）。 -/
def C₂ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 = √p.1}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- 直線 ℓ は曲線 y = g(x) の x = t における接線：g は x = t で微分可能で，ℓ は点 (t, g(t)) を通り，
傾きが微分係数 g'(t) の直線。 -/
def IsTangentAt (ℓ : Set (ℝ × ℝ)) (g : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ m, HasDerivAt g m t ∧ ℓ = {X | X.2 = m * (X.1 - t) + g t}

/-- 設定：a は正の実数，P は C₁ と C₂ の共有点で，C₁ と C₂ は P において共通の接線 ℓ をもつ
（C₁ の接線は y 軸に平行でないので，ℓ は傾きをもつ接線だけを考えればよい）。 -/
def Setting (a : ℝ) (P : ℝ × ℝ) (ℓ : Set (ℝ × ℝ)) : Prop :=
  0 < a ∧ P ∈ C₁ a ∩ C₂ ∧ IsTangentAt ℓ (fun x ↦ exp (a * x)) P.1 ∧ IsTangentAt ℓ (fun x ↦ √x) P.1

/-- 曲線 C と直線 ℓ と y 軸で囲まれた部分：C，ℓ，y 軸のどの上にもない点のうち，これらを横切らずに
行ける範囲（C，ℓ，y 軸の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region (C ℓ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∪ ℓ ∪ yAxis ∧
    Bornology.IsBounded (connectedComponentIn (C ∪ ℓ ∪ yAxis)ᶜ p)}

/-- C₁ と ℓ と y 軸で囲まれた部分の面積 S₁。 -/
noncomputable def S₁ (a : ℝ) (ℓ : Set (ℝ × ℝ)) : ℝ := (volume (region (C₁ a) ℓ)).toReal

/-- C₂ と ℓ と y 軸で囲まれた部分の面積 S₂。 -/
noncomputable def S₂ (ℓ : Set (ℝ × ℝ)) : ℝ := (volume (region C₂ ℓ)).toReal

/-- C₁ と C₂ が P で共通の接線をもつ条件：P の x 座標を t とすると，t > 0 で，e^(at) = √t，
ae^(at) = 1/(2√t)。 -/
theorem tangent_conditions {a : ℝ} {P : ℝ × ℝ} {ℓ : Set (ℝ × ℝ)} (h : Setting a P ℓ) :
    0 < P.1 ∧ exp (a * P.1) = √P.1 ∧ a * exp (a * P.1) = 1 / (2 * √P.1) := by
  obtain ⟨-, ⟨h₁, -, h₂⟩, ⟨m₁, hm₁, hℓ₁⟩, ⟨m₂, hm₂, hℓ₂⟩⟩ := h
  have h₁' : P.2 = exp (a * P.1) := h₁
  have he : exp (a * P.1) = √P.1 := h₁'.symm.trans h₂
  have ht : 0 < P.1 := sqrt_pos.1 (he ▸ exp_pos _)
  refine ⟨ht, he, ?_⟩
  -- y₁' = ae^(ax)，y₂' = 1/(2√x)
  have e₁ : m₁ = a * exp (a * P.1) :=
    hm₁.unique (by simpa [mul_comm] using ((hasDerivAt_id P.1).const_mul a).exp)
  have e₂ : m₂ = 1 / (2 * √P.1) := hm₂.unique (hasDerivAt_sqrt ht.ne')
  -- 2つの接線が一致するので，x = t + 1 での y 座標も等しい
  have hX : (P.1 + 1, m₁ * (P.1 + 1 - P.1) + exp (a * P.1)) ∈ ℓ := by
    rw [hℓ₁]
    rfl
  rw [hℓ₂] at hX
  have hX' : m₁ * (P.1 + 1 - P.1) + exp (a * P.1) = m₂ * (P.1 + 1 - P.1) + √P.1 := hX
  rw [← e₁, ← e₂]
  linarith

/-- 共通の接線をもつならば，at = 1/2 より t = e，a = 1/(2e)，P(e, √e)。 -/
theorem eq_of_setting {a : ℝ} {P : ℝ × ℝ} {ℓ : Set (ℝ × ℝ)} (h : Setting a P ℓ) :
    a = 1 / (2 * exp 1) ∧ P = (exp 1, √(exp 1)) := by
  obtain ⟨ht, h₁, h₂⟩ := tangent_conditions h
  have hs : 0 < √P.1 := sqrt_pos.2 ht
  have hat : a * P.1 = 1 / 2 := by
    rw [h₁, eq_div_iff (by positivity)] at h₂
    nlinarith [sq_sqrt ht.le]
  have hP : P.1 = exp 1 := by
    rw [← sq_sqrt ht.le, ← h₁, hat, ← exp_natCast_mul]
    norm_num
  refine ⟨?_, Prod.ext hP ?_⟩
  · rw [hP] at hat
    rw [eq_div_iff (by positivity)]
    linarith
  · rw [← hP]
    exact h.2.1.2.2

/-- √e = e^(1/2)。 -/
theorem sqrt_exp_one : √(exp 1) = exp (1 / 2) := (exp_half 1).symm

/-- a = 1/(2e) のとき，C₁ と C₂ は点 (e, √e) で共通の接線 y = x/(2√e) + √e/2 をもつ。 -/
theorem setting_tangent : Setting (1 / (2 * exp 1)) (exp 1, √(exp 1))
    {X | X.2 = X.1 / (2 * √(exp 1)) + √(exp 1) / 2} := by
  have he := exp_pos 1
  have hs : 0 < √(exp 1) := sqrt_pos.2 he
  have hs2 : √(exp 1) ^ 2 = exp 1 := sq_sqrt he.le
  have hat : 1 / (2 * exp 1) * exp 1 = 1 / 2 := by field_simp
  have hline : {X : ℝ × ℝ | X.2 = X.1 / (2 * √(exp 1)) + √(exp 1) / 2} =
      {X | X.2 = 1 / (2 * √(exp 1)) * (X.1 - exp 1) + √(exp 1)} := by
    ext X
    have : X.1 / (2 * √(exp 1)) + √(exp 1) / 2 =
        1 / (2 * √(exp 1)) * (X.1 - exp 1) + √(exp 1) := by
      field_simp
      linarith
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, this]
  have hC₁ : √(exp 1) = exp (1 / (2 * exp 1) * exp 1) := by rw [hat, sqrt_exp_one]
  refine ⟨by positivity, ⟨hC₁, he.le, rfl⟩, ⟨1 / (2 * √(exp 1)), ?_, ?_⟩,
    ⟨1 / (2 * √(exp 1)), hasDerivAt_sqrt he.ne', hline⟩⟩
  · refine ((hasDerivAt_id (exp 1)).const_mul (1 / (2 * exp 1))).exp.congr_deriv ?_
    change exp (1 / (2 * exp 1) * exp 1) * (1 / (2 * exp 1) * 1) = _
    rw [← hC₁]
    field_simp
    exact hs2
  · dsimp only
    rw [← hC₁]
    exact hline

/-- (1) a = 1/(2e)，P の座標は (e, √e)。 -/
theorem part1 (a : ℝ) (P : ℝ × ℝ) :
    (∃ ℓ, Setting a P ℓ) ↔ a = 1 / (2 * exp 1) ∧ P = (exp 1, √(exp 1)) := by
  constructor
  · rintro ⟨ℓ, h⟩
    exact eq_of_setting h
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, setting_tangent⟩

/-- 共通の接線 ℓ の方程式は y = x/(2√e) + √e/2。 -/
theorem line_eq {a : ℝ} {P : ℝ × ℝ} {ℓ : Set (ℝ × ℝ)} (h : Setting a P ℓ) :
    ℓ = {X | X.2 = X.1 / (2 * √(exp 1)) + √(exp 1) / 2} := by
  obtain ⟨rfl, rfl⟩ := eq_of_setting h
  obtain ⟨m, hm, hℓ⟩ := h.2.2.2
  obtain ⟨m', hm', hℓ'⟩ := setting_tangent.2.2.2
  rw [hℓ, hℓ', hm.unique hm']

/-- C₁ は接点以外で ℓ の上側にある：x ≠ e ならば x/(2√e) + √e/2 < e^(x/(2e))。 -/
theorem line_lt_exp {x : ℝ} (hx : x ≠ exp 1) :
    x / (2 * √(exp 1)) + √(exp 1) / 2 < exp (1 / (2 * exp 1) * x) := by
  have he := exp_pos 1
  have hs : 0 < √(exp 1) := sqrt_pos.2 he
  have hs2 : √(exp 1) ^ 2 = exp 1 := sq_sqrt he.le
  have hne : 1 / (2 * exp 1) * x - 1 / 2 ≠ 0 := fun h ↦ hx (by
    field_simp at h
    linarith)
  -- e^u > u + 1（u ≠ 0）で u = x/(2e) - 1/2 とし，√e をかける
  have h := mul_lt_mul_of_pos_left (add_one_lt_exp hne) hs
  have h₁ : √(exp 1) * exp (1 / (2 * exp 1) * x - 1 / 2) = exp (1 / (2 * exp 1) * x) := by
    rw [sqrt_exp_one, ← exp_add, add_sub_cancel]
  have h₂ : √(exp 1) * (1 / (2 * exp 1) * x - 1 / 2 + 1) =
      x / (2 * √(exp 1)) + √(exp 1) / 2 := by
    field_simp
    rw [hs2]
    ring
  rwa [h₁, h₂] at h

/-- C₁ は ℓ の下側に出ない：x/(2√e) + √e/2 ≦ e^(x/(2e))（等号は x = e のとき）。 -/
theorem line_le_exp (x : ℝ) :
    x / (2 * √(exp 1)) + √(exp 1) / 2 ≤ exp (1 / (2 * exp 1) * x) := by
  rcases eq_or_ne x (exp 1) with rfl | hx
  · have h : √(exp 1) = exp (1 / (2 * exp 1) * exp 1) := setting_tangent.2.1.1
    have he := exp_pos 1
    have hs : 0 < √(exp 1) := sqrt_pos.2 he
    rw [← h]
    apply le_of_eq
    field_simp
    linarith [sq_sqrt he.le]
  · exact (line_lt_exp hx).le

/-- ℓ と C₂ の y 座標の差は (√x - √e)²/(2√e)（x ≧ 0）。 -/
theorem line_sub_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x / (2 * √(exp 1)) + √(exp 1) / 2 - √x = (√x - √(exp 1)) ^ 2 / (2 * √(exp 1)) := by
  have hs : 0 < √(exp 1) := sqrt_pos.2 (exp_pos 1)
  field_simp
  linarith [sq_sqrt hx]

/-- C₂ は ℓ の上側に出ない：x ≧ 0 ならば √x ≦ x/(2√e) + √e/2。 -/
theorem sqrt_le_line {x : ℝ} (hx : 0 ≤ x) : √x ≤ x / (2 * √(exp 1)) + √(exp 1) / 2 := by
  have h : 0 ≤ (√x - √(exp 1)) ^ 2 / (2 * √(exp 1)) := by positivity
  linarith [line_sub_sqrt hx]

/-- C₂ は接点以外で ℓ の下側にある：x ≧ 0，x ≠ e ならば √x < x/(2√e) + √e/2。 -/
theorem sqrt_lt_line {x : ℝ} (hx : 0 ≤ x) (hxe : x ≠ exp 1) :
    √x < x / (2 * √(exp 1)) + √(exp 1) / 2 := by
  have hs : 0 < √(exp 1) := sqrt_pos.2 (exp_pos 1)
  have hne : √x - √(exp 1) ≠ 0 := fun h ↦
    hxe ((sqrt_inj hx (exp_pos 1).le).1 (sub_eq_zero.1 h))
  have h : 0 < (√x - √(exp 1)) ^ 2 / (2 * √(exp 1)) := by positivity
  linarith [line_sub_sqrt hx]

/-- C₁ と ℓ と y 軸で囲まれた部分は，0 ≦ x ≦ e で ℓ の上側，C₁ の下側の部分。 -/
theorem region_C₁ : region (C₁ (1 / (2 * exp 1)))
    {X | X.2 = X.1 / (2 * √(exp 1)) + √(exp 1) / 2} =
    {p | p.1 ∈ Set.Icc 0 (exp 1) ∧ p.2 ∈ Set.Icc (p.1 / (2 * √(exp 1)) + √(exp 1) / 2)
      (exp (1 / (2 * exp 1) * p.1))} := by
  have he := exp_pos 1
  refine NyushiMath.closure_enclosed_eq_between_of_graphs_lines
    (u := fun x ↦ x / (2 * √(exp 1)) + √(exp 1) / 2) (v := fun x ↦ exp (1 / (2 * exp 1) * x))
    (by fun_prop) (by fun_prop) he (fun x hx ↦ line_lt_exp hx.2.ne) ?_
    (fun _ _ ↦ .inl (.inr rfl)) (fun _ _ ↦ .inl (.inl rfl)) ?_ ?_
  · rintro q ((h | h) | h) hx
    exacts [.inr h, .inl h, absurd h hx.1.ne']
  · -- x = 0 は y 軸，x = e では C₁ と ℓ が接する
    rintro q (h | h) hy
    · exact .inr h
    · refine .inl (.inr (le_antisymm (hy.2.trans_eq ?_) hy.1))
      have h₁ : √(exp 1) = exp (1 / (2 * exp 1) * exp 1) := setting_tangent.2.1.1
      have h₂ := line_sub_sqrt he.le
      rw [sub_self, zero_pow two_ne_zero, zero_div] at h₂
      rw [h, ← h₁]
      linarith
  · intro p hp hx
    have h₁ : p.2 ≠ exp (1 / (2 * exp 1) * p.1) := fun h ↦ hp (Or.inl (Or.inl h))
    have h₂ : p.2 ≠ p.1 / (2 * √(exp 1)) + √(exp 1) / 2 := fun h ↦ hp (Or.inl (Or.inr h))
    have h₃ : p.1 ≠ 0 := fun h ↦ hp (Or.inr h)
    have hle := line_le_exp p.1
    rcases h₂.lt_or_gt with h₂ | h₂
    · -- ℓ より下：下へ遠くへ行ける
      refine NyushiMath.not_isBounded_connectedComponentIn_of_below ?_
      rintro q ((h | h) | h) hq
      · have h' : q.2 = exp (1 / (2 * exp 1) * q.1) := h
        rw [h', hq]
        exact h₂.trans_le hle
      · have h' : q.2 = q.1 / (2 * √(exp 1)) + √(exp 1) / 2 := h
        rwa [h', hq]
      · exact absurd (hq.symm.trans h) h₃
    rcases h₁.lt_or_gt with h₁ | h₁
    swap
    · -- C₁ より上：上へ遠くへ行ける
      refine NyushiMath.not_isBounded_connectedComponentIn_of_above ?_
      rintro q ((h | h) | h) hq
      · have h' : q.2 = exp (1 / (2 * exp 1) * q.1) := h
        rwa [h', hq]
      · have h' : q.2 = q.1 / (2 * √(exp 1)) + √(exp 1) / 2 := h
        rwa [h', hq]
      · exact absurd (hq.symm.trans h) h₃
    -- ℓ と C₁ の間で x < 0 なら左へ，x > e なら右へ，2つの間を通って遠くへ行ける
    have hS : ∀ q ∈ C₁ (1 / (2 * exp 1)) ∪ {X | X.2 = X.1 / (2 * √(exp 1)) + √(exp 1) / 2} ∪ yAxis,
        q.1 ≠ 0 → ¬ (q.1 / (2 * √(exp 1)) + √(exp 1) / 2 < q.2 ∧
          q.2 < exp (1 / (2 * exp 1) * q.1)) := by
      rintro q ((h | h) | h) h₀ ⟨h₄, h₅⟩
      exacts [h₅.ne h, h₄.ne' h, h₀ h]
    rcases h₃.lt_or_gt with h₃ | h₃
    · exact NyushiMath.not_isBounded_connectedComponentIn_of_between_left
        (u := fun x ↦ x / (2 * √(exp 1)) + √(exp 1) / 2) (v := fun x ↦ exp (1 / (2 * exp 1) * x))
        (by fun_prop) (by fun_prop) (fun x hx' ↦ line_lt_exp (by linarith)) h₂ h₁
        fun q hq hqx ↦ hS q hq (hqx.trans_lt h₃).ne
    · have h₄ : exp 1 ≤ p.1 := not_lt.1 fun h ↦ hx ⟨h₃, h⟩
      have h₅ : p.1 ≠ exp 1 := fun h ↦ by
        have h₆ : √(exp 1) = exp (1 / (2 * exp 1) * exp 1) := setting_tangent.2.1.1
        have h₇ := line_sub_sqrt he.le
        rw [sub_self, zero_pow two_ne_zero, zero_div] at h₇
        rw [h] at h₁ h₂
        linarith
      exact NyushiMath.not_isBounded_connectedComponentIn_of_between_right
        (u := fun x ↦ x / (2 * √(exp 1)) + √(exp 1) / 2) (v := fun x ↦ exp (1 / (2 * exp 1) * x))
        (by fun_prop) (by fun_prop)
        (fun x hx' ↦ line_lt_exp ((h₄.lt_of_ne' h₅).trans_le hx').ne') h₂ h₁
        fun q hq hqx ↦ hS q hq (h₃.trans_le hqx).ne'

/-- C₂ と ℓ と y 軸で囲まれた部分は，0 ≦ x ≦ e で C₂ の上側，ℓ の下側の部分。 -/
theorem region_C₂ : region C₂ {X | X.2 = X.1 / (2 * √(exp 1)) + √(exp 1) / 2} =
    {p | p.1 ∈ Set.Icc 0 (exp 1) ∧
      p.2 ∈ Set.Icc (√p.1) (p.1 / (2 * √(exp 1)) + √(exp 1) / 2)} := by
  have he := exp_pos 1
  refine NyushiMath.closure_enclosed_eq_between_of_graphs_lines
    (u := fun x ↦ √x) (v := fun x ↦ x / (2 * √(exp 1)) + √(exp 1) / 2)
    (by fun_prop) (by fun_prop) he (fun x hx ↦ sqrt_lt_line hx.1.le hx.2.ne) ?_
    (fun x hx ↦ .inl (.inl ⟨hx.1.le, rfl⟩)) (fun _ _ ↦ .inl (.inr rfl)) ?_ ?_
  · rintro q ((h | h) | h) hx
    exacts [.inl h.2, .inr h, absurd h hx.1.ne']
  · -- x = 0 は y 軸，x = e では C₂ と ℓ が接する
    rintro q (h | h) hy
    · exact .inr h
    · refine .inl (.inr (le_antisymm hy.2 (Eq.trans_le ?_ hy.1)))
      have h₁ := line_sub_sqrt he.le
      rw [sub_self, zero_pow two_ne_zero, zero_div] at h₁
      rw [h]
      linarith
  · intro p hp hxI
    have h₂ : p.2 ≠ p.1 / (2 * √(exp 1)) + √(exp 1) / 2 := fun h ↦ hp (Or.inl (Or.inr h))
    have h₃ : p.1 ≠ 0 := fun h ↦ hp (Or.inr h)
    rcases h₂.lt_or_gt with h₂ | h₂
    swap
    · -- ℓ より上：上へ遠くへ行ける
      refine NyushiMath.not_isBounded_connectedComponentIn_of_above ?_
      rintro q ((h | h) | h) hq
      · rw [h.2, hq]
        exact (sqrt_le_line (hq ▸ h.1)).trans_lt h₂
      · have h' : q.2 = q.1 / (2 * √(exp 1)) + √(exp 1) / 2 := h
        rwa [h', hq]
      · exact absurd (hq.symm.trans h) h₃
    by_cases h₁ : 0 ≤ p.1 ∧ √p.1 ≤ p.2
    swap
    · -- C₂ より下，または x < 0 で ℓ より下：下へ遠くへ行ける
      refine NyushiMath.not_isBounded_connectedComponentIn_of_below ?_
      rintro q ((h | h) | h) hq
      · rw [h.2, hq]
        exact lt_of_not_ge fun h' ↦ h₁ ⟨hq ▸ h.1, h'⟩
      · have h' : q.2 = q.1 / (2 * √(exp 1)) + √(exp 1) / 2 := h
        rwa [h', hq]
      · exact absurd (hq.symm.trans h) h₃
    obtain ⟨hx, h₁⟩ := h₁
    have h₁ := h₁.lt_of_ne' fun h ↦ hp (Or.inl (Or.inl ⟨hx, h⟩))
    have h₄ : exp 1 ≤ p.1 := not_lt.1 fun h ↦ hxI ⟨hx.lt_of_ne' h₃, h⟩
    have h₅ : p.1 ≠ exp 1 := fun h ↦ by
      have h₆ := line_sub_sqrt he.le
      rw [sub_self, zero_pow two_ne_zero, zero_div] at h₆
      rw [h] at h₁ h₂
      linarith
    -- C₂ と ℓ の間で x > e：2つの間を通って右へ遠くへ行ける
    refine NyushiMath.not_isBounded_connectedComponentIn_of_between_right (by fun_prop)
      (by fun_prop) (fun x hx' ↦ sqrt_lt_line (hx.trans hx')
        ((h₄.lt_of_ne' h₅).trans_le hx').ne') h₁ h₂ ?_
    rintro q ((h | h) | h) hqx ⟨h₆, h₇⟩
    exacts [h₆.ne' h.2, h₇.ne h, (he.trans_le (h₄.trans hqx)).ne' h]

/-- ∫₀^e (x/(2√e) + √e/2) dx = (3/4)e√e。 -/
theorem integral_line :
    ∫ x in (0 : ℝ)..exp 1, (x / (2 * √(exp 1)) + √(exp 1) / 2) = 3 / 4 * exp 1 * √(exp 1) := by
  have he := exp_pos 1
  have hs : 0 < √(exp 1) := sqrt_pos.2 he
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  linear_combination (-4 * exp 1) * sq_sqrt he.le

/-- S₁ の計算：∫₀^e {e^(x/(2e)) - (x/(2√e) + √e/2)} dx = (5/4)e√e - 2e。 -/
theorem integral_exp_sub_line :
    ∫ x in (0 : ℝ)..exp 1, (exp (1 / (2 * exp 1) * x) - (x / (2 * √(exp 1)) + √(exp 1) / 2)) =
      5 / 4 * exp 1 * √(exp 1) - 2 * exp 1 := by
  have he := exp_pos 1
  have ha : 1 / (2 * exp 1) ≠ 0 := by positivity
  have hat : 1 / (2 * exp 1) * exp 1 = 1 / 2 := by field_simp
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_line,
    intervalIntegral.integral_comp_mul_left exp ha, integral_exp, hat, ← sqrt_exp_one, mul_zero,
    exp_zero, smul_eq_mul, one_div, inv_inv]
  ring

/-- S₂ の計算：∫₀^e {(x/(2√e) + √e/2) - √x} dx = (1/12)e√e。 -/
theorem integral_line_sub_sqrt :
    ∫ x in (0 : ℝ)..exp 1, (x / (2 * √(exp 1)) + √(exp 1) / 2 - √x) =
      1 / 12 * exp 1 * √(exp 1) := by
  have he := exp_pos 1
  have h : ∫ x in (0 : ℝ)..exp 1, √x = 2 / 3 * exp 1 * √(exp 1) := by
    rw [NyushiMath.integral_sqrt le_rfl he.le]
    ring
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_line, h]
  ring

/-- (2) S₁ = (5/4)e√e - 2e，S₂ = (1/12)e√e。 -/
theorem part2 {a : ℝ} {P : ℝ × ℝ} {ℓ : Set (ℝ × ℝ)} (h : Setting a P ℓ) :
    S₁ a ℓ = 5 / 4 * exp 1 * √(exp 1) - 2 * exp 1 ∧ S₂ ℓ = 1 / 12 * exp 1 * √(exp 1) := by
  obtain rfl := line_eq h
  obtain ⟨rfl, -⟩ := eq_of_setting h
  have he := exp_pos 1
  constructor
  · rw [S₁, region_C₁, ← integral_exp_sub_line]
    exact NyushiMath.area_between he.le (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop)) fun x _ ↦ line_le_exp x
  · rw [S₂, region_C₂, ← integral_line_sub_sqrt]
    exact NyushiMath.area_between he.le (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop)) fun x hx ↦ sqrt_le_line hx.1

/-- (3) S₁ < S₂。 -/
theorem part3 {a : ℝ} {P : ℝ × ℝ} {ℓ : Set (ℝ × ℝ)} (h : Setting a P ℓ) : S₁ a ℓ < S₂ ℓ := by
  obtain ⟨h₁, h₂⟩ := part2 h
  have he := exp_pos 1
  -- (7√e)² = 49e < 49 × 2.8 = 137.2 < 12²
  have h₃ : 7 * √(exp 1) < 12 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [mul_pow, sq_sqrt he.le]
    linarith [exp_one_lt_d9]
  -- S₁ - S₂ = (e/6)(7√e - 12) < 0
  have h₄ := mul_neg_of_pos_of_neg (div_pos he (by norm_num : (0 : ℝ) < 6)) (sub_neg.2 h₃)
  rw [h₁, h₂]
  linarith

end NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem01
