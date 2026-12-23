module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# 滋賀医科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2025/Medicine/Problem03/README.md)

実数の組 (a, b) を `ℝ × ℝ` の点 (a, b) と同一視して図示する。
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2025.Medicine.Problem03

open Affine

/-- xy 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C の式：f(x) = ax³ + bx。 -/
def f (a b x : ℝ) : ℝ := a * x ^ 3 + b * x

/-- 曲線 C 上の点 (t, f(t)) における C の接線：その点を通り，方向ベクトルが (1, f'(t)) の直線。 -/
noncomputable def tangent (a b t : ℝ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' !₂[t, f a b t] (ℝ ∙ !₂[1, deriv (f a b) t])

/-- 直線 ℓ が C の接線である：ℓ は C 上のある点における C の接線。 -/
def IsTangent (a b : ℝ) (ℓ : AffineSubspace ℝ Plane) : Prop := ∃ t, ℓ = tangent a b t

/-- △PQR が正三角形：3辺の長さが等しく，三角形なので辺の長さは正（このとき3点は相異なり，
同一直線上にない）。 -/
def IsEquilateral (P Q R : Plane) : Prop :=
  0 < dist P Q ∧ dist P Q = dist Q R ∧ dist Q R = dist R P

/-- 3本の直線 ℓ₁，ℓ₂，ℓ₃ が正三角形を囲む（問題文の定義）：ある正三角形 PQR の各辺を延長してできる
3直線 PQ，QR，RP になっている。 -/
def EncloseEquilateral (ℓ₁ ℓ₂ ℓ₃ : AffineSubspace ℝ Plane) : Prop :=
  ∃ P Q R, IsEquilateral P Q R ∧ ℓ₁ = line[ℝ, P, Q] ∧ ℓ₂ = line[ℝ, Q, R] ∧ ℓ₃ = line[ℝ, R, P]

/-- (2) の対象：ある2本の C の接線が垂直になるような (a, b) の範囲（a ≠ 0）。 -/
def perpRegion : Set (ℝ × ℝ) :=
  {(a, b) : ℝ × ℝ | a ≠ 0 ∧ ∃ ℓ₁ ℓ₂, IsTangent a b ℓ₁ ∧ IsTangent a b ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
    ℓ₁.direction ⟂ ℓ₂.direction}

/-- (3) の対象：ある3本の C の接線が正三角形を囲むような (a, b) の範囲（a ≠ 0）。 -/
def equilateralRegion : Set (ℝ × ℝ) :=
  {(a, b) : ℝ × ℝ | a ≠ 0 ∧ ∃ ℓ₁ ℓ₂ ℓ₃, IsTangent a b ℓ₁ ∧ IsTangent a b ℓ₂ ∧
    IsTangent a b ℓ₃ ∧ EncloseEquilateral ℓ₁ ℓ₂ ℓ₃}

/-- C の接線の傾き：f'(t) = 3at² + b。 -/
theorem deriv_f (a b t : ℝ) : deriv (f a b) t = 3 * a * t ^ 2 + b := by
  have h : HasDerivAt (f a b) (a * (3 * t ^ 2) + b * 1) t := by
    exact_mod_cast ((hasDerivAt_pow 3 t).const_mul a).add ((hasDerivAt_id t).const_mul b)
  rw [h.deriv]
  ring

/-- x 座標が t の点における C の接線の方程式：y = (3at² + b)x - 2at³。 -/
theorem mem_tangent_iff (a b t : ℝ) (X : Plane) :
    X ∈ tangent a b t ↔ X 1 = (3 * a * t ^ 2 + b) * X 0 + -2 * a * t ^ 3 := by
  rw [tangent, AffineSubspace.mem_mk', Submodule.mem_span_singleton, deriv_f]
  constructor
  · rintro ⟨s, hs⟩
    have h0 : s = X 0 - t := by simpa using congrArg (fun Y : Plane ↦ Y 0) hs
    have h1 : s * (3 * a * t ^ 2 + b) = X 1 - (a * t ^ 3 + b * t) := by
      simpa [f] using congrArg (fun Y : Plane ↦ Y 1) hs
    rw [h0] at h1
    linear_combination -h1
  · intro h
    refine ⟨X 0 - t, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [f, h]
      ring

/-- C の接線の方向ベクトルは (1, 3at² + b)。 -/
theorem tangent_direction (a b t : ℝ) :
    (tangent a b t).direction = ℝ ∙ !₂[1, 3 * a * t ^ 2 + b] := by
  rw [tangent, AffineSubspace.direction_mk', deriv_f]

/-- 3at² + b は，(m - b)/a ≧ 0 である値 m をとる（a > 0 なら b 以上，a < 0 なら b 以下のすべての
実数値をとる）。 -/
theorem exists_slope_eq {a b m : ℝ} (ha : a ≠ 0) (h : 0 ≤ (m - b) / a) :
    ∃ t, 3 * a * t ^ 2 + b = m := by
  refine ⟨√((m - b) / a / 3), ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- (1) C の接線のうち，原点を通るものは 1 本。 -/
theorem part1 {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    {ℓ | IsTangent a b ℓ ∧ !₂[0, 0] ∈ ℓ}.encard = 1 := by
  rw [Set.encard_eq_one]
  refine ⟨tangent a b 0, ?_⟩
  ext ℓ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    rw [mem_tangent_iff] at h
    have h' : a * t ^ 3 = 0 := by
      simp at h
      simpa using h
    rw [eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h').resolve_left ha)]
  · rintro rfl
    exact ⟨⟨0, rfl⟩, by rw [mem_tangent_iff]; simp⟩

/-- 傾き 3ap² + b，3aq² + b の2本の接線が垂直 ⟺ (3ap² + b)(3aq² + b) = -1。 -/
theorem perp_iff (a b p q : ℝ) :
    (tangent a b p).direction ⟂ (tangent a b q).direction ↔
      (3 * a * p ^ 2 + b) * (3 * a * q ^ 2 + b) = -1 := by
  rw [tangent_direction, tangent_direction, Submodule.isOrtho_span]
  simp only [Set.mem_singleton_iff, forall_eq, NyushiMath.vec_inner_fin_two]
  constructor <;> intro h <;> linarith

/-- (2) ある2本の C の接線が垂直になるような (a, b) の範囲は，ab 平面の第2象限 a < 0，b > 0 と
第4象限 a > 0，b < 0（両座標軸は含まない）。 -/
theorem part2 : perpRegion = {(a, b) | (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)} := by
  ext ⟨a, b⟩
  simp only [perpRegion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, _, _, ⟨p, rfl⟩, ⟨q, rfl⟩, -, h⟩
    rw [perp_iff] at h
    rcases lt_or_gt_of_ne ha with ha | ha
    · refine Or.inl ⟨ha, ?_⟩
      by_contra! hb
      have hp : 3 * a * p ^ 2 + b ≤ 0 := by nlinarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg p)]
      have hq : 3 * a * q ^ 2 + b ≤ 0 := by nlinarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg q)]
      linarith [mul_nonneg_of_nonpos_of_nonpos hp hq]
    · refine Or.inr ⟨ha, ?_⟩
      by_contra! hb
      have hp : 0 ≤ 3 * a * p ^ 2 + b := by positivity
      have hq : 0 ≤ 3 * a * q ^ 2 + b := by positivity
      linarith [mul_nonneg hp hq]
  · intro h
    have ha : a ≠ 0 := by rcases h with h | h <;> [exact h.1.ne; exact h.1.ne']
    have hb : b ≠ 0 := by rcases h with h | h <;> [exact h.2.ne'; exact h.2.ne]
    -- 傾きを b/2 と -2/b にとる
    obtain ⟨p, hp⟩ : ∃ p, 3 * a * p ^ 2 + b = b / 2 := by
      refine exists_slope_eq ha ?_
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact div_nonneg_of_nonpos (by linarith) ha.le
      · exact div_nonneg (by linarith) ha.le
    obtain ⟨q, hq⟩ : ∃ q, 3 * a * q ^ 2 + b = -2 / b := by
      refine exists_slope_eq ha ?_
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hb
        exact div_nonneg_of_nonpos (by linarith) ha.le
      · have := div_pos_of_neg_of_neg (by norm_num : (-2 : ℝ) < 0) hb
        exact div_nonneg (by linarith) ha.le
    have hperp : (tangent a b p).direction ⟂ (tangent a b q).direction := by
      rw [perp_iff, hp, hq]
      field_simp
    refine ⟨ha, _, _, ⟨p, rfl⟩, ⟨q, rfl⟩, fun heq ↦ ?_, hperp⟩
    -- 2本が一致すると傾きの積は0以上になり，-1 にならない
    rw [heq, perp_iff] at hperp
    nlinarith [mul_self_nonneg (3 * a * q ^ 2 + b)]

/-- 3点 P，Q，R が正三角形をなし，直線 PQ，QR，RP の傾きが m₁，m₂，m₃ のとき，3直線は順に同じ向きに
60° ずつ回っている。すなわち，k = √3 または k = -√3 として
m₂ - m₁ = k(1 + m₁m₂)，m₃ - m₂ = k(1 + m₂m₃)，m₁ - m₃ = k(1 + m₃m₁)（tan の加法定理の形）。 -/
theorem slopes_of_isEquilateral {P Q R : Plane} {m₁ m₂ m₃ c₁ c₂ c₃ : ℝ} (h : IsEquilateral P Q R)
    (hP₁ : P 1 = m₁ * P 0 + c₁) (hQ₁ : Q 1 = m₁ * Q 0 + c₁)
    (hQ₂ : Q 1 = m₂ * Q 0 + c₂) (hR₂ : R 1 = m₂ * R 0 + c₂)
    (hR₃ : R 1 = m₃ * R 0 + c₃) (hP₃ : P 1 = m₃ * P 0 + c₃) :
    ∃ k, (k = √3 ∨ k = -√3) ∧ m₂ - m₁ = k * (1 + m₁ * m₂) ∧ m₃ - m₂ = k * (1 + m₂ * m₃) ∧
      m₁ - m₃ = k * (1 + m₃ * m₁) := by
  obtain ⟨hpos, h12, h23⟩ := h
  -- 辺 PQ，QR，RP の x 成分を s₁，s₂，s₃ とおく
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = Q 0 - P 0 := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s, s = R 0 - Q 0 := ⟨_, rfl⟩
  obtain ⟨s₃, hs₃⟩ : ∃ s, s = P 0 - R 0 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = dist P Q ^ 2 := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ pow_pos hpos 2
  have hx : s₁ + s₂ + s₃ = 0 := by rw [hs₁, hs₂, hs₃]; ring
  have hy : s₁ * m₁ + s₂ * m₂ + s₃ * m₃ = 0 := by
    rw [hs₁, hs₂, hs₃]
    linear_combination hP₁ - hQ₁ + hQ₂ - hR₂ + hR₃ - hP₃
  have h₁ : s₁ ^ 2 * (1 + m₁ ^ 2) = L := by
    rw [hL, NyushiMath.dist_sq_eq_fin_two, hP₁, hQ₁, hs₁]; ring
  have h₂ : s₂ ^ 2 * (1 + m₂ ^ 2) = L := by
    rw [hL, h12, NyushiMath.dist_sq_eq_fin_two, hQ₂, hR₂, hs₂]; ring
  have h₃ : s₃ ^ 2 * (1 + m₃ ^ 2) = L := by
    rw [hL, h12, h23, NyushiMath.dist_sq_eq_fin_two, hR₃, hP₃, hs₃]; ring
  have hs₁0 : s₁ ≠ 0 := by rintro rfl; simp at h₁; linarith
  have hs₂0 : s₂ ≠ 0 := by rintro rfl; simp at h₂; linarith
  have hs₃0 : s₃ ≠ 0 := by rintro rfl; simp at h₃; linarith
  have e₃ : s₃ = -(s₁ + s₂) := by linarith
  have e₃' : s₃ * m₃ = -(s₁ * m₁ + s₂ * m₂) := by linarith
  -- 内積は，どの2辺についても -L/2
  have d₁₂ : s₁ * s₂ * (1 + m₁ * m₂) = -L / 2 := by
    have : s₃ ^ 2 + (s₃ * m₃) ^ 2 = L := by rw [← h₃]; ring
    rw [e₃', e₃] at this
    linear_combination this / 2 - h₁ / 2 - h₂ / 2
  have d₂₃ : s₂ * s₃ * (1 + m₂ * m₃) = -L / 2 := by
    linear_combination s₂ * e₃ + s₂ * m₂ * e₃' - d₁₂ - h₂
  have d₃₁ : s₃ * s₁ * (1 + m₃ * m₁) = -L / 2 := by
    linear_combination s₁ * e₃ + s₁ * m₁ * e₃' - d₁₂ - h₁
  -- (m₂ - m₁)² = 3(1 + m₁m₂)²
  have hsq : (m₂ - m₁) ^ 2 = (√3 * (1 + m₁ * m₂)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    refine mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hs₁0 hs₂0)) ?_
    linear_combination s₂ ^ 2 * (1 + m₂ ^ 2) * h₁ + L * h₂ -
      4 * (s₁ * s₂ * (1 + m₁ * m₂) - L / 2) * d₁₂
  obtain ⟨k, hk, hk₁⟩ : ∃ k, (k = √3 ∨ k = -√3) ∧ m₂ - m₁ = k * (1 + m₁ * m₂) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, by rw [h]; ring⟩
  refine ⟨k, hk, hk₁, ?_, ?_⟩
  · refine mul_left_cancel₀ (mul_ne_zero hs₂0 hs₃0) ?_
    linear_combination s₂ * e₃' - s₂ * m₂ * e₃ + s₁ * s₂ * hk₁ + k * (d₁₂ - d₂₃)
  · refine mul_left_cancel₀ (mul_ne_zero hs₃0 hs₁0) ?_
    linear_combination s₁ * m₁ * e₃ - s₁ * e₃' + s₁ * s₂ * hk₁ + k * (d₁₂ - d₃₁)

/-- 3つの傾き m₁ = tan θ，m₂ = tan(θ + 60°)，m₃ = tan(θ - 60°) のうち，少なくとも1つは -√3/3 より
小さい。 -/
theorem exists_slope_lt {m₁ m₂ m₃ : ℝ} (h₂ : m₂ * (1 - √3 * m₁) = m₁ + √3)
    (h₃ : m₃ * (1 + √3 * m₁) = m₁ - √3) :
    m₁ < -(√3 / 3) ∨ m₂ < -(√3 / 3) ∨ m₃ < -(√3 / 3) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  by_contra! ⟨H₁, H₂, H₃⟩
  have hd : 0 ≤ 1 + √3 * m₁ := by nlinarith
  -- m₃ ≧ -√3/3 から m₁ ≧ √3/3
  have hm : √3 / 3 ≤ m₁ := by nlinarith [mul_le_mul_of_nonneg_right H₃ hd]
  -- このとき m₂ < -√3/3 となって矛盾
  have hd' : 0 ≤ √3 * m₁ - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right H₂ hd']

/-- 正三角形を囲む3直線の傾きのうち，少なくとも1つは -√3/3 より小さく，少なくとも1つは √3/3 より
大きい。 -/
theorem slope_bounds {k m₁ m₂ m₃ : ℝ} (hk : k = √3 ∨ k = -√3) (h₁₂ : m₂ - m₁ = k * (1 + m₁ * m₂))
    (h₃₁ : m₁ - m₃ = k * (1 + m₃ * m₁)) :
    (m₁ < -(√3 / 3) ∨ m₂ < -(√3 / 3) ∨ m₃ < -(√3 / 3)) ∧
      (√3 / 3 < m₁ ∨ √3 / 3 < m₂ ∨ √3 / 3 < m₃) := by
  rcases hk with rfl | rfl
  · refine ⟨exists_slope_lt (by linarith) (by linarith), ?_⟩
    have := exists_slope_lt (m₁ := -m₁) (m₂ := -m₃) (m₃ := -m₂) (by linarith) (by linarith)
    simp only [neg_lt_neg_iff] at this
    tauto
  · have h := exists_slope_lt (m₁ := m₁) (m₂ := m₃) (m₃ := m₂) (by linarith) (by linarith)
    refine ⟨by tauto, ?_⟩
    have := exists_slope_lt (m₁ := -m₁) (m₂ := -m₂) (m₃ := -m₃) (by linarith) (by linarith)
    simpa only [neg_lt_neg_iff] using this

/-- 接線上の異なる2点 P，Q を通る直線は，その接線である。 -/
theorem tangent_eq_line {a b t : ℝ} {P Q : Plane} (hP : P ∈ tangent a b t) (hQ : Q ∈ tangent a b t)
    (hne : P ≠ Q) : tangent a b t = line[ℝ, P, Q] := by
  symm
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨P, left_mem_affineSpan_pair ℝ P Q⟩
    (affineSpan_pair_le_of_mem_of_mem hP hQ)
  rw [mem_tangent_iff] at hP hQ
  have hv : Q -ᵥ P = (Q 0 - P 0) • (!₂[1, 3 * a * t ^ 2 + b] : Plane) := by
    ext i
    fin_cases i
    · simp
    · simp [hP, hQ]
      ring
  have hs : Q 0 - P 0 ≠ 0 := by
    intro h
    rw [h, zero_smul, vsub_eq_zero_iff_eq] at hv
    exact hne hv.symm
  rw [direction_affineSpan, vectorSpan_pair_rev, hv, tangent_direction,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs)]

/-- 傾きが順に 60° ずつ回った3本の接線は，1点で交わらなければ正三角形を囲む。1点で交わらない条件は，
接線を y = mᵢx + cᵢ として c₁(m₂ - m₃) + c₂(m₃ - m₁) + c₃(m₁ - m₂) ≠ 0。 -/
theorem encloseEquilateral_of_slopes {a b k t₁ t₂ t₃ m₁ m₂ m₃ : ℝ} (hk : k ^ 2 = 3)
    (hm₁ : 3 * a * t₁ ^ 2 + b = m₁) (hm₂ : 3 * a * t₂ ^ 2 + b = m₂)
    (hm₃ : 3 * a * t₃ ^ 2 + b = m₃)
    (h₁₂ : m₂ - m₁ = k * (1 + m₁ * m₂)) (h₂₃ : m₃ - m₂ = k * (1 + m₂ * m₃))
    (h₃₁ : m₁ - m₃ = k * (1 + m₃ * m₁))
    (hD : -2 * a * t₁ ^ 3 * (m₂ - m₃) + -2 * a * t₂ ^ 3 * (m₃ - m₁) +
      -2 * a * t₃ ^ 3 * (m₁ - m₂) ≠ 0) :
    EncloseEquilateral (tangent a b t₁) (tangent a b t₂) (tangent a b t₃) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = -2 * a * t₁ ^ 3 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = -2 * a * t₂ ^ 3 := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c, c = -2 * a * t₃ ^ 3 := ⟨_, rfl⟩
  rw [← hc₁, ← hc₂, ← hc₃] at hD
  -- (m₁ - m₂)² = (3/4)(1 + m₁²)(1 + m₂²) など
  have q₁₂ : (m₁ - m₂) ^ 2 = 3 / 4 * ((1 + m₁ ^ 2) * (1 + m₂ ^ 2)) := by
    linear_combination (1 / 4) * (m₂ - m₁ + k * (1 + m₁ * m₂)) * h₁₂ +
      (1 / 4) * (1 + m₁ * m₂) ^ 2 * hk
  have q₂₃ : (m₂ - m₃) ^ 2 = 3 / 4 * ((1 + m₂ ^ 2) * (1 + m₃ ^ 2)) := by
    linear_combination (1 / 4) * (m₃ - m₂ + k * (1 + m₂ * m₃)) * h₂₃ +
      (1 / 4) * (1 + m₂ * m₃) ^ 2 * hk
  have q₃₁ : (m₃ - m₁) ^ 2 = 3 / 4 * ((1 + m₃ ^ 2) * (1 + m₁ ^ 2)) := by
    linear_combination (1 / 4) * (m₁ - m₃ + k * (1 + m₃ * m₁)) * h₃₁ +
      (1 / 4) * (1 + m₃ * m₁) ^ 2 * hk
  have n₁₂ : m₁ - m₂ ≠ 0 := sq_pos_iff.mp (by rw [q₁₂]; positivity)
  have n₂₃ : m₂ - m₃ ≠ 0 := sq_pos_iff.mp (by rw [q₂₃]; positivity)
  have n₃₁ : m₃ - m₁ ≠ 0 := sq_pos_iff.mp (by rw [q₃₁]; positivity)
  -- 3つの交点の x 座標
  obtain ⟨x, hx⟩ : ∃ x, x * (m₃ - m₁) = c₁ - c₃ := ⟨_, div_mul_cancel₀ _ n₃₁⟩
  obtain ⟨y, hy⟩ : ∃ y, y * (m₁ - m₂) = c₂ - c₁ := ⟨_, div_mul_cancel₀ _ n₁₂⟩
  obtain ⟨z, hz⟩ : ∃ z, z * (m₂ - m₃) = c₃ - c₂ := ⟨_, div_mul_cancel₀ _ n₂₃⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = c₁ * (m₂ - m₃) + c₂ * (m₃ - m₁) + c₃ * (m₁ - m₂) := ⟨_, rfl⟩
  rw [← hDdef] at hD
  -- どの辺の長さの2乗も，次の値になる
  obtain ⟨L, hL⟩ : ∃ L, L = 16 * D ^ 2 / (9 * ((1 + m₁ ^ 2) * (1 + m₂ ^ 2) * (1 + m₃ ^ 2))) :=
    ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  have l₁ : (1 + m₁ ^ 2) * (x - y) ^ 2 = L := by
    have : (x - y) ^ 2 * ((m₁ - m₂) ^ 2 * (m₃ - m₁) ^ 2) = D ^ 2 := by
      rw [show D = -((x - y) * ((m₁ - m₂) * (m₃ - m₁))) by
        linear_combination hDdef + (m₁ - m₂) * hx - (m₃ - m₁) * hy]
      ring
    rw [q₁₂, q₃₁] at this
    rw [hL, ← this]
    field_simp
    ring
  have l₂ : (1 + m₂ ^ 2) * (y - z) ^ 2 = L := by
    have : (y - z) ^ 2 * ((m₁ - m₂) ^ 2 * (m₂ - m₃) ^ 2) = D ^ 2 := by
      rw [show D = -((y - z) * ((m₁ - m₂) * (m₂ - m₃))) by
        linear_combination hDdef + (m₂ - m₃) * hy - (m₁ - m₂) * hz]
      ring
    rw [q₁₂, q₂₃] at this
    rw [hL, ← this]
    field_simp
    ring
  have l₃ : (1 + m₃ ^ 2) * (z - x) ^ 2 = L := by
    have : (z - x) ^ 2 * ((m₂ - m₃) ^ 2 * (m₃ - m₁) ^ 2) = D ^ 2 := by
      rw [show D = -((z - x) * ((m₂ - m₃) * (m₃ - m₁))) by
        linear_combination hDdef + (m₃ - m₁) * hz - (m₂ - m₃) * hx]
      ring
    rw [q₂₃, q₃₁] at this
    rw [hL, ← this]
    field_simp
    ring
  -- 交点 P（ℓ₃ と ℓ₁），Q（ℓ₁ と ℓ₂），R（ℓ₂ と ℓ₃）
  obtain ⟨P, hP⟩ : ∃ P : Plane, P = !₂[x, m₁ * x + c₁] := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Plane, Q = !₂[y, m₂ * y + c₂] := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Plane, R = !₂[z, m₃ * z + c₃] := ⟨_, rfl⟩
  have dPQ : dist P Q = √L := by
    rw [hP, hQ, NyushiMath.vec_dist_fin_two, ← l₁,
      show m₂ * y + c₂ = m₁ * y + c₁ by linear_combination -hy]
    congr 1
    ring
  have dQR : dist Q R = √L := by
    rw [hQ, hR, NyushiMath.vec_dist_fin_two, ← l₂,
      show m₃ * z + c₃ = m₂ * z + c₂ by linear_combination -hz]
    congr 1
    ring
  have dRP : dist R P = √L := by
    rw [hR, hP, NyushiMath.vec_dist_fin_two, ← l₃,
      show m₁ * x + c₁ = m₃ * x + c₃ by linear_combination -hx]
    congr 1
    ring
  have hpos : 0 < √L := Real.sqrt_pos.mpr hL0
  refine ⟨P, Q, R, ⟨dPQ ▸ hpos, dPQ.trans dQR.symm, dQR.trans dRP.symm⟩, ?_, ?_, ?_⟩
  · refine tangent_eq_line ?_ ?_ (dist_pos.mp (dPQ ▸ hpos)) <;>
      rw [mem_tangent_iff, hm₁, ← hc₁]
    · simp [hP]
    · simp [hQ]
      linear_combination -hy
  · refine tangent_eq_line ?_ ?_ (dist_pos.mp (dQR ▸ hpos)) <;>
      rw [mem_tangent_iff, hm₂, ← hc₂]
    · simp [hQ]
    · simp [hR]
      linear_combination -hz
  · refine tangent_eq_line ?_ ?_ (dist_pos.mp (dRP ▸ hpos)) <;>
      rw [mem_tangent_iff, hm₃, ← hc₃]
    · simp [hR]
    · simp [hP]
      linear_combination -hx

/-- 傾き m₁，m₂，m₃ が順に 60° ずつ回っていて，傾き m₁ の接線の接点が原点でないなら，接点 t₁ の符号を
必要なら反転させることで3本の接線が1点で交わらないようにでき，正三角形を囲む3本の接線が存在する。 -/
theorem mem_equilateralRegion_of_slopes {a b k t₁ t₂ t₃ m₁ m₂ m₃ : ℝ} (ha : a ≠ 0) (hk : k ^ 2 = 3)
    (hm₁ : 3 * a * t₁ ^ 2 + b = m₁) (hm₂ : 3 * a * t₂ ^ 2 + b = m₂)
    (hm₃ : 3 * a * t₃ ^ 2 + b = m₃) (h₁₂ : m₂ - m₁ = k * (1 + m₁ * m₂))
    (h₂₃ : m₃ - m₂ = k * (1 + m₂ * m₃)) (h₃₁ : m₁ - m₃ = k * (1 + m₃ * m₁)) (ht₁ : t₁ ≠ 0) :
    (a, b) ∈ equilateralRegion := by
  by_cases hD : -2 * a * t₁ ^ 3 * (m₂ - m₃) + -2 * a * t₂ ^ 3 * (m₃ - m₁) +
      -2 * a * t₃ ^ 3 * (m₁ - m₂) = 0
  · refine ⟨ha, _, _, _, ⟨-t₁, rfl⟩, ⟨t₂, rfl⟩, ⟨t₃, rfl⟩,
      encloseEquilateral_of_slopes hk (by rw [neg_sq, hm₁]) hm₂ hm₃ h₁₂ h₂₃ h₃₁ fun hD' ↦ ?_⟩
    have hne : m₂ - m₃ ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h, sub_self] at h₂₃
      have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
      have := (mul_eq_zero.mp h₂₃.symm).resolve_left hk0
      nlinarith [mul_self_nonneg m₃]
    have : a * t₁ ^ 3 * (m₂ - m₃) = 0 := by linear_combination (hD' - hD) / 4
    exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero 3 ht₁)) hne this
  · exact ⟨ha, _, _, _, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, ⟨t₃, rfl⟩,
      encloseEquilateral_of_slopes hk hm₁ hm₂ hm₃ h₁₂ h₂₃ h₃₁ hD⟩

/-- m₁ = tan θ < -√3/3 のとき，m₂ = tan(θ + 60°)，m₃ = tan(θ - 60°) にあたる傾きが存在し，どちらも
-√3/3 より大きい。 -/
theorem exists_slopes {m₁ : ℝ} (hm : m₁ < -(√3 / 3)) :
    ∃ m₂ m₃, -(√3 / 3) < m₂ ∧ -(√3 / 3) < m₃ ∧ m₂ - m₁ = √3 * (1 + m₁ * m₂) ∧
      m₃ - m₂ = √3 * (1 + m₂ * m₃) ∧ m₁ - m₃ = √3 * (1 + m₃ * m₁) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  have d₂ : 0 < 1 - √3 * m₁ := by nlinarith
  have d₃ : 1 + √3 * m₁ < 0 := by nlinarith
  obtain ⟨m₂, e₂⟩ : ∃ m₂, m₂ * (1 - √3 * m₁) = m₁ + √3 := ⟨_, div_mul_cancel₀ _ d₂.ne'⟩
  obtain ⟨m₃, e₃⟩ : ∃ m₃, m₃ * (1 + √3 * m₁) = m₁ - √3 := ⟨_, div_mul_cancel₀ _ d₃.ne⟩
  refine ⟨m₂, m₃, ?_, ?_, by linear_combination e₂, ?_, by linear_combination -e₃⟩
  · refine lt_of_mul_lt_mul_right ?_ d₂.le
    rw [e₂]
    nlinarith
  · refine lt_of_mul_lt_mul_of_nonpos_right ?_ d₃.le
    rw [e₃]
    nlinarith
  · refine mul_left_cancel₀ (mul_ne_zero d₂.ne' d₃.ne) ?_
    linear_combination (1 - √3 * m₁) * e₃ - (1 + √3 * m₁) * e₂ -
      √3 * (m₃ * (1 + √3 * m₁) * e₂ + (m₁ + √3) * e₃) + √3 * (m₁ ^ 2 + 1) * h3

/-- (3) の十分性：a < 0，b > √3/3 または a > 0，b < -√3/3 のとき，正三角形を囲む3本の接線が
存在する。 -/
theorem mem_equilateralRegion {a b : ℝ} (h : (a < 0 ∧ √3 / 3 < b) ∨ (0 < a ∧ b < -(√3 / 3))) :
    (a, b) ∈ equilateralRegion := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · -- √3/3 < m₁ < b である傾き m₁ をとる
    obtain ⟨m₁, hm, hmb⟩ := exists_between hb
    obtain ⟨m₂, m₃, h₂, h₃, h₁₂, h₂₃, h₃₁⟩ := exists_slopes (neg_lt_neg hm)
    have key {m : ℝ} (h : m < b) : ∃ t, 3 * a * t ^ 2 + b = m :=
      exists_slope_eq ha.ne (div_nonneg_of_nonpos (by linarith) ha.le)
    obtain ⟨t₁, ht₁⟩ := key hmb
    obtain ⟨t₂, ht₂⟩ := key (m := -m₂) (by linarith)
    obtain ⟨t₃, ht₃⟩ := key (m := -m₃) (by linarith)
    refine mem_equilateralRegion_of_slopes (k := -√3) ha.ne (by rw [neg_sq, h3]) ht₁ ht₂ ht₃
      (by linear_combination -h₁₂) (by linear_combination -h₂₃) (by linear_combination -h₃₁) ?_
    rintro rfl
    linarith
  · -- b < m₁ < -√3/3 である傾き m₁ をとる
    obtain ⟨m₁, hmb, hm⟩ := exists_between hb
    obtain ⟨m₂, m₃, h₂, h₃, h₁₂, h₂₃, h₃₁⟩ := exists_slopes hm
    have key {m : ℝ} (h : b < m) : ∃ t, 3 * a * t ^ 2 + b = m :=
      exists_slope_eq ha.ne' (div_nonneg (by linarith) ha.le)
    obtain ⟨t₁, ht₁⟩ := key hmb
    obtain ⟨t₂, ht₂⟩ := key (hb.trans h₂)
    obtain ⟨t₃, ht₃⟩ := key (hb.trans h₃)
    refine mem_equilateralRegion_of_slopes ha.ne' h3 ht₁ ht₂ ht₃ h₁₂ h₂₃ h₃₁ ?_
    rintro rfl
    linarith

/-- 正三角形を囲む3本の C の接線の傾きは，k = ±√3 として，順に 60° ずつ回る関係を満たす。 -/
theorem exists_slopes_of_mem {a b : ℝ} (h : (a, b) ∈ equilateralRegion) :
    ∃ k t₁ t₂ t₃, (k = √3 ∨ k = -√3) ∧
      (3 * a * t₂ ^ 2 + b) - (3 * a * t₁ ^ 2 + b) =
        k * (1 + (3 * a * t₁ ^ 2 + b) * (3 * a * t₂ ^ 2 + b)) ∧
      (3 * a * t₃ ^ 2 + b) - (3 * a * t₂ ^ 2 + b) =
        k * (1 + (3 * a * t₂ ^ 2 + b) * (3 * a * t₃ ^ 2 + b)) ∧
      (3 * a * t₁ ^ 2 + b) - (3 * a * t₃ ^ 2 + b) =
        k * (1 + (3 * a * t₃ ^ 2 + b) * (3 * a * t₁ ^ 2 + b)) := by
  obtain ⟨-, _, _, _, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, ⟨t₃, rfl⟩, P, Q, R, hE, e₁, e₂, e₃⟩ := h
  have hP₁ : P ∈ tangent a b t₁ := e₁ ▸ left_mem_affineSpan_pair ℝ P Q
  have hQ₁ : Q ∈ tangent a b t₁ := e₁ ▸ right_mem_affineSpan_pair ℝ P Q
  have hQ₂ : Q ∈ tangent a b t₂ := e₂ ▸ left_mem_affineSpan_pair ℝ Q R
  have hR₂ : R ∈ tangent a b t₂ := e₂ ▸ right_mem_affineSpan_pair ℝ Q R
  have hR₃ : R ∈ tangent a b t₃ := e₃ ▸ left_mem_affineSpan_pair ℝ R P
  have hP₃ : P ∈ tangent a b t₃ := e₃ ▸ right_mem_affineSpan_pair ℝ R P
  rw [mem_tangent_iff] at hP₁ hQ₁ hQ₂ hR₂ hR₃ hP₃
  obtain ⟨k, hk, h⟩ := slopes_of_isEquilateral hE hP₁ hQ₁ hQ₂ hR₂ hR₃ hP₃
  exact ⟨k, t₁, t₂, t₃, hk, h⟩

/-- (3) ある3本の C の接線が正三角形を囲むような (a, b) の範囲は，a < 0 かつ b > √3/3 の部分と，
a > 0 かつ b < -√3/3 の部分（境界は含まない）。 -/
theorem part3 :
    equilateralRegion = {(a, b) | (a < 0 ∧ √3 / 3 < b) ∨ (0 < a ∧ b < -(√3 / 3))} := by
  ext ⟨a, b⟩
  refine ⟨fun h ↦ ?_, mem_equilateralRegion⟩
  have ha : a ≠ 0 := h.1
  obtain ⟨k, t₁, t₂, t₃, hk, h₁₂, -, h₃₁⟩ := exists_slopes_of_mem h
  obtain ⟨hlt, hgt⟩ := slope_bounds hk h₁₂ h₃₁
  rcases lt_or_gt_of_ne ha with ha | ha
  · -- 傾きはすべて b 以下なので，√3/3 より大きい傾きがあれば b > √3/3
    have key (t : ℝ) : 3 * a * t ^ 2 + b ≤ b := by
      nlinarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg t)]
    refine Or.inl ⟨ha, ?_⟩
    rcases hgt with h | h | h <;> exact h.trans_le (key _)
  · -- 傾きはすべて b 以上なので，-√3/3 より小さい傾きがあれば b < -√3/3
    have key (t : ℝ) : b ≤ 3 * a * t ^ 2 + b := by nlinarith [mul_nonneg ha.le (sq_nonneg t)]
    refine Or.inr ⟨ha, ?_⟩
    rcases hlt with h | h | h <;> exact (key _).trans_lt h

namespace Alt.TripleAngle

/-- 正三角形を囲む3直線の傾きの関係：m₁m₂ + m₂m₃ + m₃m₁ = -3，
m₁ + m₂ + m₃ + 3m₁m₂m₃ = 0（3つの傾きは，3倍角の公式からできる t の3次方程式
t³ - 3Tt² - 3t + T = 0（T = tan 3θ）の3つの解にあたる）。 -/
theorem slopes_vieta {k m₁ m₂ m₃ : ℝ} (hk : k = √3 ∨ k = -√3)
    (h₁₂ : m₂ - m₁ = k * (1 + m₁ * m₂)) (h₂₃ : m₃ - m₂ = k * (1 + m₂ * m₃))
    (h₃₁ : m₁ - m₃ = k * (1 + m₃ * m₁)) :
    m₁ * m₂ + m₂ * m₃ + m₃ * m₁ = -3 ∧ m₁ + m₂ + m₃ + 3 * (m₁ * m₂ * m₃) = 0 := by
  have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> simp
  constructor
  · have : k * (m₁ * m₂ + m₂ * m₃ + m₃ * m₁ + 3) = 0 := by
      linear_combination -h₁₂ - h₂₃ - h₃₁
    linarith [(mul_eq_zero.mp this).resolve_left hk0]
  · have : k * (m₁ + m₂ + m₃ + 3 * (m₁ * m₂ * m₃)) = 0 := by
      linear_combination -m₃ * h₁₂ - m₁ * h₂₃ - m₂ * h₃₁
    exact (mul_eq_zero.mp this).resolve_left hk0

/-- 3つの傾きについて (m₁ + √3/3)(m₂ + √3/3)(m₃ + √3/3) = -8√3/9。 -/
theorem prod_add_eq {m₁ m₂ m₃ : ℝ} (h₂ : m₁ * m₂ + m₂ * m₃ + m₃ * m₁ = -3)
    (h₃ : m₁ + m₂ + m₃ + 3 * (m₁ * m₂ * m₃) = 0) :
    (m₁ + √3 / 3) * (m₂ + √3 / 3) * (m₃ + √3 / 3) = -(8 * √3 / 9) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination √3 / 3 * h₂ + h₃ / 3 + ((m₁ + m₂ + m₃) / 9 + √3 / 27) * h3

/-- (3) 別解（3つの傾きの対称式）：ある3本の C の接線が正三角形を囲むような (a, b) の範囲は，
a < 0 かつ b > √3/3 の部分と，a > 0 かつ b < -√3/3 の部分（境界は含まない）。 -/
theorem part3 :
    equilateralRegion = {(a, b) | (a < 0 ∧ √3 / 3 < b) ∨ (0 < a ∧ b < -(√3 / 3))} := by
  ext ⟨a, b⟩
  refine ⟨fun h ↦ ?_, mem_equilateralRegion⟩
  have ha : a ≠ 0 := h.1
  have h0 : 0 < √3 := by positivity
  obtain ⟨k, t₁, t₂, t₃, hk, h₁₂, h₂₃, h₃₁⟩ := exists_slopes_of_mem h
  obtain ⟨h₂, h₃⟩ := slopes_vieta hk h₁₂ h₂₃ h₃₁
  rcases lt_or_gt_of_ne ha with ha | ha
  · refine Or.inl ⟨ha, ?_⟩
    by_contra! hb
    -- 傾きの符号を変えて積の式を使う
    have hp := prod_add_eq (m₁ := -(3 * a * t₁ ^ 2 + b)) (m₂ := -(3 * a * t₂ ^ 2 + b))
      (m₃ := -(3 * a * t₃ ^ 2 + b)) (by linear_combination h₂) (by linear_combination -h₃)
    have key (t : ℝ) : 0 ≤ -(3 * a * t ^ 2 + b) + √3 / 3 := by
      nlinarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg t)]
    linarith [mul_nonneg (mul_nonneg (key t₁) (key t₂)) (key t₃)]
  · refine Or.inr ⟨ha, ?_⟩
    by_contra! hb
    have hp := prod_add_eq h₂ h₃
    have key (t : ℝ) : 0 ≤ 3 * a * t ^ 2 + b + √3 / 3 := by
      nlinarith [mul_nonneg ha.le (sq_nonneg t)]
    linarith [mul_nonneg (mul_nonneg (key t₁) (key t₂)) (key t₃)]

end Alt.TripleAngle

end NyushiMath.ShigaMed.Y2025.Medicine.Problem03
