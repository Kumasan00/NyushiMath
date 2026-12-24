module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 情報理工学域 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/InfoEng/Problem03/README.md)

点の座標は `ℝ × ℝ` で表す。「P が 2 回通過する点」は，0 ≦ t ≦ π の範囲の異なる 2 つの
時刻で P の位置になる点とする。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.InfoEng.Problem03

open Real Set

/-- 時刻 t における点 P の座標 (cos 5t, cos 6t)。 -/
noncomputable def P (t : ℝ) : ℝ × ℝ := (cos (5 * t), cos (6 * t))

/-- 点 p は，t が 0 ≦ t ≦ π の範囲で動くとき点 P が 2 回通過する点（異なる 2 つの時刻で
P の位置になる）。 -/
def IsDoublePoint (p : ℝ × ℝ) : Prop :=
  ∃ t₁ ∈ Icc 0 π, ∃ t₂ ∈ Icc 0 π, t₁ ≠ t₂ ∧ P t₁ = p ∧ P t₂ = p

/-- 点 M の条件：P が 2 回通過する点で，y 軸上の y < 0 の部分にある。 -/
def IsM (M : ℝ × ℝ) : Prop :=
  IsDoublePoint M ∧ M.1 = 0 ∧ M.2 < 0

/-- 点 B の条件：P が 2 回通過する点で，第 3 象限にあり，点 M と y 座標が等しい。 -/
def IsB (M B : ℝ × ℝ) : Prop :=
  IsDoublePoint B ∧ B.1 < 0 ∧ B.2 < 0 ∧ B.2 = M.2

/-- 点 A：t = α₁ = π/30 のときの P の位置。 -/
noncomputable def A : ℝ × ℝ := P (π / 30)

/-- cos θ = cos θ' となるための十分条件：θ' = 2kπ ± θ（k は整数）。 -/
theorem cos_eq_cos_of {x y : ℝ} (k : ℤ) (h : y = 2 * k * π + x ∨ y = 2 * k * π - x) :
    cos x = cos y :=
  Real.cos_eq_cos_iff.2 ⟨k, h⟩

/-- 0 ≦ t ≦ π で cos 5t = 0 となるのは t = π/10，3π/10，5π/10，7π/10，9π/10。 -/
theorem eq_of_cos_five_mul_eq_zero {t : ℝ} (ht : t ∈ Icc 0 π) (h : cos (5 * t) = 0) :
    t = π / 10 ∨ t = 3 * π / 10 ∨ t = 5 * π / 10 ∨ t = 7 * π / 10 ∨ t = 9 * π / 10 := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
  have hpi := pi_pos
  have h1 : (-1 : ℝ) < k := by nlinarith [ht.1]
  have h2 : (k : ℝ) < 5 := by nlinarith [ht.2]
  have h1' : -1 < k := by exact_mod_cast h1
  have h2' : k < 5 := by exact_mod_cast h2
  interval_cases k <;> push_cast at hk
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; linarith

/-- cos(3π/5) = 1/4 - (1/4)√5（3倍角の公式と cos(π/5) = (√5 + 1)/4 による）。 -/
theorem cos_three_pi_div_five : cos (3 * π / 5) = 1 / 4 - 1 / 4 * √5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show 3 * π / 5 = 3 * (π / 5) by ring, Real.cos_three_mul, Real.cos_pi_div_five]
  have h3 : √5 ^ 3 = 5 * √5 := by rw [pow_succ, h5]
  ring_nf
  rw [h3, h5]
  ring

/-- cos(3π/5) < 0。 -/
theorem cos_three_pi_div_five_neg : cos (3 * π / 5) < 0 := by
  rw [cos_three_pi_div_five]
  have : 1 < √5 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- cos(π/5) > 0。 -/
theorem cos_pi_div_five_pos : 0 < cos (π / 5) := by
  rw [Real.cos_pi_div_five]
  positivity

/-- t = 7π/30，17π/30 のとき cos 5t = -√3/2。 -/
theorem cos_five_mul_eq {t : ℝ} (ht : t = 7 * π / 30 ∨ t = 17 * π / 30) :
    cos (5 * t) = -√3 / 2 := by
  rcases ht with rfl | rfl
  · rw [show 5 * (7 * π / 30) = π / 6 + π by ring, Real.cos_add_pi, Real.cos_pi_div_six]
    ring
  · rw [show 5 * (17 * π / 30) = π - π / 6 + 2 * π by ring, Real.cos_add_two_pi,
      Real.cos_pi_sub, Real.cos_pi_div_six]
    ring

/-- y 軸上の点 P(t)（0 ≦ t ≦ π）の y 座標は cos(3π/5)，cos(π/5)，-1 のいずれか。 -/
theorem snd_of_fst_eq_zero {t : ℝ} (ht : t ∈ Icc 0 π) (h : (P t).1 = 0) :
    (t = π / 10 ∨ t = 9 * π / 10) ∧ (P t).2 = cos (3 * π / 5) ∨
      (t = 3 * π / 10 ∨ t = 7 * π / 10) ∧ (P t).2 = cos (π / 5) ∨
      t = 5 * π / 10 ∧ (P t).2 = -1 := by
  simp only [P] at h ⊢
  rcases eq_of_cos_five_mul_eq_zero ht h with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨Or.inl rfl, by ring_nf⟩
  · exact Or.inr (Or.inl ⟨Or.inl rfl, (cos_eq_cos_of 1 (Or.inr (by ring))).symm⟩)
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    rw [show 6 * (5 * π / 10) = π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi]
  · exact Or.inr (Or.inl ⟨Or.inr rfl, (cos_eq_cos_of 2 (Or.inl (by ring))).symm⟩)
  · exact Or.inl ⟨Or.inr rfl, (cos_eq_cos_of 3 (Or.inr (by ring))).symm⟩

/-- 点 M の y 座標は cos(3π/5)。 -/
theorem snd_eq_of_isM {M : ℝ × ℝ} (hM : IsM M) : M.2 = cos (3 * π / 5) := by
  obtain ⟨⟨t₁, ht₁, t₂, ht₂, hne, h₁, h₂⟩, hx, hy⟩ := hM
  have hc := cos_pi_div_five_pos
  have hc' := cos_three_pi_div_five_neg
  have hc'' : cos (3 * π / 5) ≠ -1 := by
    have h5 : √5 < 3 := by
      rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [cos_three_pi_div_five]
    intro h
    linarith
  subst h₁
  rcases snd_of_fst_eq_zero ht₁ hx with ⟨-, h⟩ | ⟨-, h⟩ | ⟨rfl, h⟩
  · exact h
  · linarith
  · -- t₁ = π/2 ならば，t₂ ≠ π/2 で P(t₂) は y 軸上にあり，その y 座標は -1 でない。
    have hx₂ : (P t₂).1 = 0 := h₂ ▸ hx
    rcases snd_of_fst_eq_zero ht₂ hx₂ with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨h', -⟩
    · exact absurd (h'.symm.trans (h₂ ▸ h)) hc''
    · linarith [h'.symm.trans (h₂ ▸ h)]
    · exact absurd h' hne.symm

/-- 条件を満たす点 M は存在する。 -/
theorem exists_isM : ∃ M, IsM M := by
  have hpi := pi_pos
  refine ⟨P (π / 10), ⟨π / 10, ⟨by positivity, by linarith⟩, 9 * π / 10,
    ⟨by positivity, by linarith⟩, by intro h; linarith, rfl, ?_⟩, ?_, ?_⟩
  · simp only [P, Prod.mk.injEq]
    exact ⟨(cos_eq_cos_of 2 (Or.inl (by ring))).symm, (cos_eq_cos_of 3 (Or.inr (by ring))).symm⟩
  · simp only [P]
    rw [show 5 * (π / 10) = π / 2 by ring, Real.cos_pi_div_two]
  · simp only [P]
    rw [show 6 * (π / 10) = 3 * π / 5 by ring]
    exact cos_three_pi_div_five_neg

/-- 条件を満たす点 M，B は存在する。 -/
theorem exists_isB : ∃ M B, IsM M ∧ IsB M B := by
  have hpi := pi_pos
  obtain ⟨M, hM⟩ := exists_isM
  refine ⟨M, P (7 * π / 30), hM, ⟨7 * π / 30, ⟨by positivity, by linarith⟩, 17 * π / 30,
    ⟨by positivity, by linarith⟩, by intro h; linarith, rfl, ?_⟩, ?_, ?_, ?_⟩
  · simp only [P, Prod.mk.injEq]
    exact ⟨(cos_eq_cos_of 2 (Or.inr (by ring))).symm, (cos_eq_cos_of 1 (Or.inl (by ring))).symm⟩
  · simp only [P]
    rw [cos_five_mul_eq (Or.inl rfl)]
    have : 0 < √3 := by positivity
    linarith
  · simp only [P]
    rw [(cos_eq_cos_of 1 (Or.inr (by ring)) : cos (3 * π / 5) = cos (6 * (7 * π / 30))).symm]
    exact cos_three_pi_div_five_neg
  · simp only [P]
    rw [(cos_eq_cos_of 1 (Or.inr (by ring)) : cos (3 * π / 5) = cos (6 * (7 * π / 30))).symm,
      snd_eq_of_isM hM]

/-- (i) 点 M の y 座標は 1/4 - (1/4)√5。 -/
theorem part1 (M : ℝ × ℝ) (hM : IsM M) : M.2 = 1 / 4 - 1 / 4 * √5 := by
  rw [snd_eq_of_isM hM, cos_three_pi_div_five]

/-- (ii) の方程式の一般解：cos 6t = cos(π/5) ⇔ t = nπ/3 ± π/30（n は整数）。0 ≦ t ≦ π では
t = π/30，11π/30，21π/30（+ の場合），9π/30，19π/30，29π/30（- の場合）。 -/
theorem eq_of_cos_six_mul_eq_cos_pi_div_five {t : ℝ} (ht : t ∈ Icc 0 π)
    (h : cos (6 * t) = cos (π / 5)) :
    t = π / 30 ∨ t = 9 * π / 30 ∨ t = 11 * π / 30 ∨ t = 19 * π / 30 ∨ t = 21 * π / 30 ∨
      t = 29 * π / 30 := by
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h.symm
  · have h1 : (-1 : ℝ) < k := by nlinarith [ht.1, pi_pos]
    have h2 : (k : ℝ) < 3 := by nlinarith [ht.2, pi_pos]
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 3 := by exact_mod_cast h2
    interval_cases k <;> push_cast at hk
    · left; linarith
    · right; right; left; linarith
    · right; right; right; right; left; linarith
  · have h1 : (0 : ℝ) < k := by nlinarith [ht.1, pi_pos]
    have h2 : (k : ℝ) < 4 := by nlinarith [ht.2, pi_pos]
    have h1' : 0 < k := by exact_mod_cast h1
    have h2' : k < 4 := by exact_mod_cast h2
    interval_cases k <;> push_cast at hk
    · right; left; linarith
    · right; right; right; left; linarith
    · right; right; right; right; right; linarith

/-- (ii) 0 ≦ t ≦ π で cos 6t = cos(π/5) の解は t = π/30，9π/30，11π/30，19π/30，21π/30，
29π/30。 -/
theorem part2 :
    {t : ℝ | t ∈ Icc 0 π ∧ cos (6 * t) = cos (π / 5)} =
      {π / 30, 9 * π / 30, 11 * π / 30, 19 * π / 30, 21 * π / 30, 29 * π / 30} := by
  have hpi := pi_pos
  ext t
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨ht, h⟩
    exact eq_of_cos_six_mul_eq_cos_pi_div_five ht h
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨by positivity, by linarith⟩, by ring_nf⟩
    · exact ⟨⟨by positivity, by linarith⟩, (cos_eq_cos_of 1 (Or.inr (by ring))).symm⟩
    · exact ⟨⟨by positivity, by linarith⟩, (cos_eq_cos_of 1 (Or.inl (by ring))).symm⟩
    · exact ⟨⟨by positivity, by linarith⟩, (cos_eq_cos_of 2 (Or.inr (by ring))).symm⟩
    · exact ⟨⟨by positivity, by linarith⟩, (cos_eq_cos_of 2 (Or.inl (by ring))).symm⟩
    · exact ⟨⟨by positivity, by linarith⟩, (cos_eq_cos_of 3 (Or.inr (by ring))).symm⟩

/-- 点 A の座標は (√3/2, cos(π/5))。 -/
theorem A_eq : A = (√3 / 2, cos (π / 5)) := by
  simp only [A, P, Prod.mk.injEq]
  constructor
  · rw [← Real.cos_pi_div_six]; ring_nf
  · ring_nf

/-- t = 9π/30，19π/30，21π/30，29π/30 のとき cos 5t ≦ 0（5t から 2π の整数倍を引くと
π/2 以上 3π/2 以下になる）。 -/
theorem cos_five_mul_nonpos {t : ℝ}
    (ht : t = 9 * π / 30 ∨ t = 19 * π / 30 ∨ t = 21 * π / 30 ∨ t = 29 * π / 30) :
    cos (5 * t) ≤ 0 := by
  have hpi := pi_pos
  rcases ht with rfl | rfl | rfl | rfl
  · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  · rw [show 5 * (19 * π / 30) = 7 * π / 6 + 2 * π by ring, Real.cos_add_two_pi]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  · rw [show 5 * (21 * π / 30) = 3 * π / 2 + 2 * π by ring, Real.cos_add_two_pi]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  · rw [show 5 * (29 * π / 30) = 5 * π / 6 + 2 * π + 2 * π by ring, Real.cos_add_two_pi,
      Real.cos_add_two_pi]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

/-- (iii) α₁ < α₂ < π で t = α₂ のときも P が点 A となる α₂ は 11π/30。 -/
theorem part3 : {α₂ : ℝ | π / 30 < α₂ ∧ α₂ < π ∧ P α₂ = A} = {11 * π / 30} := by
  have hpi := pi_pos
  have h3 : 0 < √3 / 2 := by positivity
  ext α
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, hA⟩
    rw [A_eq, P, Prod.mk.injEq] at hA
    -- y 座標に着目すると α₂ は (ii) の解で π/30 でない。
    rcases eq_of_cos_six_mul_eq_cos_pi_div_five ⟨by linarith, h2.le⟩ hA.2 with
      h | h | h | h | h | h
    · linarith
    -- x 座標に着目すると cos 5α₂ > 0。
    · linarith [cos_five_mul_nonpos (Or.inl h)]
    · exact h
    · linarith [cos_five_mul_nonpos (Or.inr (Or.inl h))]
    · linarith [cos_five_mul_nonpos (Or.inr (Or.inr (Or.inl h)))]
    · linarith [cos_five_mul_nonpos (Or.inr (Or.inr (Or.inr h)))]
  · rintro rfl
    refine ⟨by linarith, by linarith, ?_⟩
    rw [A, P, P, Prod.mk.injEq]
    exact ⟨(cos_eq_cos_of 1 (Or.inr (by ring))).symm, (cos_eq_cos_of 1 (Or.inl (by ring))).symm⟩

/-- cos 6t = cos(3π/5) ⇔ t = nπ/3 ± π/10（n は整数）。0 ≦ t ≦ π では
t = 3π/30，13π/30，23π/30（+ の場合），7π/30，17π/30，27π/30（- の場合）。 -/
theorem eq_of_cos_six_mul_eq_cos_three_pi_div_five {t : ℝ} (ht : t ∈ Icc 0 π)
    (h : cos (6 * t) = cos (3 * π / 5)) :
    t = 3 * π / 30 ∨ t = 7 * π / 30 ∨ t = 13 * π / 30 ∨ t = 17 * π / 30 ∨ t = 23 * π / 30 ∨
      t = 27 * π / 30 := by
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h.symm
  · have h1 : (-1 : ℝ) < k := by nlinarith [ht.1, pi_pos]
    have h2 : (k : ℝ) < 3 := by nlinarith [ht.2, pi_pos]
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 3 := by exact_mod_cast h2
    interval_cases k <;> push_cast at hk
    · left; linarith
    · right; right; left; linarith
    · right; right; right; right; left; linarith
  · have h1 : (0 : ℝ) < k := by nlinarith [ht.1, pi_pos]
    have h2 : (k : ℝ) < 4 := by nlinarith [ht.2, pi_pos]
    have h1' : 0 < k := by exact_mod_cast h1
    have h2' : k < 4 := by exact_mod_cast h2
    interval_cases k <;> push_cast at hk
    · right; left; linarith
    · right; right; right; left; linarith
    · right; right; right; right; right; linarith

/-- t = 3π/30，13π/30，23π/30，27π/30 のとき cos 5t ≧ 0（5t から 2π の整数倍を引くと
-π/2 以上 π/2 以下になる）。 -/
theorem cos_five_mul_nonneg {t : ℝ}
    (ht : t = 3 * π / 30 ∨ t = 13 * π / 30 ∨ t = 23 * π / 30 ∨ t = 27 * π / 30) :
    0 ≤ cos (5 * t) := by
  have hpi := pi_pos
  rcases ht with rfl | rfl | rfl | rfl
  · exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  · rw [show 5 * (13 * π / 30) = π / 6 + 2 * π by ring, Real.cos_add_two_pi]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  · rw [show 5 * (23 * π / 30) = -(π / 6) + 2 * π + 2 * π by ring, Real.cos_add_two_pi,
      Real.cos_add_two_pi]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  · rw [show 5 * (27 * π / 30) = π / 2 + 2 * π + 2 * π by ring, Real.cos_add_two_pi,
      Real.cos_add_two_pi]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)

/-- 点 B の座標は (-√3/2, cos(3π/5))。 -/
theorem B_eq {M B : ℝ × ℝ} (hM : IsM M) (hB : IsB M B) : B = (-√3 / 2, cos (3 * π / 5)) := by
  obtain ⟨⟨t, ht, -, -, -, h, -⟩, hx, -, hy⟩ := hB
  rw [snd_eq_of_isM hM] at hy
  subst h
  simp only [P] at hx hy ⊢
  -- y 座標に着目して t を絞り，x 座標が負であることから t = 7π/30，17π/30。
  rcases eq_of_cos_six_mul_eq_cos_three_pi_div_five ht hy with h | h | h | h | h | h
  · linarith [cos_five_mul_nonneg (Or.inl h)]
  · rw [cos_five_mul_eq (Or.inl h), hy]
  · linarith [cos_five_mul_nonneg (Or.inr (Or.inl h))]
  · rw [cos_five_mul_eq (Or.inr h), hy]
  · linarith [cos_five_mul_nonneg (Or.inr (Or.inr (Or.inl h)))]
  · linarith [cos_five_mul_nonneg (Or.inr (Or.inr (Or.inr h)))]

/-- 直線 AB の方程式：A(√3/2, (√5 + 1)/4)，B(-√3/2, 1/4 - √5/4) を通る直線は
y = (√15/6)x + 1/4。 -/
theorem line_eq :
    (line[ℝ, ((√3 / 2, (1 + √5) / 4) : ℝ × ℝ), (-√3 / 2, 1 / 4 - 1 / 4 * √5)] : Set (ℝ × ℝ)) =
      {p | p.2 = √15 / 6 * p.1 + 1 / 4} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  have h15 : √15 = √3 * √5 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  ext p
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq, mem_ofPred_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, h15]
    linear_combination (r * √5 / 6 - √5 / 12) * h3
  · intro h
    refine ⟨(√3 / 2 - p.1) / √3, ?_⟩
    simp only [AffineMap.lineMap_apply_module, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · field_simp
      ring
    · rw [h, h15]
      field_simp
      linear_combination (-8 * √5 * p.1) * h3

/-- (iv) 点 B の x 座標は -√3/2 で，直線 AB の方程式は y = (√15/6)x + 1/4。 -/
theorem part4 (M B : ℝ × ℝ) (hM : IsM M) (hB : IsB M B) :
    B.1 = -√3 / 2 ∧
      (line[ℝ, A, B] : Set (ℝ × ℝ)) = {p | p.2 = √15 / 6 * p.1 + 1 / 4} := by
  rw [B_eq hM hB, A_eq, Real.cos_pi_div_five, cos_three_pi_div_five]
  exact ⟨rfl, line_eq⟩

end NyushiMath.UEC.Y2025.InfoEng.Problem03
