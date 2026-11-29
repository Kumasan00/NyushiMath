module

public import Mathlib

/-!
# 三次曲線の接線（2026年度入試 理科 第4問 (1)(2)・文科 第4問 (2)(3)）

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Common/CubicTangents/README.md)

C 上の点はその x 座標で表す（原点 O は x = 0）。
-/

@[expose] public section

namespace TodaiMath.Y2026.Common.CubicTangents

open Real

/-- 曲線 C: y = x³ - kx。 -/
def curve (k x : ℝ) : ℝ := x ^ 3 - k * x

/-- C の x = t における接線の傾き 3t² - k。 -/
def slope (k t : ℝ) : ℝ := 3 * t ^ 2 - k

/-- C の x = t における接線。 -/
def tangent (k t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = slope k t * (X.1 - t) + curve k t}

/-- 傾き m₁, m₂ の2直線のなす角（0 以上 π/2 以下）。傾き m の直線の傾斜角は arctan m。 -/
noncomputable def lineAngle (m₁ m₂ : ℝ) : ℝ :=
  min |arctan m₁ - arctan m₂| (π - |arctan m₁ - arctan m₂|)

/-- 条件 (∗)：O, P, Q は相異なり，O, P, Q における接線はどの2本も交わり，なす角はすべて π/3。 -/
def Cond (k p q : ℝ) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧
    slope k 0 ≠ slope k p ∧ slope k 0 ≠ slope k q ∧ slope k p ≠ slope k q ∧
    lineAngle (slope k 0) (slope k p) = π / 3 ∧ lineAngle (slope k 0) (slope k q) = π / 3 ∧
    lineAngle (slope k p) (slope k q) = π / 3

/-- 傾きが増える順に並べたとき，なす角が π/3 なら傾斜角の差は π/3 または 2π/3。 -/
theorem lineAngle_eq_iff {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) :
    lineAngle m₁ m₂ = π / 3 ↔
      arctan m₂ - arctan m₁ = π / 3 ∨ arctan m₂ - arctan m₁ = 2 * π / 3 := by
  let d := arctan m₂ - arctan m₁
  have hd : arctan m₁ - arctan m₂ = -d := by dsimp [d]; ring
  rw [lineAngle, hd, abs_neg, abs_of_nonneg (sub_nonneg.mpr (arctan_mono hm))]
  change min d (π - d) = π / 3 ↔ d = π / 3 ∨ d = 2 * π / 3
  by_cases h : d ≤ π - d
  · rw [min_eq_left h]
    constructor
    · exact Or.inl
    · rintro (he | he)
      · exact he
      · linarith [pi_pos]
  · rw [min_eq_right (le_of_not_ge h)]
    constructor
    · intro he
      right
      linarith
    · rintro (he | he)
      · exact (h (by linarith [pi_pos])).elim
      · linarith

/-- 原点での傾きは，曲線上のどの点での傾き以下でもある。 -/
theorem slope_origin_le (k t : ℝ) : slope k 0 ≤ slope k t := by
  unfold slope
  nlinarith [sq_nonneg t]

/-- 原点での接線より大きい傾斜角 φ は，π/2 未満なら正の x 座標で実現する。 -/
theorem exists_slope_angle (k φ : ℝ)
    (h₀ : arctan (slope k 0) < φ) (h₁ : φ < π / 2) :
    ∃ t > 0, arctan (slope k t) = φ := by
  have ht : arctan (tan φ) = φ :=
    arctan_tan ((neg_pi_div_two_lt_arctan _).trans h₀) h₁
  have hlt : slope k 0 < tan φ := by
    apply arctan_lt_arctan_iff.mp
    rw [ht]
    exact h₀
  have hpos : 0 < (tan φ + k) / 3 := by
    norm_num [slope] at hlt
    linarith
  refine ⟨√((tan φ + k) / 3), sqrt_pos.2 hpos, ?_⟩
  have hs : slope k (√((tan φ + k) / 3)) = tan φ := by
    rw [slope, sq_sqrt hpos.le]
    ring
  rw [hs, ht]

/-- O, P, Q における接線で囲まれる三角形の面積 S。3本が1点で交わるときは 0。 -/
noncomputable def area (k p q : ℝ) : ℝ :=
  (MeasureTheory.volume (convexHull ℝ
    ((tangent k 0 ∩ tangent k p) ∪ (tangent k 0 ∩ tangent k q) ∪
      (tangent k p ∩ tangent k q)))).toReal

/-- 条件 (∗) を満たす点 P, Q が与える面積の集合。 -/
def areaValues (k : ℝ) : Set ℝ := {S | ∃ p q, Cond k p q ∧ area k p q = S}

/-- 理科 (1)・文科 (2)：条件 (∗) を満たす P, Q が存在する k の範囲は k > √3/3。 -/
theorem part1 (k : ℝ) : (∃ p q, Cond k p q) ↔ k ∈ Set.Ioi (√3 / 3) := by
  have hroot : (√(3 : ℝ))⁻¹ = √3 / 3 := by
    have hsq := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hne := (sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
    field_simp
    nlinarith
  have hthreshold : arctan (slope k 0) < -(π / 6) ↔ √3 / 3 < k := by
    rw [← arctan_inv_sqrt_three, ← arctan_neg, arctan_lt_arctan_iff, hroot]
    simp [slope]
  change (∃ p q, Cond k p q) ↔ √3 / 3 < k
  constructor
  · rintro ⟨p, q, _, _, _, _, _, hne, hp, hq, _⟩
    apply hthreshold.mp
    rcases (lineAngle_eq_iff (slope_origin_le k p)).mp hp with hp | hp
    · rcases (lineAngle_eq_iff (slope_origin_le k q)).mp hq with hq | hq
      · exact (hne (arctan_injective (by linarith))).elim
      · linarith [arctan_lt_pi_div_two (slope k q)]
    · linarith [arctan_lt_pi_div_two (slope k p)]
  · intro hk
    have hk' := hthreshold.mpr hk
    have hπ := pi_pos
    set α := arctan (slope k 0)
    obtain ⟨p, hp, hpα⟩ := exists_slope_angle k (α + π / 3) (by linarith) (by linarith)
    obtain ⟨q, hq, hqα⟩ := exists_slope_angle k (α + 2 * π / 3) (by linarith) (by linarith)
    have h₁ : slope k 0 < slope k p := arctan_lt_arctan_iff.mp (by linarith)
    have h₂ : slope k 0 < slope k q := arctan_lt_arctan_iff.mp (by linarith)
    have h₃ : slope k p < slope k q := arctan_lt_arctan_iff.mp (by linarith)
    refine ⟨p, q, hp.ne', hq.ne', fun h ↦ h₃.ne (congrArg (slope k) h), h₁.ne, h₂.ne, h₃.ne,
      (lineAngle_eq_iff h₁.le).mpr (Or.inl (by linarith)),
      (lineAngle_eq_iff h₂.le).mpr (Or.inr (by linarith)),
      (lineAngle_eq_iff h₃.le).mpr (Or.inl (by linarith))⟩

/-- 原点の接線となす角が π/3 となる接点の x 座標は，高々4個。 -/
theorem finite_angle_points (k : ℝ) : {t | lineAngle (slope k 0) (slope k t) = π / 3}.Finite := by
  let coordinate (d : ℝ) := √((tan (arctan (slope k 0) + d) + k) / 3)
  have hcoord {t d : ℝ} (h : arctan (slope k t) - arctan (slope k 0) = d) :
      t = coordinate d ∨ t = -coordinate d := by
    have hangle : arctan (slope k t) = arctan (slope k 0) + d := by linarith
    have htan := congrArg tan hangle
    rw [tan_arctan] at htan
    have hsq : (tan (arctan (slope k 0) + d) + k) / 3 = t ^ 2 := by
      change 3 * t ^ 2 - k = tan (arctan (slope k 0) + d) at htan
      linarith only [htan]
    dsimp only [coordinate]
    rw [hsq, sqrt_sq_eq_abs]
    exact (abs_choice t).imp Eq.symm (fun h ↦ by linarith)
  apply Set.Finite.subset
    (s := {coordinate (π / 3), -coordinate (π / 3), coordinate (2 * π / 3),
      -coordinate (2 * π / 3)})
  · simp
  · intro t ht
    rcases (lineAngle_eq_iff (slope_origin_le k t)).mp ht with h | h
    · rcases hcoord h with h | h <;> simp [h]
    · rcases hcoord h with h | h <;> simp [h]

/-- 条件 (∗) を満たす P, Q の組が有限なので，面積のとりうる値も有限。 -/
theorem finite_areaValues (k : ℝ) : (areaValues k).Finite := by
  have h := finite_angle_points k
  refine ((h.prod h).image (fun pq ↦ area k pq.1 pq.2)).subset ?_
  rintro S ⟨p, q, ⟨_, _, _, _, _, _, hp, hq, _⟩, rfl⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

/-- 許容されるすべての k に対し，面積 S は最大値と最小値をとる。 -/
theorem area_extrema (k : ℝ) (hk : √3 / 3 < k) :
    ∃ M m, IsGreatest (areaValues k) M ∧ IsLeast (areaValues k) m := by
  obtain ⟨p, q, hpq⟩ := (part1 k).2 hk
  have hne : (areaValues k).Nonempty := ⟨area k p q, p, q, hpq, rfl⟩
  have hc := (finite_areaValues k).isCompact
  obtain ⟨M, hM⟩ := hc.exists_isGreatest hne
  obtain ⟨m, hm⟩ := hc.exists_isLeast hne
  exact ⟨M, m, hM, hm⟩

/-- 理科 (2)・文科 (3)：S の最大値 M と最小値 m が M = 4m を満たすのは k = 5√3/12。 -/
theorem part2 (k : ℝ) (hk : √3 / 3 < k) :
    (∃ M m, IsGreatest (areaValues k) M ∧ IsLeast (areaValues k) m ∧ M = 4 * m) ↔
      k = 5 * √3 / 12 := by
  sorry

end TodaiMath.Y2026.Common.CubicTangents
