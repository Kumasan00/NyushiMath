module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Triangle

/-!
# 三次曲線の接線（東京大学 2026年度入試 理科 第4問 (1)(2)・文科 第4問 (2)(3)）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2026/Common/CubicTangents/README.md)

C 上の点はその x 座標で表す（原点 O は x = 0）。
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2026.Common.CubicTangents

open Real

/-- 曲線 C: y = x³ - kx。 -/
def curve (k x : ℝ) : ℝ := x ^ 3 - k * x

/-- C の x = t における接線の傾き（微分係数）。 -/
noncomputable def slope (k t : ℝ) : ℝ := deriv (curve k) t

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- C の x = t における接線：点 (t, f(t)) を通り傾き f'(t) の直線。 -/
def tangent (k t : ℝ) : Set Plane := {X | X 1 = slope k t * (X 0 - t) + curve k t}

/-- C の x = t における接線の方向ベクトル (1, f'(t))。 -/
noncomputable def dir (k t : ℝ) : Plane := !₂[1, slope k t]

/-- 方向ベクトルが u, v の2直線のなす角（0 以上 π/2 以下）：u, v のなす角 θ（0 ≤ θ ≤ π）を，
π/2 を超えるときは π - θ に折り返したもの。 -/
noncomputable def lineAngle (u v : Plane) : ℝ :=
  min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v)

/-- 条件 (∗)：O, P, Q は相異なり，O, P, Q における接線はどの2本も交わり，なす角はすべて π/3。 -/
def Cond (k p q : ℝ) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧
    (tangent k 0 ∩ tangent k p).Nonempty ∧ (tangent k 0 ∩ tangent k q).Nonempty ∧
    (tangent k p ∩ tangent k q).Nonempty ∧
    lineAngle (dir k 0) (dir k p) = π / 3 ∧ lineAngle (dir k 0) (dir k q) = π / 3 ∧
    lineAngle (dir k p) (dir k q) = π / 3

/-- 傾き m₁, m₂ の2直線のなす角を傾斜角 arctan m₁, arctan m₂ で表したもの。 -/
noncomputable def slopeAngle (m₁ m₂ : ℝ) : ℝ :=
  min |arctan m₁ - arctan m₂| (π - |arctan m₁ - arctan m₂|)

/-- 方向ベクトル (1, a), (1, b) のなす角は，傾斜角の差の絶対値 |arctan a - arctan b|：
cos(arctan a - arctan b) = (1 + ab)/(√(1 + a²)√(1 + b²)) で，差は -π と π の間にある。 -/
theorem angle_dir (a b : ℝ) :
    InnerProductGeometry.angle (!₂[1, a] : Plane) !₂[1, b] = |arctan a - arctan b| := by
  have hin : inner ℝ (!₂[1, a] : Plane) !₂[1, b] = 1 + a * b := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  have hn (c : ℝ) : ‖(!₂[1, c] : Plane)‖ = √(1 + c ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hcos : cos (arctan a - arctan b) = (1 + a * b) / (√(1 + a ^ 2) * √(1 + b ^ 2)) := by
    rw [cos_sub, cos_arctan, cos_arctan, sin_arctan, sin_arctan]
    field_simp
  have hπ : |arctan a - arctan b| ≤ π := by
    rw [abs_le]
    constructor <;> linarith [neg_pi_div_two_lt_arctan a, arctan_lt_pi_div_two a,
      neg_pi_div_two_lt_arctan b, arctan_lt_pi_div_two b]
  rw [InnerProductGeometry.angle, hin, hn, hn, ← hcos, ← cos_abs, arccos_cos (abs_nonneg _) hπ]

/-- 接線のなす角は，傾きで書いたなす角 `slopeAngle` に等しい。 -/
theorem lineAngle_dir (k s t : ℝ) :
    lineAngle (dir k s) (dir k t) = slopeAngle (slope k s) (slope k t) := by
  rw [lineAngle, dir, dir, angle_dir, slopeAngle]

/-- 接線の傾きは 3t² - k。 -/
theorem slope_eq (k t : ℝ) : slope k t = 3 * t ^ 2 - k := by
  have h := (hasDerivAt_pow 3 t).sub ((hasDerivAt_id t).const_mul k)
  rw [slope, show curve k = (fun x ↦ x ^ 3) - fun y ↦ k * id y from rfl, h.deriv]
  norm_num

/-- 傾きの異なる2接線は交わる。 -/
theorem inter_nonempty {k s t : ℝ} (h : slope k s ≠ slope k t) :
    (tangent k s ∩ tangent k t).Nonempty := by
  have hd : slope k s - slope k t ≠ 0 := sub_ne_zero.2 h
  set x := (slope k s * s - curve k s - (slope k t * t - curve k t)) / (slope k s - slope k t)
  have hx : x * (slope k s - slope k t) =
      slope k s * s - curve k s - (slope k t * t - curve k t) := div_mul_cancel₀ _ hd
  refine ⟨!₂[x, slope k s * (x - s) + curve k s], ?_, ?_⟩ <;>
    simp only [tangent, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  linear_combination hx

/-- なす角が π/3 の2直線の傾きは異なる。 -/
theorem ne_of_slopeAngle {m₁ m₂ : ℝ} (h : slopeAngle m₁ m₂ = π / 3) : m₁ ≠ m₂ := by
  rintro rfl
  rw [slopeAngle, sub_self, abs_zero, sub_zero, min_eq_left pi_pos.le] at h
  linarith [pi_pos]

/-- 傾きが増える順に並べたとき，なす角が π/3 なら傾斜角の差は π/3 または 2π/3。 -/
theorem slopeAngle_eq_iff {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) :
    slopeAngle m₁ m₂ = π / 3 ↔
      arctan m₂ - arctan m₁ = π / 3 ∨ arctan m₂ - arctan m₁ = 2 * π / 3 := by
  let d := arctan m₂ - arctan m₁
  have hd : arctan m₁ - arctan m₂ = -d := by dsimp [d]; ring
  rw [slopeAngle, hd, abs_neg, abs_of_nonneg (sub_nonneg.mpr (arctan_mono hm))]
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
  rw [slope_eq, slope_eq]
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
    norm_num [slope_eq] at hlt
    linarith
  refine ⟨√((tan φ + k) / 3), sqrt_pos.2 hpos, ?_⟩
  have hs : slope k (√((tan φ + k) / 3)) = tan φ := by
    rw [slope_eq, sq_sqrt hpos.le]
    ring
  rw [hs, ht]

/-- O, P, Q における3本の接線の和集合。 -/
def tangents (k p q : ℝ) : Set Plane := tangent k 0 ∪ tangent k p ∪ tangent k q

/-- O, P, Q における3本の接線によって囲まれる部分：3本の接線上にない点のうち，
3本の接線の和集合の補集合で属する連結成分が有界なもの全体の閉包（囲まれた部分は境界を含む）。 -/
def enclosed (k p q : ℝ) : Set Plane :=
  closure {X | X ∉ tangents k p q ∧
    Bornology.IsBounded (connectedComponentIn (tangents k p q)ᶜ X)}

/-- O, P, Q における接線によって囲まれる三角形の面積 S。3本が1点で交わるときは，囲まれる部分が
空なので S = 0。 -/
noncomputable def area (k p q : ℝ) : ℝ := (MeasureTheory.volume (enclosed k p q)).toReal

/-- 条件 (∗) を満たす点 P, Q が与える面積の集合。 -/
def areaValues (k : ℝ) : Set ℝ := {S | ∃ p q, Cond k p q ∧ area k p q = S}

/-- 理科 (2)・文科 (3) の対象：S の最大値 M と最小値 m が M = 4m を満たす。 -/
def MaxEqFourMin (k : ℝ) : Prop :=
  ∃ M m, IsGreatest (areaValues k) M ∧ IsLeast (areaValues k) m ∧ M = 4 * m

/-- 理科 (1)・文科 (2)：条件 (∗) を満たす P, Q が存在する k の範囲は k > √3/3。 -/
theorem part1 (k : ℝ) : (∃ p q, Cond k p q) ↔ k ∈ Set.Ioi (√3 / 3) := by
  have hroot : (√(3 : ℝ))⁻¹ = √3 / 3 := by
    have hsq := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hne := (sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
    field_simp
    nlinarith
  have hthreshold : arctan (slope k 0) < -(π / 6) ↔ √3 / 3 < k := by
    rw [← arctan_inv_sqrt_three, ← arctan_neg, arctan_lt_arctan_iff, hroot]
    simp [slope_eq]
  change (∃ p q, Cond k p q) ↔ √3 / 3 < k
  constructor
  · rintro ⟨p, q, _, _, _, _, _, _, hp, hq, hpq⟩
    rw [lineAngle_dir] at hp hq hpq
    have hne := ne_of_slopeAngle hpq
    apply hthreshold.mp
    rcases (slopeAngle_eq_iff (slope_origin_le k p)).mp hp with hp | hp
    · rcases (slopeAngle_eq_iff (slope_origin_le k q)).mp hq with hq | hq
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
    refine ⟨p, q, hp.ne', hq.ne', fun h ↦ h₃.ne (congrArg (slope k) h), inter_nonempty h₁.ne,
      inter_nonempty h₂.ne, inter_nonempty h₃.ne,
      (lineAngle_dir k 0 p).trans ((slopeAngle_eq_iff h₁.le).mpr (Or.inl (by linarith))),
      (lineAngle_dir k 0 q).trans ((slopeAngle_eq_iff h₂.le).mpr (Or.inr (by linarith))),
      (lineAngle_dir k p q).trans ((slopeAngle_eq_iff h₃.le).mpr (Or.inl (by linarith)))⟩

/-- 原点の接線となす角が π/3 となる接点の x 座標は，高々4個。 -/
theorem finite_angle_points (k : ℝ) : {t | slopeAngle (slope k 0) (slope k t) = π / 3}.Finite := by
  let coordinate (d : ℝ) := √((tan (arctan (slope k 0) + d) + k) / 3)
  have hcoord {t d : ℝ} (h : arctan (slope k t) - arctan (slope k 0) = d) :
      t = coordinate d ∨ t = -coordinate d := by
    have hangle : arctan (slope k t) = arctan (slope k 0) + d := by linarith
    have htan := congrArg tan hangle
    rw [tan_arctan] at htan
    have hsq : (tan (arctan (slope k 0) + d) + k) / 3 = t ^ 2 := by
      rw [slope_eq] at htan
      linarith only [htan]
    dsimp only [coordinate]
    rw [hsq, sqrt_sq_eq_abs]
    exact (abs_choice t).imp Eq.symm (fun h ↦ by linarith)
  apply Set.Finite.subset
    (s := {coordinate (π / 3), -coordinate (π / 3), coordinate (2 * π / 3),
      -coordinate (2 * π / 3)})
  · simp
  · intro t ht
    rcases (slopeAngle_eq_iff (slope_origin_le k t)).mp ht with h | h
    · rcases hcoord h with h | h <;> simp [h]
    · rcases hcoord h with h | h <;> simp [h]

/-- 条件 (∗) を満たす P, Q の組が有限なので，面積のとりうる値も有限。 -/
theorem finite_areaValues (k : ℝ) : (areaValues k).Finite := by
  have h := finite_angle_points k
  refine ((h.prod h).image (fun pq ↦ area k pq.1 pq.2)).subset ?_
  rintro S ⟨p, q, ⟨_, _, _, _, _, _, hp, hq, _⟩, rfl⟩
  exact ⟨(p, q), ⟨(lineAngle_dir k 0 p).symm.trans hp, (lineAngle_dir k 0 q).symm.trans hq⟩, rfl⟩

/-- 許容されるすべての k に対し，面積 S は最大値と最小値をとる。 -/
theorem area_extrema (k : ℝ) (hk : √3 / 3 < k) :
    ∃ M m, IsGreatest (areaValues k) M ∧ IsLeast (areaValues k) m := by
  obtain ⟨p, q, hpq⟩ := (part1 k).2 hk
  have hne : (areaValues k).Nonempty := ⟨area k p q, p, q, hpq, rfl⟩
  have hc := (finite_areaValues k).isCompact
  obtain ⟨M, hM⟩ := hc.exists_isGreatest hne
  obtain ⟨m, hm⟩ := hc.exists_isLeast hne
  exact ⟨M, m, hM, hm⟩

/-! ### 条件 (∗) の言い換え

k > √3/3 のとき，O での接線の傾斜角を α = arctan(-k) とすると，P, Q での接線の傾斜角は
α + π/3, α + 2π/3 である。その傾きは t₁ = (√3 - k)/(1 + √3k), t₂ = (√3 + k)/(√3k - 1)。 -/

/-- 傾斜角 α + π/3 の傾き。 -/
noncomputable def t₁ (k : ℝ) : ℝ := (√3 - k) / (1 + √3 * k)

/-- 傾斜角 α + 2π/3 の傾き。 -/
noncomputable def t₂ (k : ℝ) : ℝ := (√3 + k) / (√3 * k - 1)

/-- √3 · √3 = 3。 -/
theorem sqrt_three_mul_self : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- √3 > 0。 -/
theorem sqrt_three_pos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)

/-- k > √3/3 ⟺ √3 k > 1。 -/
theorem one_lt_sqrt_three_mul {k : ℝ} (hk : √3 / 3 < k) : 1 < √3 * k := by
  nlinarith [sqrt_three_mul_self, sqrt_three_pos]

/-- arctan t₁ = arctan(-k) + π/3（加法定理）。 -/
theorem arctan_t₁ {k : ℝ} (hk : 0 < k) : arctan (t₁ k) = arctan (-k) + π / 3 := by
  have h1 : 0 < 1 + √3 * k := by nlinarith [sqrt_three_pos]
  rw [← arctan_sqrt_three, arctan_add (by nlinarith [sqrt_three_pos]), t₁]
  congr 1
  ring

/-- arctan t₂ = arctan(-k) + 2π/3（arctan(1/k) = π/2 - arctan k と加法定理）。 -/
theorem arctan_t₂ {k : ℝ} (hk : √3 / 3 < k) : arctan (t₂ k) = arctan (-k) + 2 * π / 3 := by
  have hk1 := one_lt_sqrt_three_mul hk
  have hk0 : 0 < k := by nlinarith [sqrt_three_pos]
  have hs := sqrt_three_pos
  have h : arctan k⁻¹ + arctan (√3)⁻¹ = arctan (t₂ k) := by
    rw [arctan_add (by rw [← mul_inv]; exact inv_lt_one_of_one_lt₀ (by linarith)), t₂]
    congr 1
    field_simp
  rw [← h, arctan_inv_of_pos hk0, arctan_inv_sqrt_three, arctan_neg]
  ring

/-- t₁ + k = √3(1 + k²)/(1 + √3k)。 -/
theorem t₁_add {k : ℝ} (hk : 0 < k) : t₁ k + k = √3 * (1 + k ^ 2) / (1 + √3 * k) := by
  have : 0 < 1 + √3 * k := by nlinarith [sqrt_three_pos]
  rw [t₁]
  field_simp
  ring

/-- t₂ + k = √3(1 + k²)/(√3k - 1)。 -/
theorem t₂_add {k : ℝ} (hk : √3 / 3 < k) : t₂ k + k = √3 * (1 + k ^ 2) / (√3 * k - 1) := by
  have : 0 < √3 * k - 1 := by linarith [one_lt_sqrt_three_mul hk]
  rw [t₂]
  field_simp
  ring

/-- -k < t₁ < t₂：t₁ + k = √3(1 + k²)/(1 + √3k)，t₂ + k = √3(1 + k²)/(√3k - 1) で，
分母は 0 < √3k - 1 < 1 + √3k。 -/
theorem t_lt {k : ℝ} (hk : √3 / 3 < k) : -k < t₁ k ∧ t₁ k < t₂ k := by
  have hk0 : 0 < k := by nlinarith [sqrt_three_pos]
  have h₂ : 0 < √3 * k - 1 := by linarith [one_lt_sqrt_three_mul hk]
  have hc : 0 < √3 * (1 + k ^ 2) := by have := sqrt_three_pos; positivity
  have e₁ := t₁_add hk0
  have e₂ := t₂_add hk
  have h₁ : 0 < √3 * (1 + k ^ 2) / (1 + √3 * k) := div_pos hc (by linarith)
  have hlt : √3 * (1 + k ^ 2) / (1 + √3 * k) < √3 * (1 + k ^ 2) / (√3 * k - 1) :=
    div_lt_div_of_pos_left hc h₂ (by linarith)
  constructor <;> linarith

/-- なす角は対称。 -/
theorem slopeAngle_comm (m₁ m₂ : ℝ) : slopeAngle m₁ m₂ = slopeAngle m₂ m₁ := by
  rw [slopeAngle, slopeAngle, abs_sub_comm]

/-- O での接線となす角が π/3 であることは，傾きが t₁ か t₂ であることと同値。 -/
theorem angle_iff {k : ℝ} (hk : √3 / 3 < k) (t : ℝ) :
    lineAngle (dir k 0) (dir k t) = π / 3 ↔ slope k t = t₁ k ∨ slope k t = t₂ k := by
  have hk0 : 0 < k := by nlinarith [sqrt_three_pos]
  have h0 : slope k 0 = -k := by simp [slope_eq]
  have e₁ : slope k t = t₁ k ↔ arctan (slope k t) = arctan (t₁ k) := arctan_injective.eq_iff.symm
  have e₂ : slope k t = t₂ k ↔ arctan (slope k t) = arctan (t₂ k) := arctan_injective.eq_iff.symm
  rw [lineAngle_dir, slopeAngle_eq_iff (slope_origin_le k t), h0, e₁, e₂, arctan_t₁ hk0,
    arctan_t₂ hk]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

/-- k > √3/3 のとき，条件 (∗) は P, Q での傾きが t₁, t₂（順不同）であることと同値。 -/
theorem cond_iff {k : ℝ} (hk : √3 / 3 < k) (p q : ℝ) :
    Cond k p q ↔ (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k) := by
  have hk0 : 0 < k := by nlinarith [sqrt_three_pos]
  obtain ⟨h₀₁, h₁₂⟩ := t_lt hk
  have h0 : slope k 0 = -k := by simp [slope_eq]
  constructor
  · rintro ⟨-, -, -, -, -, -, hp, hq, hpq⟩
    replace hpq := ne_of_slopeAngle ((lineAngle_dir k p q).symm.trans hpq)
    rcases (angle_iff hk p).1 hp with hp | hp <;> rcases (angle_iff hk q).1 hq with hq | hq
    · exact (hpq (hp.trans hq.symm)).elim
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hp, hq⟩
    · exact (hpq (hp.trans hq.symm)).elim
  · -- t₁, t₂ の接線のなす角も π/3
    have h₁₂' : slopeAngle (t₁ k) (t₂ k) = π / 3 :=
      (slopeAngle_eq_iff h₁₂.le).2 (Or.inl (by rw [arctan_t₁ hk0, arctan_t₂ hk]; ring))
    have hne {t : ℝ} (h : slope k t ≠ -k) : t ≠ 0 := by rintro rfl; exact h h0
    rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · have hp' : slope k p ≠ -k := by rw [hp]; exact h₀₁.ne'
      have hq' : slope k q ≠ -k := by rw [hq]; linarith
      have hpq : slope k p ≠ slope k q := by rw [hp, hq]; exact h₁₂.ne
      refine ⟨hne hp', hne hq', fun h ↦ hpq (h ▸ rfl), inter_nonempty (h0 ▸ hp'.symm),
        inter_nonempty (h0 ▸ hq'.symm), inter_nonempty hpq,
        (angle_iff hk p).2 (Or.inl hp), (angle_iff hk q).2 (Or.inr hq),
        by rw [lineAngle_dir, hp, hq]; exact h₁₂'⟩
    · have hp' : slope k p ≠ -k := by rw [hp]; linarith
      have hq' : slope k q ≠ -k := by rw [hq]; exact h₀₁.ne'
      have hpq : slope k p ≠ slope k q := by rw [hp, hq]; exact h₁₂.ne'
      refine ⟨hne hp', hne hq', fun h ↦ hpq (h ▸ rfl), inter_nonempty (h0 ▸ hp'.symm),
        inter_nonempty (h0 ▸ hq'.symm), inter_nonempty hpq,
        (angle_iff hk p).2 (Or.inr hp), (angle_iff hk q).2 (Or.inl hq), ?_⟩
      rw [lineAngle_dir, hp, hq, slopeAngle_comm]
      exact h₁₂'

/-! ### 接線の交点と面積 S -/

/-- 接線を `ℝ × ℝ` の点集合として書いたもの：点 (x, y) で y = f'(t)(x - t) + f(t)。 -/
def tangentXY (k t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = slope k t * (X.1 - t) + curve k t}

/-- 平面の点 (x, y) を `ℝ × ℝ` の元 (x, y) とみなすと，接線は `tangentXY`。 -/
theorem preimage_tangent (k t : ℝ) :
    (fun X : ℝ × ℝ ↦ !₂[X.1, X.2]) ⁻¹' tangent k t = tangentXY k t := by
  ext X
  simp [tangent, tangentXY]

/-- 接点の x 座標が s, t の2接線の交点（s² ≠ t² のとき）。 -/
noncomputable def interPt (k s t : ℝ) : ℝ × ℝ :=
  (2 * (s ^ 2 + s * t + t ^ 2) / (3 * (s + t)),
    slope k s * (2 * (s ^ 2 + s * t + t ^ 2) / (3 * (s + t))) - 2 * s ^ 3)

/-- 傾きの異なる2接線はただ1点で交わる。 -/
theorem tangent_inter {k s t : ℝ} (h : s ^ 2 ≠ t ^ 2) :
    tangentXY k s ∩ tangentXY k t = {interPt k s t} := by
  have hst : s + t ≠ 0 := fun h' ↦ h (by rw [show t = -s by linarith]; ring)
  have hst' : s - t ≠ 0 := fun h' ↦ h (by rw [show t = s by linarith])
  ext ⟨x, y⟩
  simp only [tangentXY, slope_eq, curve, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, interPt, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    -- 2式の差から 3(s - t)(s + t) x = 2(s - t)(s² + st + t²)
    have hx : x = 2 * (s ^ 2 + s * t + t ^ 2) / (3 * (s + t)) := by
      rw [eq_div_iff (by positivity)]
      apply mul_left_cancel₀ hst'
      linear_combination h₂ - h₁
    refine ⟨hx, ?_⟩
    rw [← hx, h₁]
    ring
  · rintro ⟨rfl, rfl⟩
    constructor
    · ring
    · field_simp
      ring

/-- 接線 y = m(x - t) + f(t) を ax + by = c の形に書くと，-mx + y = f(t) - mt。 -/
theorem tangent_eq_setOf (k t : ℝ) :
    tangentXY k t = {X | -slope k t * X.1 + 1 * X.2 = curve k t - slope k t * t} := by
  ext X
  simp only [tangentXY, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- s² ≠ t² のとき，交点 interPt k s t は x = t における接線上にある。 -/
theorem interPt_mem_right {k s t : ℝ} (h : s ^ 2 ≠ t ^ 2) :
    -slope k t * (interPt k s t).1 + 1 * (interPt k s t).2 = curve k t - slope k t * t := by
  have hmem : interPt k s t ∈ tangentXY k s ∩ tangentXY k t := by rw [tangent_inter h]; rfl
  have := hmem.2
  rwa [tangent_eq_setOf] at this

/-- s² ≠ t² のとき，交点 interPt k s t は x = s における接線上にある。 -/
theorem interPt_mem_left {k s t : ℝ} (h : s ^ 2 ≠ t ^ 2) :
    -slope k s * (interPt k s t).1 + 1 * (interPt k s t).2 = curve k s - slope k s * s := by
  have hmem : interPt k s t ∈ tangentXY k s ∩ tangentXY k t := by rw [tangent_inter h]; rfl
  have := hmem.1
  rwa [tangent_eq_setOf] at this

/-- 傾きの異なる3本の接線で囲まれる部分の面積は，3交点の凸包の面積（3本が1点で交わるときは
どちらも 0）。 -/
theorem volume_enclosed {k p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ^ 2 ≠ q ^ 2) :
    MeasureTheory.volume (enclosed k p q) =
      MeasureTheory.volume (convexHull ℝ {interPt k p q, interPt k 0 p, interPt k 0 q}) := by
  -- 3本の接線（O, Q, P の順）は，傾き 3t² - k がどの2本も異なるので，どの2本も交わる
  have h0p : (0 : ℝ) ^ 2 ≠ p ^ 2 := by rw [zero_pow two_ne_zero]; exact (pow_ne_zero 2 hp).symm
  have h0q : (0 : ℝ) ^ 2 ≠ q ^ 2 := by rw [zero_pow two_ne_zero]; exact (pow_ne_zero 2 hq).symm
  have hne {s t : ℝ} (h : s ^ 2 ≠ t ^ 2) : -slope k s * 1 ≠ -slope k t * 1 := by
    rw [slope_eq, slope_eq]
    intro h'
    exact h (by linarith)
  have hS : (fun X : ℝ × ℝ ↦ !₂[X.1, X.2]) ⁻¹' tangents k p q =
      {X | -slope k 0 * X.1 + 1 * X.2 = curve k 0 - slope k 0 * 0} ∪
      {X | -slope k q * X.1 + 1 * X.2 = curve k q - slope k q * q} ∪
      {X | -slope k p * X.1 + 1 * X.2 = curve k p - slope k p * p} := by
    rw [tangents, Set.preimage_union, Set.preimage_union, preimage_tangent, preimage_tangent,
      preimage_tangent, tangent_eq_setOf, tangent_eq_setOf, tangent_eq_setOf, Set.union_right_comm]
  rw [← NyushiMath.volume_preimage_toLp_fin_two, enclosed,
    NyushiMath.preimage_toLp_fin_two_closure_enclosed]
  exact NyushiMath.volume_closure_enclosed_three_lines (hne h0q) (hne h0p) (hne hpq.symm) hS
    (interPt_mem_right hpq) (interPt_mem_left hpq) (interPt_mem_left h0p)
    (interPt_mem_right h0p) (interPt_mem_left h0q) (interPt_mem_right h0q)

/-- 原点での接線 y = -kx と x = t（t ≠ 0）における接線の交点は (2t/3, -2kt/3)：
2式を連立すると 3t²x = 2t³ で，x = 2t/3。 -/
theorem interPt_zero {k t : ℝ} (ht : t ≠ 0) : interPt k 0 t = (2 * t / 3, -k * (2 * t / 3)) := by
  have hx : 2 * (0 ^ 2 + 0 * t + t ^ 2) / (3 * (0 + t)) = 2 * t / 3 := by
    rw [div_eq_div_iff (mul_ne_zero three_ne_zero (by rwa [zero_add])) three_ne_zero]
    ring
  simp only [interPt, slope_eq, hx]
  ring_nf

/-- 2接線の交点は，2本の順によらない。 -/
theorem interPt_comm {k s t : ℝ} (h : s ^ 2 ≠ t ^ 2) : interPt k s t = interPt k t s := by
  have h' := tangent_inter (k := k) h
  rw [Set.inter_comm, tangent_inter h.symm] at h'
  exact (Set.singleton_eq_singleton_iff.1 h').symm

/-- 原点での接線と x = t における接線の交点 (2t/3, -2kt/3) を平面の点とみたもの。 -/
noncomputable def interO (k t : ℝ) : Plane := !₂[2 * t / 3, -k * (2 * t / 3)]

/-- 平面の2点 (x₁, y₁), (x₂, y₂) の距離の2乗は (x₁ - x₂)² + (y₁ - y₂)²。 -/
theorem dist_sq_mk (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : Plane) !₂[x₂, y₂] ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp

/-- 原点での接線上の2交点 (2s/3, -2ks/3), (2t/3, -2kt/3) の距離は (2/3)√(1 + k²)|s - t|：
その2乗は (4/9)(1 + k²)(s - t)²。 -/
theorem dist_interO_sq (k s t : ℝ) :
    dist (interO k s) (interO k t) ^ 2 = 4 / 9 * (1 + k ^ 2) * (s - t) ^ 2 := by
  rw [interO, interO, dist_sq_mk]
  ring

/-- 接点の x 座標が s, t の2接線の交点 Z と，原点での接線上の点 (2s/3, -2ks/3) との距離の2乗は
(2t²/(3(s + t)))²(1 + f'(s)²)：2点はともに x = s の接線上にあり，x 座標の差は 2t²/(3(s + t))。 -/
theorem dist_interPt_interO_sq {k s t : ℝ} (h : s ^ 2 ≠ t ^ 2) :
    dist (!₂[(interPt k s t).1, (interPt k s t).2] : Plane) (interO k s) ^ 2 =
      (2 * t ^ 2 / (3 * (s + t))) ^ 2 * (1 + slope k s ^ 2) := by
  have hst : s + t ≠ 0 := fun h' ↦ h (by rw [show t = -s by linarith]; ring)
  rw [interO, dist_sq_mk]
  simp only [interPt, slope_eq]
  field_simp
  ring

/-- t⁴(1 + f'(s)²) = (1 + k²)(s² - t²)² なら (2t²/(3(s + t)))²(1 + f'(s)²) = (4/9)(1 + k²)(s - t)²。 -/
theorem side_sq {k s t : ℝ} (hst : s + t ≠ 0)
    (h : t ^ 4 * (1 + slope k s ^ 2) = (1 + k ^ 2) * (s ^ 2 - t ^ 2) ^ 2) :
    (2 * t ^ 2 / (3 * (s + t))) ^ 2 * (1 + slope k s ^ 2) = 4 / 9 * (1 + k ^ 2) * (s - t) ^ 2 := by
  calc (2 * t ^ 2 / (3 * (s + t))) ^ 2 * (1 + slope k s ^ 2)
      = 4 / 9 * (t ^ 4 * (1 + slope k s ^ 2)) / (s + t) ^ 2 := by
        field_simp
        ring
    _ = 4 / 9 * (1 + k ^ 2) * (s - t) ^ 2 * (s + t) ^ 2 / (s + t) ^ 2 := by rw [h]; ring
    _ = 4 / 9 * (1 + k ^ 2) * (s - t) ^ 2 := mul_div_cancel_right₀ _ (pow_ne_zero 2 hst)

/-- q² = 9p²（すなわち (t₂ + k)/3 = 9 (t₁ + k)/3）となるのは k = 5√3/12 のときに限る。 -/
theorem nine_iff {k : ℝ} (hk : √3 / 3 < k) :
    (t₂ k + k) / 3 = 9 * ((t₁ k + k) / 3) ↔ k = 5 * √3 / 12 := by
  have hk0 : 0 < k := by nlinarith [sqrt_three_pos]
  have h₁ : 0 < 1 + √3 * k := by nlinarith [sqrt_three_pos]
  have h₂ : 0 < √3 * k - 1 := by linarith [one_lt_sqrt_three_mul hk]
  have hc : 0 < √3 * (1 + k ^ 2) := by have := sqrt_three_pos; positivity
  rw [t₁_add hk0, t₂_add hk]
  -- 共通因子 √3(1 + k²) を払うと 1 + √3k = 9(√3k - 1)
  have key : (√3 * (1 + k ^ 2) / (√3 * k - 1)) / 3 = 9 * (√3 * (1 + k ^ 2) / (1 + √3 * k) / 3) ↔
      1 + √3 * k = 9 * (√3 * k - 1) := by
    rw [div_div, div_div, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    constructor
    · intro h
      apply mul_left_cancel₀ (show 3 * (√3 * (1 + k ^ 2)) ≠ 0 by positivity)
      linear_combination h
    · intro h
      linear_combination 3 * (√3 * (1 + k ^ 2)) * h
  rw [key]
  constructor
  · intro h
    linear_combination (√3 / 24) * (-h) - (k / 3) * sqrt_three_mul_self
  · rintro rfl
    linear_combination (-10 / 3) * sqrt_three_mul_self


/-! ### 面積のとりうる値

p² = a, q² = b（または逆）で a = (t₁ + k)/3 < b = (t₂ + k)/3。α = √a, β = √b とおく。
3本の接線で囲まれる三角形は，O での接線上の2交点 (2p/3, -2kp/3), (2q/3, -2kq/3) を結ぶ線分を
1辺とする正三角形で，1辺は (2/3)√(1 + k²)|p - q|，面積は S = (√3/9)(1 + k²)(p - q)²。
|p - q| は β - α か β + α。 -/

/-- 傾き t₁ の接点の x 座標の2乗 a = (t₁ + k)/3。 -/
noncomputable def sqA (k : ℝ) : ℝ := (t₁ k + k) / 3

/-- 傾き t₂ の接点の x 座標の2乗 b = (t₂ + k)/3。 -/
noncomputable def sqB (k : ℝ) : ℝ := (t₂ k + k) / 3


/-- 0 < a < b，0 < √a < √b。 -/
theorem sq_facts {k : ℝ} (hk : √3 / 3 < k) :
    0 < sqA k ∧ sqA k < sqB k ∧ 0 < √(sqA k) ∧ √(sqA k) < √(sqB k) := by
  obtain ⟨h₀₁, h₁₂⟩ := t_lt hk
  have ha : 0 < sqA k := by rw [sqA]; linarith
  have hab : sqA k < sqB k := by rw [sqA, sqB]; linarith
  exact ⟨ha, hab, Real.sqrt_pos.2 ha, Real.sqrt_lt_sqrt ha.le hab⟩

/-- 接線の傾きが c ⟺ 接点の x 座標の2乗が (c + k)/3。 -/
theorem slope_eq_iff (k t c : ℝ) : slope k t = c ↔ t ^ 2 = (c + k) / 3 := by
  rw [slope_eq]
  constructor <;> intro h <;> linarith

/-- P, Q での傾きが t₁, t₂（順不同）なら，p², q² は a, b（順不同）。 -/
theorem sq_of_slopes {k p q : ℝ}
    (hs : (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    (p ^ 2 = sqA k ∧ q ^ 2 = sqB k) ∨ (p ^ 2 = sqB k ∧ q ^ 2 = sqA k) := by
  rwa [slope_eq_iff, slope_eq_iff, slope_eq_iff, slope_eq_iff] at hs

/-- p² = a，q² = b なら P, Q での傾きは t₁, t₂。 -/
theorem slopes_of_sq {k p q : ℝ} (hp : p ^ 2 = sqA k) (hq : q ^ 2 = sqB k) :
    (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k) :=
  Or.inl ⟨(slope_eq_iff _ _ _).2 hp, (slope_eq_iff _ _ _).2 hq⟩

/-- P, Q での傾きが t₁, t₂（順不同）なら p ≠ 0，q ≠ 0，p² ≠ q²：p², q² は 0 < a < b の a, b。 -/
theorem ne_of_slopes {k p q : ℝ} (hk : √3 / 3 < k)
    (hs : (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    p ≠ 0 ∧ q ≠ 0 ∧ p ^ 2 ≠ q ^ 2 := by
  obtain ⟨ha, hab, -, -⟩ := sq_facts hk
  rcases sq_of_slopes hs with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> nlinarith

/-- b²(1 + t₁²) = a²(1 + t₂²) = (1 + k²)(b - a)²。 -/
theorem equilateral_identity {k : ℝ} (hk : √3 / 3 < k) :
    sqB k ^ 2 * (1 + t₁ k ^ 2) = (1 + k ^ 2) * (sqB k - sqA k) ^ 2 ∧
      sqA k ^ 2 * (1 + t₂ k ^ 2) = (1 + k ^ 2) * (sqB k - sqA k) ^ 2 := by
  have hk0 : 0 < k := by nlinarith [sqrt_three_pos]
  have h₁ : 0 < 1 + √3 * k := by nlinarith [sqrt_three_pos]
  have h₂ : 0 < √3 * k - 1 := by linarith [one_lt_sqrt_three_mul hk]
  have hs := sqrt_three_mul_self
  rw [sqA, sqB, t₁_add hk0, t₂_add hk, t₁, t₂]
  constructor
  · field_simp
    linear_combination (1 + k ^ 2) * hs
  · field_simp
    linear_combination (1 + k ^ 2) * hs

/-- P, Q での傾きが t₁, t₂（順不同）のとき q⁴(1 + f'(p)²) = p⁴(1 + f'(q)²) = (1 + k²)(p² - q²)²。 -/
theorem equilateral_sq {k p q : ℝ} (hk : √3 / 3 < k)
    (hs : (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    q ^ 4 * (1 + slope k p ^ 2) = (1 + k ^ 2) * (p ^ 2 - q ^ 2) ^ 2 ∧
      p ^ 4 * (1 + slope k q ^ 2) = (1 + k ^ 2) * (p ^ 2 - q ^ 2) ^ 2 := by
  obtain ⟨e₁, e₂⟩ := equilateral_identity hk
  have h4 (x : ℝ) : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rcases hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have hp2 := (slope_eq_iff _ _ _).1 hp
    have hq2 := (slope_eq_iff _ _ _).1 hq
    rw [h4, h4, hp, hq, hp2, hq2, ← sqA, ← sqB]
    exact ⟨by linear_combination e₁, by linear_combination e₂⟩
  · have hp2 := (slope_eq_iff _ _ _).1 hp
    have hq2 := (slope_eq_iff _ _ _).1 hq
    rw [h4, h4, hp, hq, hp2, hq2, ← sqA, ← sqB]
    exact ⟨e₂, e₁⟩

/-- P, Q での傾きが t₁, t₂（順不同）のとき，3本の接線で囲まれる三角形は，O での接線上の2交点
(2p/3, -2kp/3), (2q/3, -2kq/3) を結ぶ線分を1辺とする正三角形で，S = (√3/4)(1辺)²。 -/
theorem area_eq_equilateral {k p q : ℝ} (hk : √3 / 3 < k)
    (hs : (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    area k p q = √3 / 4 * dist (interO k p) (interO k q) ^ 2 := by
  obtain ⟨hp0, hq0, hpq2⟩ := ne_of_slopes hk hs
  have hpq : p + q ≠ 0 := fun h' ↦ hpq2 (by rw [show q = -p by linarith]; ring)
  obtain ⟨e₁, e₂⟩ := equilateral_sq hk hs
  have hd := dist_interO_sq k p q
  -- P, Q での接線の交点から O での接線上の2交点までの距離も，その2点の距離に等しい
  have h₁ : dist (!₂[(interPt k p q).1, (interPt k p q).2] : Plane) (interO k p) =
      dist (interO k p) (interO k q) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_interPt_interO_sq hpq2, hd, side_sq hpq e₁]
  have h₂ : dist (interO k q) (!₂[(interPt k p q).1, (interPt k p q).2] : Plane) =
      dist (interO k p) (interO k q) := by
    rw [dist_comm, interPt_comm hpq2, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
      dist_interPt_interO_sq hpq2.symm, hd, side_sq (by rwa [add_comm]) (by rw [e₂]; ring)]
    ring
  rw [area, volume_enclosed hp0 hq0 hpq2, interPt_zero hp0, interPt_zero hq0,
    NyushiMath.volume_convexHull_triangle_toLp_fin_two]
  exact NyushiMath.area_equilateral _ _ _ h₁ rfl h₂

/-- P, Q での傾きが t₁, t₂（順不同）のとき S = (√3/9)(1 + k²)(p - q)²：1辺 (2/3)√(1 + k²)|p - q| の正三角形の面積。 -/
theorem area_eq_sq {k p q : ℝ} (hk : √3 / 3 < k)
    (hs : (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    area k p q = √3 / 9 * (1 + k ^ 2) * (p - q) ^ 2 := by
  rw [area_eq_equilateral hk hs, dist_interO_sq]
  ring

/-- p = ±α，q = ±β（0 ≤ α ≤ β）なら |q - p| は β - α か β + α。 -/
theorem abs_sub_cases {α β p q : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hp : p ^ 2 = α ^ 2)
    (hq : q ^ 2 = β ^ 2) : |q - p| = β - α ∨ |q - p| = β + α := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hq with rfl | rfl
  · left; rw [abs_of_nonneg (by linarith)]
  · right; rw [abs_of_nonpos (by linarith)]; ring
  · right; rw [abs_of_nonneg (by linarith)]; ring
  · left; rw [abs_of_nonpos (by linarith)]; ring

/-- P, Q での傾きが t₁, t₂（順不同）なら，p = ±α，q = ±β（または逆）で |q - p| は β - α か β + α。 -/
theorem abs_sub_values {k p q : ℝ} (hk : √3 / 3 < k)
    (hs : (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    |q - p| = √(sqB k) - √(sqA k) ∨ |q - p| = √(sqB k) + √(sqA k) := by
  obtain ⟨ha, hab, hx, hxy⟩ := sq_facts hk
  have hx2 : √(sqA k) ^ 2 = sqA k := Real.sq_sqrt ha.le
  have hy2 : √(sqB k) ^ 2 = sqB k := Real.sq_sqrt (ha.trans hab).le
  rcases sq_of_slopes hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact abs_sub_cases hx.le hxy.le (hp.trans hx2.symm) (hq.trans hy2.symm)
  · rw [abs_sub_comm]
    exact abs_sub_cases hx.le hxy.le (hq.trans hx2.symm) (hp.trans hy2.symm)

/-- P, Q での傾きが t₁, t₂（順不同）なら S は (√3/9)(1 + k²)(β - α)² か (√3/9)(1 + k²)(β + α)²。 -/
theorem area_values {k p q : ℝ} (hk : √3 / 3 < k)
    (hs : (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    area k p q = √3 / 9 * (1 + k ^ 2) * (√(sqB k) - √(sqA k)) ^ 2 ∨
      area k p q = √3 / 9 * (1 + k ^ 2) * (√(sqB k) + √(sqA k)) ^ 2 := by
  rw [area_eq_sq hk hs, ← sq_abs (p - q), abs_sub_comm]
  rcases abs_sub_values hk hs with h | h <;> rw [h] <;> simp

/-- 条件 (∗) が「P, Q での傾きが t₁, t₂（順不同）」と同値なら，両方の値が実現される：
(p, q) = (α, β) で |q - p| = β - α，(-α, β) で |q - p| = β + α。 -/
theorem mem_areaValues_sq {k : ℝ} (hk : √3 / 3 < k)
    (hcond : ∀ p q, Cond k p q ↔
      (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    √3 / 9 * (1 + k ^ 2) * (√(sqB k) - √(sqA k)) ^ 2 ∈ areaValues k ∧
      √3 / 9 * (1 + k ^ 2) * (√(sqB k) + √(sqA k)) ^ 2 ∈ areaValues k := by
  obtain ⟨ha, hab, -, -⟩ := sq_facts hk
  have hx2 : √(sqA k) ^ 2 = sqA k := Real.sq_sqrt ha.le
  have hy2 : √(sqB k) ^ 2 = sqB k := Real.sq_sqrt (ha.trans hab).le
  have hs₁ := slopes_of_sq hx2 hy2
  have hs₂ := slopes_of_sq (p := -√(sqA k)) (by rw [neg_sq, hx2]) hy2
  exact ⟨⟨_, _, (hcond _ _).2 hs₁, by rw [area_eq_sq hk hs₁]; ring⟩,
    ⟨_, _, (hcond _ _).2 hs₂, by rw [area_eq_sq hk hs₂]; ring⟩⟩

/-- β = 3α ⟺ b = 9a。 -/
theorem sqrt_eq_three_mul_iff {k : ℝ} (hk : √3 / 3 < k) :
    √(sqB k) = 3 * √(sqA k) ↔ sqB k = 9 * sqA k := by
  obtain ⟨ha, hab, hx, -⟩ := sq_facts hk
  have hx2 : √(sqA k) ^ 2 = sqA k := Real.sq_sqrt ha.le
  have hy2 : √(sqB k) ^ 2 = sqB k := Real.sq_sqrt (ha.trans hab).le
  rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity), mul_pow, hx2, hy2]
  norm_num

/-- (β + α)² = 4(β - α)² ⟺ β + α = 2(β - α)（両辺正）⟺ β = 3α ⟺ b = 9a。 -/
theorem four_iff_sq {k : ℝ} (hk : √3 / 3 < k) :
    (√(sqB k) + √(sqA k)) ^ 2 = 4 * (√(sqB k) - √(sqA k)) ^ 2 ↔ sqB k = 9 * sqA k := by
  obtain ⟨-, -, hx, hxy⟩ := sq_facts hk
  rw [← sqrt_eq_three_mul_iff hk, show 4 * (√(sqB k) - √(sqA k)) ^ 2 =
    (2 * (√(sqB k) - √(sqA k))) ^ 2 by ring, sq_eq_sq₀ (by positivity) (by linarith)]
  constructor <;> intro h <;> linarith

/-- S が2つの値 x < y だけをとり，どちらも実現されるなら，M = y，m = x で，M = 4m ⟺ y = 4x。 -/
theorem maxEqFourMin_iff {k x y : ℝ} (hxy : x < y) (hx : x ∈ areaValues k)
    (hy : y ∈ areaValues k) (h : ∀ S ∈ areaValues k, S = x ∨ S = y) :
    MaxEqFourMin k ↔ y = 4 * x := by
  constructor
  · rintro ⟨M, m, hM, hm, hMm⟩
    rcases h M hM.1 with rfl | rfl
    · exact absurd (hM.2 hy) hxy.not_ge
    rcases h m hm.1 with rfl | rfl
    · exact hMm
    · exact absurd (hm.2 hx) hxy.not_ge
  · intro hyx
    refine ⟨y, x, ⟨hy, fun S hS ↦ ?_⟩, ⟨hx, fun S hS ↦ ?_⟩, hyx⟩ <;>
      rcases h S hS with rfl | rfl
    exacts [hxy.le, le_rfl, le_rfl, hxy.le]

/-- 条件 (∗) が「P, Q での傾きが t₁, t₂（順不同）」と同値なら，S の最大値 M と最小値 m が
M = 4m を満たすのは k = 5√3/12。

S は (√3/9)(1 + k²)(β - α)² と (√3/9)(1 + k²)(β + α)² の2値をとるので，
M = 4m ⟺ β + α = 2(β - α) ⟺ β = 3α ⟺ k = 5√3/12。 -/
theorem maxEqFourMin_iff_of_cond_iff {k : ℝ} (hk : √3 / 3 < k)
    (hcond : ∀ p q, Cond k p q ↔
      (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    MaxEqFourMin k ↔ k = 5 * √3 / 12 := by
  obtain ⟨-, -, hx, hxy⟩ := sq_facts hk
  have hK : 0 < √3 / 9 * (1 + k ^ 2) := by have := sqrt_three_pos; positivity
  obtain ⟨hm, hM⟩ := mem_areaValues_sq hk hcond
  -- m = (√3/9)(1 + k²)(β - α)²，M = (√3/9)(1 + k²)(β + α)²
  have hlt : √3 / 9 * (1 + k ^ 2) * (√(sqB k) - √(sqA k)) ^ 2 <
      √3 / 9 * (1 + k ^ 2) * (√(sqB k) + √(sqA k)) ^ 2 :=
    mul_lt_mul_of_pos_left (by nlinarith) hK
  rw [maxEqFourMin_iff hlt hm hM (fun S ⟨p, q, hc, hS⟩ ↦ hS ▸ area_values hk ((hcond p q).1 hc)),
    ← nine_iff hk, ← sqA, ← sqB, ← four_iff_sq hk, mul_left_comm, mul_right_inj' hK.ne']

/-- 理科 (2)・文科 (3)：S の最大値 M と最小値 m が M = 4m を満たすのは k = 5√3/12。

条件 (∗) は P, Q での傾きが t₁, t₂（順不同）であることと同値（`cond_iff`）なので，
`maxEqFourMin_iff_of_cond_iff` による。 -/
theorem part2 (k : ℝ) (hk : √3 / 3 < k) :
    MaxEqFourMin k ↔ k = 5 * √3 / 12 :=
  maxEqFourMin_iff_of_cond_iff hk (cond_iff hk)

/-! ### 別解（傾斜角）

S を三角形の面積公式で S = (2/3)p²q²|(q - p)/(q + p)| と表し，x = √a, y = √b，
ρ = (y - x)/(y + x) とおくと S は Kρ か K/ρ（K = 2ab/3）の2値をとる。 -/

namespace Alt.Inclination

/-- 傾きが t₁, t₂（順不同）の P, Q に対し，面積 S = (2/3) p² q² |(q - p)/(q + p)|（三角形の面積公式）。 -/
theorem area_eq {k p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ^ 2 ≠ q ^ 2) :
    area k p q = 2 / 3 * p ^ 2 * q ^ 2 * |(q - p) / (q + p)| := by
  have hs : q + p ≠ 0 := fun h' ↦ hpq (by rw [show p = -q by linarith]; ring)
  have hs' : p + q ≠ 0 := by rwa [add_comm]
  rw [area, volume_enclosed hp hq hpq, NyushiMath.area_triangle,
    show 2 / 3 * p ^ 2 * q ^ 2 * |(q - p) / (q + p)| =
      |4 / 3 * p ^ 2 * q ^ 2 * ((q - p) / (q + p))| / 2 by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 / 3 * p ^ 2 * q ^ 2 by positivity)]; ring]
  congr 2
  simp only [interPt, slope_eq, zero_add]
  field_simp
  ring

/-- p² = x², q² = y²（0 < x < y）なら |(q - p)/(q + p)| は (y - x)/(y + x) かその逆数。 -/
theorem ratio_cases {x y p q : ℝ} (hx : 0 < x) (hxy : x < y) (hp : p ^ 2 = x ^ 2)
    (hq : q ^ 2 = y ^ 2) :
    |(q - p) / (q + p)| = (y - x) / (y + x) ∨ |(q - p) / (q + p)| = (y + x) / (y - x) := by
  have hy : 0 < y := hx.trans hxy
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with hp | hp <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hq with hq | hq <;> rw [hp, hq]
  · left
    rw [abs_of_pos (div_pos (by linarith) (by linarith))]
  · right
    rw [show (-y - x) / (-y + x) = (y + x) / (y - x) by rw [← neg_div_neg_eq]; ring_nf,
      abs_of_pos (div_pos (by linarith) (by linarith))]
  · right
    rw [show y - -x = y + x by ring, show y + -x = y - x by ring,
      abs_of_pos (div_pos (by linarith) (by linarith))]
  · left
    rw [show (-y - -x) / (-y + -x) = (y - x) / (y + x) by rw [← neg_div_neg_eq]; ring_nf,
      abs_of_pos (div_pos (by linarith) (by linarith))]

/-- ρ = (√b - √a)/(√b + √a)。 -/
noncomputable def ratio (k : ℝ) : ℝ := (√(sqB k) - √(sqA k)) / (√(sqB k) + √(sqA k))

/-- K = 2ab/3。 -/
noncomputable def coef (k : ℝ) : ℝ := 2 / 3 * sqA k * sqB k


/-- 0 < ρ < 1。 -/
theorem ratio_pos {k : ℝ} (hk : √3 / 3 < k) : 0 < ratio k ∧ ratio k < 1 := by
  obtain ⟨-, -, hx, hxy⟩ := sq_facts hk
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- K > 0。 -/
theorem coef_pos {k : ℝ} (hk : √3 / 3 < k) : 0 < coef k := by
  obtain ⟨ha, hab, -, -⟩ := sq_facts hk
  have := ha.trans hab
  unfold coef
  positivity

/-- P, Q での傾きが t₁, t₂（順不同）なら S = Kρ または S = K/ρ。 -/
theorem area_cases {k p q : ℝ} (hk : √3 / 3 < k)
    (hs : (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    area k p q = coef k * ratio k ∨ area k p q = coef k * (ratio k)⁻¹ := by
  obtain ⟨ha, hab, hx, hxy⟩ := sq_facts hk
  have hx2 : √(sqA k) ^ 2 = sqA k := Real.sq_sqrt ha.le
  have hy2 : √(sqB k) ^ 2 = sqB k := Real.sq_sqrt (ha.trans hab).le
  have hinv : (√(sqB k) + √(sqA k)) / (√(sqB k) - √(sqA k)) = (ratio k)⁻¹ := by
    rw [ratio, inv_div]
  obtain ⟨hp0, hq0, hpq2⟩ := ne_of_slopes hk hs
  rw [area_eq hp0 hq0 hpq2, coef, ratio]
  rcases sq_of_slopes hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [hp, hq]
    rcases ratio_cases hx hxy (hp.trans hx2.symm) (hq.trans hy2.symm) with h | h
    · left; rw [h]
    · right; rw [h, hinv, ratio]
  · have hsym : |(q - p) / (q + p)| = |(p - q) / (p + q)| := by
      rw [← neg_sub, neg_div, abs_neg, add_comm]
    rw [hp, hq, hsym]
    rcases ratio_cases hx hxy (hq.trans hx2.symm) (hp.trans hy2.symm) with h | h
    · left; rw [h]; ring
    · right; rw [h, hinv, ratio]; ring

/-- Kρ と K/ρ はともに実現される（(p, q) = (√a, √b), (-√a, √b)）。 -/
theorem mem_areaValues {k : ℝ} (hk : √3 / 3 < k) :
    coef k * ratio k ∈ areaValues k ∧ coef k * (ratio k)⁻¹ ∈ areaValues k := by
  obtain ⟨ha, hab, hx, hxy⟩ := sq_facts hk
  set x := √(sqA k)
  set y := √(sqB k)
  have hx2 : x ^ 2 = sqA k := Real.sq_sqrt ha.le
  have hy2 : y ^ 2 = sqB k := Real.sq_sqrt (ha.trans hab).le
  constructor
  · refine ⟨x, y, (cond_iff hk x y).2 (slopes_of_sq hx2 hy2), ?_⟩
    rw [area_eq hx.ne' (hx.trans hxy).ne' (by nlinarith), hx2, hy2,
      abs_of_pos (div_pos (by linarith) (by linarith)), coef, ratio]
  · refine ⟨-x, y, (cond_iff hk (-x) y).2 (slopes_of_sq (by rw [neg_sq, hx2]) hy2), ?_⟩
    rw [area_eq (neg_ne_zero.2 hx.ne') (hx.trans hxy).ne' (by rw [neg_sq]; nlinarith), neg_sq,
      hx2, hy2, show y - -x = y + x by ring, show y + -x = y - x by ring,
      abs_of_pos (div_pos (by linarith) (by linarith)), coef, ratio, inv_div]

/-- K/ρ = 4Kρ ⟺ ρ = 1/2 ⟺ √b = 3√a ⟺ b = 9a。 -/
theorem four_iff {k : ℝ} (hk : √3 / 3 < k) :
    coef k * (ratio k)⁻¹ = 4 * (coef k * ratio k) ↔ sqB k = 9 * sqA k := by
  obtain ⟨ha, hab, hx, hxy⟩ := sq_facts hk
  have hK := coef_pos hk
  obtain ⟨hρ, -⟩ := ratio_pos hk
  have hx2 : √(sqA k) ^ 2 = sqA k := Real.sq_sqrt ha.le
  have hy2 : √(sqB k) ^ 2 = sqB k := Real.sq_sqrt (ha.trans hab).le
  rw [← hx2, ← hy2]
  constructor
  · intro h
    have h1 : ratio k ^ 2 = 1 / 4 := by field_simp at h ⊢; nlinarith
    have h2 : ratio k = 1 / 2 := by nlinarith
    rw [ratio, div_eq_iff (by linarith)] at h2
    rw [show √(sqB k) = 3 * √(sqA k) by linarith]
    ring
  · intro h
    have h3 : √(sqB k) = 3 * √(sqA k) := by nlinarith
    rw [ratio, h3]
    field_simp
    ring

/-- 理科 (2)・文科 (3) 別解（傾斜角）：S の最大値 M と最小値 m が M = 4m を満たすのは k = 5√3/12。

S は Kρ と K/ρ（ρ < 1）の2値をとるので M = K/ρ, m = Kρ。
M = 4m ⟺ b = 9a ⟺ k = 5√3/12。 -/
theorem part2 (k : ℝ) (hk : √3 / 3 < k) :
    MaxEqFourMin k ↔ k = 5 * √3 / 12 := by
  unfold MaxEqFourMin
  obtain ⟨hρ, hρ1⟩ := ratio_pos hk
  obtain ⟨hmem₁, hmem₂⟩ := mem_areaValues hk
  have hval (S : ℝ) (hS : S ∈ areaValues k) :
      S = coef k * ratio k ∨ S = coef k * (ratio k)⁻¹ := by
    obtain ⟨p, q, hc, rfl⟩ := hS
    exact area_cases hk ((cond_iff hk p q).1 hc)
  have hlt : coef k * ratio k < coef k * (ratio k)⁻¹ :=
    mul_lt_mul_of_pos_left (hρ1.trans (one_lt_inv₀ hρ |>.2 hρ1)) (coef_pos hk)
  rw [← nine_iff hk, ← sqA, ← sqB, ← four_iff hk]
  constructor
  · rintro ⟨M, m, hM, hm, hMm⟩
    rcases hval M hM.1 with hM' | hM'
    · exact absurd (hM.2 hmem₂) (by rw [hM']; exact hlt.not_ge)
    rcases hval m hm.1 with hm' | hm'
    · rwa [← hM', ← hm']
    · exact absurd (hm.2 hmem₁) (by rw [hm']; exact hlt.not_ge)
  · intro h
    refine ⟨_, _, ⟨hmem₂, fun S hS ↦ ?_⟩, ⟨hmem₁, fun S hS ↦ ?_⟩, h⟩ <;>
      rcases hval S hS with rfl | rfl
    exacts [hlt.le, le_rfl, le_rfl, hlt.le]

end Alt.Inclination

/-! ### 別解（相似）

O, P での接線を l₁, l₂，x = β, -β での接線を l₃, l₄ とする（C は原点対称なので P の x 座標を α と
してよい）。S が最小・最大の三角形は l₁, l₂, l₃ と l₁, l₂, l₄ が囲む正三角形で，2つは相似。
l₁ と l₃, l₂, l₄ の交点 A, B, C の x 座標は 2β/3, 2α/3, -2β/3 で，M = 4m は相似比 AB:BC = 1:2
と同値。 -/

namespace Alt.Similarity

/-- O での接線上の2点 (2s/3, -2ks/3), (2t/3, -2kt/3) の距離は √(1 + k²)|2s/3 - 2t/3|：
同一直線上の線分の長さは x 座標の差の大きさに比例する。 -/
theorem dist_interO (k s t : ℝ) :
    dist (interO k s) (interO k t) = √(1 + k ^ 2) * |2 * s / 3 - 2 * t / 3| := by
  rw [← Real.sqrt_sq dist_nonneg, dist_interO_sq, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- P, Q での傾きが t₁, t₂（順不同）なら，S は (√3/4)AB² か (√3/4)BC²（A, B, C は O での接線上の x 座標が 2β/3, 2α/3,
-2β/3 の点）：P, Q の x 座標が同符号なら囲まれる正三角形の1辺は AB に，異符号なら BC に等しい。 -/
theorem area_values {k p q : ℝ} (hk : √3 / 3 < k)
    (hs : (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k)) :
    area k p q = √3 / 4 * dist (interO k (√(sqB k))) (interO k (√(sqA k))) ^ 2 ∨
      area k p q = √3 / 4 * dist (interO k (√(sqA k))) (interO k (-√(sqB k))) ^ 2 := by
  obtain ⟨-, -, hx, hxy⟩ := sq_facts hk
  have e (s t : ℝ) : |2 * s / 3 - 2 * t / 3| = 2 / 3 * |t - s| := by
    rw [show 2 * s / 3 - 2 * t / 3 = -(2 / 3 * (t - s)) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  rw [area_eq_equilateral hk hs, dist_interO, dist_interO, dist_interO, e, e, e,
    abs_of_neg (by linarith : √(sqA k) - √(sqB k) < 0),
    abs_of_neg (by linarith : -√(sqB k) - √(sqA k) < 0)]
  rcases abs_sub_values hk hs with h | h <;> rw [h]
  · left; ring
  · right; ring

/-- 両方の値が実現される：(p, q) = (α, β) で1辺 AB，(α, -β) で1辺 BC。 -/
theorem mem_areaValues {k : ℝ} (hk : √3 / 3 < k) :
    √3 / 4 * dist (interO k (√(sqB k))) (interO k (√(sqA k))) ^ 2 ∈ areaValues k ∧
      √3 / 4 * dist (interO k (√(sqA k))) (interO k (-√(sqB k))) ^ 2 ∈ areaValues k := by
  obtain ⟨ha, hab, -, -⟩ := sq_facts hk
  have hx2 : √(sqA k) ^ 2 = sqA k := Real.sq_sqrt ha.le
  have hy2 : √(sqB k) ^ 2 = sqB k := Real.sq_sqrt (ha.trans hab).le
  have hs₁ := slopes_of_sq hx2 hy2
  have hs₂ := slopes_of_sq (q := -√(sqB k)) hx2 (by rw [neg_sq, hy2])
  exact ⟨⟨_, _, (cond_iff hk _ _).2 hs₁, by rw [area_eq_equilateral hk hs₁, dist_comm]⟩,
    ⟨_, _, (cond_iff hk _ _).2 hs₂, area_eq_equilateral hk hs₂⟩⟩

/-- AB < BC：AB = √(1 + k²)(2β/3 - 2α/3)，BC = √(1 + k²)(2α/3 + 2β/3)。 -/
theorem dist_lt {k : ℝ} (hk : √3 / 3 < k) :
    dist (interO k (√(sqB k))) (interO k (√(sqA k))) <
      dist (interO k (√(sqA k))) (interO k (-√(sqB k))) := by
  obtain ⟨-, -, hx, hxy⟩ := sq_facts hk
  rw [dist_interO, dist_interO, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  exact mul_lt_mul_of_pos_left (by linarith) (Real.sqrt_pos.2 (by positivity))

/-- 1辺 x, y の正三角形の面積比が 1:4 ⟺ 相似比が 1:2。 -/
theorem four_iff_similar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √3 / 4 * y ^ 2 = 4 * (√3 / 4 * x ^ 2) ↔ y = 2 * x := by
  rw [show 4 * (√3 / 4 * x ^ 2) = √3 / 4 * (2 * x) ^ 2 by ring,
    mul_right_inj' (by have := sqrt_three_pos; positivity), sq_eq_sq₀ hy (by positivity)]

/-- AB:BC = 1:2 ⟺ (2β/3 - 2α/3):(2α/3 + 2β/3) = 1:2 ⟺ (β - α):(α + β) = 1:2 ⟺ β = 3α。 -/
theorem ratio_iff {k : ℝ} (hk : √3 / 3 < k) :
    dist (interO k (√(sqA k))) (interO k (-√(sqB k))) =
        2 * dist (interO k (√(sqB k))) (interO k (√(sqA k))) ↔
      √(sqB k) = 3 * √(sqA k) := by
  obtain ⟨-, -, hx, hxy⟩ := sq_facts hk
  have hc : 0 < √(1 + k ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [dist_interO, dist_interO, abs_of_pos (by linarith), abs_of_pos (by linarith),
    mul_left_comm, mul_right_inj' hc.ne']
  constructor <;> intro h <;> linarith

/-- 理科 (2)・文科 (3) 別解（相似）：S の最大値 M と最小値 m が M = 4m を満たすのは k = 5√3/12。

m, M は1辺 AB, BC の正三角形の面積で，2つは相似。M = 4m ⟺ AB:BC = 1:2 ⟺ β = 3α ⟺ k = 5√3/12。 -/
theorem part2 (k : ℝ) (hk : √3 / 3 < k) :
    MaxEqFourMin k ↔ k = 5 * √3 / 12 := by
  obtain ⟨hm, hM⟩ := mem_areaValues hk
  have hlt := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (dist_lt hk) dist_nonneg two_ne_zero)
    (by have := sqrt_three_pos; positivity : (0 : ℝ) < √3 / 4)
  rw [maxEqFourMin_iff hlt hm hM
      (fun S ⟨p, q, hc, hS⟩ ↦ hS ▸ area_values hk ((cond_iff hk p q).1 hc)),
    four_iff_similar dist_nonneg dist_nonneg, ratio_iff hk, sqrt_eq_three_mul_iff hk, sqA, sqB,
    nine_iff hk]

end Alt.Similarity

/-! ### 別解（内積）

接線の方向ベクトル (1, a), (1, b) の内積で，なす角が π/3 の条件を 4(1 + ab)² = (1 + a²)(1 + b²)
と書く。O での接線の傾きは -k なので，P, Q での接線の傾き m は2次方程式
(3k² - 1)m² - 8km + 3 - k² = 0 の解で，その解は t₁, t₂。(2) は，こうして傾斜角によらずに示した
条件 (∗) の言い換えから，主証明と同じ面積の計算（`maxEqFourMin_iff_of_cond_iff`）で求める。 -/

namespace Alt.InnerProduct

/-- 接線のなす角が π/3 であるのは，傾き a, b について 4(1 + ab)² = (1 + a²)(1 + b²) のとき：
方向ベクトル (1, a), (1, b) の内積は 1 + ab，大きさの2乗は 1 + a², 1 + b² で，cos²(π/3) = 1/4。 -/
theorem angle_eq_iff (k s t : ℝ) :
    lineAngle (dir k s) (dir k t) = π / 3 ↔
      4 * (1 + slope k s * slope k t) ^ 2 = (1 + slope k s ^ 2) * (1 + slope k t ^ 2) := by
  have hne (c : ℝ) : dir k c ≠ 0 := fun h ↦ by
    simpa [dir] using congrArg (fun X : Plane ↦ X 0) h
  have hin : inner ℝ (dir k s) (dir k t) = 1 + slope k s * slope k t := by
    simp [dir, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  have hn (c : ℝ) : ‖dir k c‖ ^ 2 = 1 + slope k c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dir, Fin.sum_univ_two]
  rw [lineAngle, NyushiMath.lineAngle_eq_iff (hne s) (hne t) ⟨by positivity, by linarith [pi_pos]⟩,
    cos_pi_div_three, hin, hn, hn]
  constructor <;> intro h <;> linarith

/-- なす角が π/3 の2接線の傾きは異なる：傾きが等しいと 4(1 + a²)² = (1 + a²)² となり矛盾。 -/
theorem slope_ne {k s t : ℝ} (h : lineAngle (dir k s) (dir k t) = π / 3) :
    slope k s ≠ slope k t := by
  intro he
  rw [angle_eq_iff, he] at h
  have : 0 < 1 + slope k t ^ 2 := by positivity
  nlinarith

/-- O での接線（傾き -k）となす角が π/3 であるのは，傾き m が
(3k² - 1)m² - 8km + 3 - k² = 0 を満たすとき：4(1 - km)² = (1 + k²)(1 + m²) を整理する。 -/
theorem angle_origin_iff (k t : ℝ) :
    lineAngle (dir k 0) (dir k t) = π / 3 ↔
      (3 * k ^ 2 - 1) * slope k t ^ 2 - 8 * k * slope k t + (3 - k ^ 2) = 0 := by
  have h0 : slope k 0 = -k := by simp [slope_eq]
  rw [angle_eq_iff, h0]
  constructor <;> intro h <;> linear_combination h

/-- 原点以外の点での接線の傾き 3t² - k は -k より大きい。 -/
theorem neg_lt_slope {k t : ℝ} (ht : t ≠ 0) : -k < slope k t := by
  rw [slope_eq]
  have : 0 < t ^ 2 := by positivity
  linarith

/-- 解と係数の関係：2次方程式 (3k² - 1)m² - 8km + 3 - k² = 0 の相異なる2解 m₁, m₂ について
(3k² - 1)(m₁ + m₂) = 8k，(3k² - 1)m₁m₂ = 3 - k²（2式の差を m₁ - m₂ で割る）。 -/
theorem vieta {k m₁ m₂ : ℝ} (hne : m₁ ≠ m₂)
    (h₁ : (3 * k ^ 2 - 1) * m₁ ^ 2 - 8 * k * m₁ + (3 - k ^ 2) = 0)
    (h₂ : (3 * k ^ 2 - 1) * m₂ ^ 2 - 8 * k * m₂ + (3 - k ^ 2) = 0) :
    (3 * k ^ 2 - 1) * (m₁ + m₂) = 8 * k ∧ (3 * k ^ 2 - 1) * (m₁ * m₂) = 3 - k ^ 2 := by
  have hs : (3 * k ^ 2 - 1) * (m₁ + m₂) = 8 * k := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hne)
    linear_combination h₁ - h₂
  exact ⟨hs, by linear_combination m₁ * hs - h₁⟩

/-- 2次方程式 (3k² - 1)m² - 8km + 3 - k² = 0 が -k より大きい相異なる2解 m₁, m₂ をもつなら
k > √3/3：(3k² - 1)(m₁ + k)(m₂ + k) = 3(1 + k²)² > 0 から 3k² - 1 > 0，
(3k² - 1)((m₁ + k) + (m₂ + k)) = 6k(1 + k²) から k > 0。 -/
theorem lt_of_roots {k m₁ m₂ : ℝ} (hne : m₁ ≠ m₂) (hm₁ : -k < m₁) (hm₂ : -k < m₂)
    (h₁ : (3 * k ^ 2 - 1) * m₁ ^ 2 - 8 * k * m₁ + (3 - k ^ 2) = 0)
    (h₂ : (3 * k ^ 2 - 1) * m₂ ^ 2 - 8 * k * m₂ + (3 - k ^ 2) = 0) :
    √3 / 3 < k := by
  obtain ⟨hs, hp⟩ := vieta hne h₁ h₂
  have e₁ : (3 * k ^ 2 - 1) * ((m₁ + k) * (m₂ + k)) = 3 * (1 + k ^ 2) ^ 2 := by
    linear_combination hp + k * hs
  have e₂ : (3 * k ^ 2 - 1) * ((m₁ + k) + (m₂ + k)) = 6 * k * (1 + k ^ 2) := by
    linear_combination hs
  have hA : 0 < 3 * k ^ 2 - 1 :=
    lt_of_mul_lt_mul_right (by rw [zero_mul, e₁]; positivity)
      (mul_pos (by linarith) (by linarith) : 0 < (m₁ + k) * (m₂ + k)).le
  have hk : 0 < 6 * k := (pos_iff_pos_of_mul_pos (e₂ ▸ mul_pos hA (by linarith))).2
    (by positivity)
  nlinarith [sqrt_three_mul_self, sqrt_three_pos]

/-- 2次方程式 (3k² - 1)m² - 8km + 3 - k² = 0 の解は t₁, t₂：左辺は
((1 + √3k)m - (√3 - k))((√3k - 1)m - (√3 + k)) と因数分解できる。 -/
theorem quadratic_iff {k : ℝ} (hk : √3 / 3 < k) (m : ℝ) :
    (3 * k ^ 2 - 1) * m ^ 2 - 8 * k * m + (3 - k ^ 2) = 0 ↔ m = t₁ k ∨ m = t₂ k := by
  have h₁ : 0 < 1 + √3 * k := by nlinarith [sqrt_three_pos]
  have h₂ : 0 < √3 * k - 1 := by linarith [one_lt_sqrt_three_mul hk]
  have hf : (3 * k ^ 2 - 1) * m ^ 2 - 8 * k * m + (3 - k ^ 2) =
      ((1 + √3 * k) * m - (√3 - k)) * ((√3 * k - 1) * m - (√3 + k)) := by
    linear_combination (-(k * m - 1) ^ 2) * sqrt_three_mul_self
  rw [hf, mul_eq_zero, t₁, t₂, eq_div_iff h₁.ne', eq_div_iff h₂.ne']
  constructor <;> rintro (h | h)
  exacts [Or.inl (by linarith), Or.inr (by linarith), Or.inl (by linarith), Or.inr (by linarith)]

/-- O での接線となす角が π/3 であることは，傾きが t₁ か t₂ であることと同値。 -/
theorem angle_iff {k : ℝ} (hk : √3 / 3 < k) (t : ℝ) :
    lineAngle (dir k 0) (dir k t) = π / 3 ↔ slope k t = t₁ k ∨ slope k t = t₂ k := by
  rw [angle_origin_iff, quadratic_iff hk]

/-- 2次方程式 (3k² - 1)m² - 8km + 3 - k² = 0（3k² - 1 ≠ 0）の相異なる2解 m₁, m₂ を傾きとする
2直線のなす角も π/3：解と係数の関係から (3k² - 1)²(4(1 + m₁m₂)² - (1 + m₁²)(1 + m₂²)) は
3(3 - k²)² + 10(3k² - 1)(3 - k²) + 3(3k² - 1)² - 64k² = 0 に等しい。 -/
theorem roots_angle {k m₁ m₂ : ℝ} (hA : 3 * k ^ 2 - 1 ≠ 0) (hne : m₁ ≠ m₂)
    (h₁ : (3 * k ^ 2 - 1) * m₁ ^ 2 - 8 * k * m₁ + (3 - k ^ 2) = 0)
    (h₂ : (3 * k ^ 2 - 1) * m₂ ^ 2 - 8 * k * m₂ + (3 - k ^ 2) = 0) :
    4 * (1 + m₁ * m₂) ^ 2 = (1 + m₁ ^ 2) * (1 + m₂ ^ 2) := by
  obtain ⟨hs, hp⟩ := vieta hne h₁ h₂
  have h : (3 * k ^ 2 - 1) ^ 2 * (4 * (1 + m₁ * m₂) ^ 2 - (1 + m₁ ^ 2) * (1 + m₂ ^ 2)) = 0 := by
    linear_combination
      (3 * ((3 * k ^ 2 - 1) * (m₁ * m₂) + (3 - k ^ 2)) + 10 * (3 * k ^ 2 - 1)) * hp -
        ((3 * k ^ 2 - 1) * (m₁ + m₂) + 8 * k) * hs
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 hA))

/-- k > √3/3 のとき，条件 (∗) は P, Q での傾きが t₁, t₂（順不同）であることと同値。 -/
theorem cond_iff {k : ℝ} (hk : √3 / 3 < k) (p q : ℝ) :
    Cond k p q ↔ (slope k p = t₁ k ∧ slope k q = t₂ k) ∨ (slope k p = t₂ k ∧ slope k q = t₁ k) := by
  obtain ⟨h₀₁, h₁₂⟩ := t_lt hk
  have hA : 3 * k ^ 2 - 1 ≠ 0 := by nlinarith [one_lt_sqrt_three_mul hk, sqrt_three_mul_self]
  have h0 : slope k 0 = -k := by simp [slope_eq]
  constructor
  · rintro ⟨-, -, -, -, -, -, hp, hq, hpq⟩
    replace hpq := slope_ne hpq
    rcases (angle_iff hk p).1 hp with hp | hp <;> rcases (angle_iff hk q).1 hq with hq | hq
    · exact (hpq (hp.trans hq.symm)).elim
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hp, hq⟩
    · exact (hpq (hp.trans hq.symm)).elim
  · -- t₁, t₂ の接線のなす角も π/3
    have hr₁ := (quadratic_iff hk (t₁ k)).2 (Or.inl rfl)
    have hr₂ := (quadratic_iff hk (t₂ k)).2 (Or.inr rfl)
    have hne {t : ℝ} (h : slope k t ≠ -k) : t ≠ 0 := by rintro rfl; exact h h0
    rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · have hp' : slope k p ≠ -k := by rw [hp]; exact h₀₁.ne'
      have hq' : slope k q ≠ -k := by rw [hq]; linarith
      have hpq : slope k p ≠ slope k q := by rw [hp, hq]; exact h₁₂.ne
      refine ⟨hne hp', hne hq', fun h ↦ hpq (h ▸ rfl), inter_nonempty (h0 ▸ hp'.symm),
        inter_nonempty (h0 ▸ hq'.symm), inter_nonempty hpq,
        (angle_iff hk p).2 (Or.inl hp), (angle_iff hk q).2 (Or.inr hq), ?_⟩
      rw [angle_eq_iff, hp, hq]
      exact roots_angle hA h₁₂.ne hr₁ hr₂
    · have hp' : slope k p ≠ -k := by rw [hp]; linarith
      have hq' : slope k q ≠ -k := by rw [hq]; exact h₀₁.ne'
      have hpq : slope k p ≠ slope k q := by rw [hp, hq]; exact h₁₂.ne'
      refine ⟨hne hp', hne hq', fun h ↦ hpq (h ▸ rfl), inter_nonempty (h0 ▸ hp'.symm),
        inter_nonempty (h0 ▸ hq'.symm), inter_nonempty hpq,
        (angle_iff hk p).2 (Or.inr hp), (angle_iff hk q).2 (Or.inl hq), ?_⟩
      rw [angle_eq_iff, hp, hq]
      exact roots_angle hA h₁₂.ne' hr₂ hr₁

/-- 理科 (1)・文科 (2) 別解（内積）：条件 (∗) を満たす P, Q が存在する k の範囲は k > √3/3。

P, Q での接線の傾きは2次方程式 (3k² - 1)m² - 8km + 3 - k² = 0 の -k より大きい相異なる2解なので
k > √3/3。逆に k > √3/3 なら，傾きが t₁, t₂ となる P, Q が条件 (∗) を満たす。 -/
theorem part1 (k : ℝ) : (∃ p q, Cond k p q) ↔ k ∈ Set.Ioi (√3 / 3) := by
  change (∃ p q, Cond k p q) ↔ √3 / 3 < k
  constructor
  · rintro ⟨p, q, hp0, hq0, -, -, -, -, hp, hq, hpq⟩
    exact lt_of_roots (slope_ne hpq) (neg_lt_slope hp0) (neg_lt_slope hq0)
      ((angle_origin_iff k p).1 hp) ((angle_origin_iff k q).1 hq)
  · intro hk
    obtain ⟨h₀₁, h₁₂⟩ := t_lt hk
    have ha : 0 < sqA k := by rw [sqA]; linarith
    have hb : 0 < sqB k := by rw [sqB]; linarith
    exact ⟨_, _, (cond_iff hk _ _).2 (slopes_of_sq (Real.sq_sqrt ha.le) (Real.sq_sqrt hb.le))⟩

/-- 理科 (2)・文科 (3) 別解（内積）：S の最大値 M と最小値 m が M = 4m を満たすのは k = 5√3/12。

条件 (∗) は P, Q での傾きが t₁, t₂（順不同）であることと同値（内積で示した
`Alt.InnerProduct.cond_iff`）なので，`maxEqFourMin_iff_of_cond_iff` による。 -/
theorem part2 (k : ℝ) (hk : √3 / 3 < k) :
    MaxEqFourMin k ↔ k = 5 * √3 / 12 :=
  maxEqFourMin_iff_of_cond_iff hk (Alt.InnerProduct.cond_iff hk)

end Alt.InnerProduct

end NyushiMath.Tokyo.Y2026.Common.CubicTangents
