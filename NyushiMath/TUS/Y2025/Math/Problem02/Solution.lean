module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Cubic
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.MeanInequality
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.RegionBetween

/-!
# 東京理科大学 2025年度入試 理学部第一部 数学科・応用数学科指定 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2025/Math/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2025.Math.Problem02

open MeasureTheory
open scoped InnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 関数 f(x) = ax²。 -/
def f (a x : ℝ) : ℝ := a * x ^ 2

/-- 曲線 y = f(x)。 -/
def curve (a : ℝ) : Set Plane := {X | X 1 = f a (X 0)}

/-- 曲線 y = f(x) 上の点 P(t, f(t))。 -/
noncomputable def P (a t : ℝ) : Plane := !₂[t, f a t]

/-- 点 P における曲線 y = f(x) の法線 ℓ：P を通り，P における接線（方向ベクトル (1, f'(t))）に
垂直な直線。すなわち，ベクトル X - P が (1, f'(t)) と直交する点 X 全体。 -/
noncomputable def normal (a t : ℝ) : Set Plane :=
  {X | ⟪X - P a t, !₂[1, deriv (f a) t]⟫_ℝ = 0}

/-- Q は，直線 ℓ と曲線 y = f(x) の共有点のうち，点 P と異なるもの。 -/
def IsQ (a t : ℝ) (Q : Plane) : Prop := Q ∈ normal a t ∩ curve a ∧ Q ≠ P a t

/-- (2) の対象：点 P が t > 0 の範囲で動くとき，点 Q の x 座標 q が最大となるときの t と Q の組
(t, Q) 全体。 -/
def maximizers (a : ℝ) : Set (ℝ × Plane) :=
  {p | (0 < p.1 ∧ IsQ a p.1 p.2) ∧ ∀ t Q, 0 < t → IsQ a t Q → Q 0 ≤ p.2 0}

/-- R は直線 y = k と ℓ の交点。 -/
def IsR (a k t : ℝ) (R : Plane) : Prop := R 1 = k ∧ R ∈ normal a t

/-- 不等式 2/a ≥ y ≥ f(x) の表す領域 D。 -/
def D (a : ℝ) : Set Plane := {X | 2 / a ≥ X 1 ∧ X 1 ≥ f a (X 0)}

/-- 点 P が t ≥ 0 の範囲で動くとき，領域 D のなかで直線 ℓ が通る部分。 -/
noncomputable def swept (a : ℝ) : Set Plane := D a ∩ ⋃ (t : ℝ) (_ : 0 ≤ t), normal a t

/-- 領域 D のなかで直線 ℓ が通る部分の面積 S(a)。 -/
noncomputable def S (a : ℝ) : ℝ := (volume (swept a)).toReal

/-- (5) の変数 u の関数 a = ue^(-3u)。 -/
noncomputable def aOf (u : ℝ) : ℝ := u * Real.exp (-3 * u)

/-- (5) の対象：u > 0 の範囲で，a = ue^(-3u) のときの面積 S(a) が最小となる u 全体。 -/
def minimizers : Set ℝ := {u | 0 < u ∧ ∀ v, 0 < v → S (aOf u) ≤ S (aOf v)}

/-- f(x) = ax² の導関数は f'(t) = 2at。 -/
theorem deriv_f (a t : ℝ) : deriv (f a) t = 2 * a * t := by
  have h : HasDerivAt (f a) (a * (2 * t)) t :=
    ((hasDerivAt_pow 2 t).const_mul a).congr_deriv (by norm_num)
  rw [h.deriv]
  ring

/-- 法線 ℓ の方程式は，t = 0 の場合も含めて x + 2aty = 2a²t³ + t と書ける。 -/
theorem mem_normal_iff {a t : ℝ} {X : Plane} :
    X ∈ normal a t ↔ X 0 + 2 * a * t * X 1 = 2 * a ^ 2 * t ^ 3 + t := by
  simp only [normal, Set.mem_ofPred_eq, NyushiMath.inner_eq_fin_two, deriv_f, P, f, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  constructor <;> intro h <;> linear_combination h

/-- (1) 直線 ℓ の方程式は，t ≠ 0 のとき y = -(x - t)/(2at) + at²，t = 0 のとき x = 0。 -/
theorem part1 {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (t ≠ 0 → normal a t = {X | X 1 = -(X 0 - t) / (2 * a * t) + a * t ^ 2}) ∧
      (t = 0 → normal a t = {X | X 0 = 0}) := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · ext X
    rw [mem_normal_iff, Set.mem_ofPred_eq, ← sub_eq_iff_eq_add (b := a * t ^ 2),
      eq_div_iff (by positivity)]
    constructor <;> intro h <;> linear_combination h
  · subst ht
    ext X
    simp [mem_normal_iff]

/-- t > 0 のとき，ℓ と y = ax² の共有点の x 座標は (x - t)(2a²tx + 2a²t² + 1) = 0 の解なので，
P と異なる共有点 Q の x 座標は q = -(t + 1/(2a²t))。 -/
theorem isQ_iff {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {Q : Plane} :
    IsQ a t Q ↔ Q 0 = -(t + 1 / (2 * a ^ 2 * t)) ∧ Q 1 = f a (Q 0) := by
  have hq (x : ℝ) : x = -(t + 1 / (2 * a ^ 2 * t)) ↔
      2 * a ^ 2 * t * x + 2 * a ^ 2 * t ^ 2 + 1 = 0 := by
    rw [neg_add, ← sub_eq_iff_eq_add', ← neg_div, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linear_combination h
  have hP : Q = P a t ↔ Q 0 = t ∧ Q 1 = f a t := NyushiMath.eq_vec_iff_fin_two
  rw [IsQ, Set.mem_inter_iff, mem_normal_iff, curve, Set.mem_ofPred_eq, hq, ne_eq, hP]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hne⟩
    refine ⟨?_, h₂⟩
    have hfac : (Q 0 - t) * (2 * a ^ 2 * t * Q 0 + 2 * a ^ 2 * t ^ 2 + 1) = 0 := by
      rw [h₂, f] at h₁
      linear_combination h₁
    refine (mul_eq_zero.1 hfac).resolve_left fun h ↦ hne ?_
    have h' : Q 0 = t := by linarith
    exact ⟨h', by rw [h₂, h']⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨?_, h₂⟩, fun h ↦ ?_⟩
    · rw [h₂, f]
      linear_combination (Q 0 - t) * h₁
    · rw [h.1] at h₁
      have : 0 < 2 * a ^ 2 * t * t + 2 * a ^ 2 * t ^ 2 + 1 := by positivity
      exact this.ne' h₁

/-- t > 0 のとき，直線 ℓ と曲線 y = f(x) の共有点で点 P と異なるもの Q がただ1つ存在する。 -/
theorem existsUnique_isQ {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : ∃! Q, IsQ a t Q := by
  refine ⟨!₂[-(t + 1 / (2 * a ^ 2 * t)), f a (-(t + 1 / (2 * a ^ 2 * t)))],
    (isQ_iff ha ht).2 ⟨rfl, rfl⟩, fun Q hQ ↦ ?_⟩
  obtain ⟨h₀, h₁⟩ := (isQ_iff ha ht).1 hQ
  exact NyushiMath.eq_vec_iff_fin_two.2 ⟨h₀, by rw [h₁, h₀]⟩

/-- t + 1/(2a²t) が t = 1/(√2 a) だけで最小値 √2/a をとるなら，q = -(t + 1/(2a²t)) は
t = 1/(√2 a) だけで最大値 -√2/a をとり，そのときの点 Q の y 座標は f(-√2/a) = 2/a。 -/
theorem part2_of_le {a : ℝ} (ha : 0 < a) (hle : ∀ t, 0 < t → √2 / a ≤ t + 1 / (2 * a ^ 2 * t))
    (heq : ∀ t, 0 < t → (t + 1 / (2 * a ^ 2 * t) = √2 / a ↔ t = 1 / (√2 * a))) :
    (fun p ↦ (p.1, p.2 1)) '' maximizers a = {(1 / (√2 * a), 2 / a)} := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht₀ : 0 < 1 / (√2 * a) := by positivity
  have hq₀ := (heq _ ht₀).2 rfl
  have hy : f a (-(√2 / a)) = 2 / a := by
    rw [f, neg_sq, div_pow, h2]
    field_simp
  have hQ₀ : IsQ a (1 / (√2 * a)) !₂[-(√2 / a), 2 / a] :=
    (isQ_iff ha ht₀).2 ⟨by rw [hq₀]; rfl, hy.symm⟩
  ext ⟨t, y⟩
  simp only [Set.mem_image, Set.mem_singleton_iff, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨t, Q, ⟨⟨ht, hQ⟩, hmax⟩, rfl, rfl⟩
    obtain ⟨h₀, h₁⟩ := (isQ_iff ha ht).1 hQ
    have h : -(√2 / a) ≤ Q 0 := hmax _ _ ht₀ hQ₀
    have hq : t + 1 / (2 * a ^ 2 * t) = √2 / a := le_antisymm (by linarith) (hle t ht)
    exact ⟨(heq t ht).1 hq, by rw [h₁, h₀, hq, hy]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨_, _, ⟨⟨ht₀, hQ₀⟩, fun t Q ht hQ ↦ ?_⟩, rfl, rfl⟩
    rw [((isQ_iff ha ht).1 hQ).1]
    exact neg_le_neg (hle t ht)

/-- √(1/(2a²)) = 1/(√2 a)。 -/
theorem sqrt_one_div_eq {a : ℝ} (ha : 0 < a) : √(1 / (2 * a ^ 2)) = 1 / (√2 * a) := by
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul zero_le_two, Real.sqrt_sq ha.le]

/-- 2√(1/(2a²)) = √2/a。 -/
theorem two_mul_sqrt_eq {a : ℝ} (ha : 0 < a) : 2 * √(1 / (2 * a ^ 2)) = √2 / a := by
  rw [sqrt_one_div_eq ha, mul_one_div, ← div_div, Real.div_sqrt]

/-- 相加平均と相乗平均の関係から，t > 0 のとき t + 1/(2a²t) ≥ 2√(1/(2a²)) = √2/a。 -/
theorem sqrt_two_div_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    √2 / a ≤ t + 1 / (2 * a ^ 2 * t) := by
  have h := NyushiMath.two_mul_sqrt_le_add_div (c := 1 / (2 * a ^ 2)) (by positivity) ht
  rwa [two_mul_sqrt_eq ha, div_div] at h

/-- t + 1/(2a²t) ≥ √2/a の等号が成立するのは t = 1/(√2 a) のとき。 -/
theorem add_eq_sqrt_two_div_iff {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    t + 1 / (2 * a ^ 2 * t) = √2 / a ↔ t = 1 / (√2 * a) := by
  have h := NyushiMath.add_div_eq_two_mul_sqrt_iff (c := 1 / (2 * a ^ 2)) (by positivity) ht
  rwa [two_mul_sqrt_eq ha, div_div, sqrt_one_div_eq ha] at h

/-- (2) q が最大となるときの点 Q の y 座標は 2/a，q の最大値を与える t の値は 1/(√2 a)
（かつそのときだけ）。 -/
theorem part2 {a : ℝ} (ha : 0 < a) :
    (fun p ↦ (p.1, p.2 1)) '' maximizers a = {(1 / (√2 * a), 2 / a)} :=
  part2_of_le ha (fun _ ↦ sqrt_two_div_le ha) fun _ ↦ add_eq_sqrt_two_div_iff ha

/-- ℓ の方程式に y = k を代入すると，交点 R の x 座標は r = 2a²t³ - (2ak - 1)t。 -/
theorem isR_iff {a k t : ℝ} {R : Plane} :
    IsR a k t R ↔ R 0 = 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t ∧ R 1 = k := by
  rw [IsR, mem_normal_iff, and_comm]
  refine and_congr_left fun h ↦ ?_
  rw [h]
  constructor <;> intro h <;> linear_combination h

/-- 直線 y = k と ℓ の交点 R がただ1つ存在する。 -/
theorem existsUnique_isR (a k t : ℝ) : ∃! R, IsR a k t R :=
  ⟨!₂[2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t, k], isR_iff.2 ⟨rfl, rfl⟩,
    fun _ hR ↦ NyushiMath.eq_vec_iff_fin_two.2 (isR_iff.1 hR)⟩

/-- 点 P が t ≥ 0 の範囲で動くときの r の値の集合は，関数 r = 2a²t³ - (2ak - 1)t の t ≥ 0 での
値域。 -/
theorem setOf_isR_eq (a k : ℝ) : {r | ∃ t R, 0 ≤ t ∧ IsR a k t R ∧ R 0 = r} =
    (fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t) '' Set.Ici 0 := by
  ext r
  constructor
  · rintro ⟨t, R, ht, hR, rfl⟩
    exact ⟨t, ht, (isR_iff.1 hR).1.symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨R, hR, -⟩ := existsUnique_isR a k t
    exact ⟨t, R, ht, hR, (isR_iff.1 hR).1⟩

/-- dr/dt = 6a²t² - (2ak - 1)。 -/
theorem hasDerivAt_r (a k t : ℝ) :
    HasDerivAt (fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t)
      (6 * a ^ 2 * t ^ 2 - (2 * a * k - 1)) t := by
  refine (((hasDerivAt_pow 3 t).const_mul (2 * a ^ 2)).sub
    ((hasDerivAt_id t).const_mul (2 * a * k - 1))).congr_deriv ?_
  norm_num
  ring

/-- k ≤ 1/(2a) のとき，r は t ≥ 0 で単調に増加するので，最小値は t = 0 での値 0。 -/
theorem isLeast_r_of_le {a k : ℝ} (ha : 0 < a) (hk : k ≤ 1 / (2 * a)) :
    IsLeast ((fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t) '' Set.Ici 0) 0 := by
  rw [le_div_iff₀ (by positivity)] at hk
  have hmono : MonotoneOn (fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ ↦ by
      rw [(hasDerivAt_r a k t).deriv]
      have : 0 ≤ 6 * a ^ 2 * t ^ 2 := by positivity
      linarith
  refine ⟨⟨0, Set.self_mem_Ici, by simp⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  simpa using hmono Set.self_mem_Ici ht ht

/-- k > 1/(2a) のとき dr/dt = 0 となる t = √(2ak - 1)/(√6 a) の2乗は (2ak - 1)/(6a²)。 -/
theorem criticalPoint_sq {a k : ℝ} (ha : 0 < a) (hm : 0 < 2 * a * k - 1) :
    6 * a ^ 2 * (√(2 * a * k - 1) / (√6 * a)) ^ 2 = 2 * a * k - 1 := by
  rw [div_pow, mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt (by norm_num)]
  field_simp

/-- r の t = √(2ak - 1)/(√6 a) での値は -√6(2ak - 1)^(3/2)/(9a)。 -/
theorem r_criticalPoint {a k : ℝ} (ha : 0 < a) (hm : 0 < 2 * a * k - 1) :
    2 * a ^ 2 * (√(2 * a * k - 1) / (√6 * a)) ^ 3 -
        (2 * a * k - 1) * (√(2 * a * k - 1) / (√6 * a)) =
      -(√6 * (2 * a * k - 1) ^ ((3 : ℝ) / 2)) / (9 * a) := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs := criticalPoint_sq ha hm
  have hpow : (2 * a * k - 1) ^ ((3 : ℝ) / 2) = (2 * a * k - 1) * √(2 * a * k - 1) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hm, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs' : √(2 * a * k - 1) / (√6 * a) = √6 * √(2 * a * k - 1) / (6 * a) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -(√(2 * a * k - 1) * a) * h6
  calc _ = -(2 / 3) * (2 * a * k - 1) * (√(2 * a * k - 1) / (√6 * a)) := by
        linear_combination (√(2 * a * k - 1) / (√6 * a)) / 3 * hs
    _ = _ := by
        rw [hs', hpow]
        ring

/-- k > 1/(2a) のとき，r は 0 ≤ t ≤ √(2ak - 1)/(√6 a) で減少，t ≥ √(2ak - 1)/(√6 a) で増加する
ので，t = √(2ak - 1)/(√6 a) で最小値 -√6(2ak - 1)^(3/2)/(9a) をとる。 -/
theorem isLeast_r_of_lt {a k : ℝ} (ha : 0 < a) (hk : 1 / (2 * a) < k) :
    IsLeast ((fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t) '' Set.Ici 0)
      (-(√6 * (2 * a * k - 1) ^ ((3 : ℝ) / 2)) / (9 * a)) := by
  rw [div_lt_iff₀ (by positivity)] at hk
  have hm : 0 < 2 * a * k - 1 := by linarith
  have hs := criticalPoint_sq ha hm
  have hr := r_criticalPoint ha hm
  have hs₀ : 0 ≤ √(2 * a * k - 1) / (√6 * a) := by positivity
  set s := √(2 * a * k - 1) / (√6 * a)
  have hanti : AntitoneOn (fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t) (Set.Icc 0 s) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 s) (by fun_prop) (by fun_prop) fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_r a k t).deriv, ← hs, ← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.2 (pow_le_pow_left₀ ht.1.le ht.2.le 2))
  have hmono : MonotoneOn (fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t) (Set.Ici s) :=
    monotoneOn_of_deriv_nonneg (convex_Ici s) (by fun_prop) (by fun_prop) fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hasDerivAt_r a k t).deriv, ← hs, ← mul_sub]
      exact mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_pow_left₀ hs₀ (le_of_lt ht) 2))
  refine ⟨⟨s, hs₀, hr⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [← hr]
  rcases le_total t s with h | h
  · exact hanti ⟨ht, h⟩ ⟨hs₀, le_rfl⟩ h
  · exact hmono Set.self_mem_Ici h h

/-- (3) 点 P が t ≥ 0 の範囲で動くときの点 R の x 座標 r の最小値は，k ≤ 1/(2a) のとき 0，
k > 1/(2a) のとき -√6(2ak - 1)^(3/2)/(9a)。 -/
theorem part3 {a : ℝ} (ha : 0 < a) (k : ℝ) :
    (k ≤ 1 / (2 * a) → IsLeast {r | ∃ t R, 0 ≤ t ∧ IsR a k t R ∧ R 0 = r} 0) ∧
      (1 / (2 * a) < k → IsLeast {r | ∃ t R, 0 ≤ t ∧ IsR a k t R ∧ R 0 = r}
        (-(√6 * (2 * a * k - 1) ^ ((3 : ℝ) / 2)) / (9 * a))) := by
  rw [setOf_isR_eq]
  exact ⟨isLeast_r_of_le ha, isLeast_r_of_lt ha⟩

/-- r は t の3次関数で連続，t → ∞ で r → ∞ なので，t ≥ 0 の範囲で最小値 m 以上のすべての実数値を
とる。 -/
theorem image_r_eq_Ici {a k m : ℝ} (ha : 0 < a)
    (hm : IsLeast ((fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t) '' Set.Ici 0) m) :
    (fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t) '' Set.Ici 0 = Set.Ici m := by
  refine Set.Subset.antisymm hm.2 ?_
  obtain ⟨t, ht, rfl⟩ := hm.1
  refine isPreconnected_Ici.intermediate_value_Ici
    (f := fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * k - 1) * t) ht
    (Filter.le_principal_iff.2 (Filter.Ici_mem_atTop 0)) (by fun_prop) ?_
  refine (NyushiMath.tendsto_cubic_atTop (a := 2 * a ^ 2) (b := 0) (c := -(2 * a * k - 1)) (d := 0)
    (by positivity)).congr fun t ↦ ?_
  ring

/-- 直線 ℓ が通過する領域：点 (x, y) を ℓ が通ることがあるのは，y ≤ 1/(2a) なら x ≥ 0，
y > 1/(2a) なら x ≥ -√6(2ay - 1)^(3/2)/(9a) のとき。 -/
theorem mem_iUnion_normal_iff {a : ℝ} (ha : 0 < a) (X : Plane) :
    X ∈ ⋃ (t : ℝ) (_ : 0 ≤ t), normal a t ↔
      (X 1 ≤ 1 / (2 * a) → 0 ≤ X 0) ∧
        (1 / (2 * a) < X 1 → -(√6 * (2 * a * X 1 - 1) ^ ((3 : ℝ) / 2)) / (9 * a) ≤ X 0) := by
  have h : X ∈ ⋃ (t : ℝ) (_ : 0 ≤ t), normal a t ↔
      X 0 ∈ (fun t ↦ 2 * a ^ 2 * t ^ 3 - (2 * a * X 1 - 1) * t) '' Set.Ici 0 := by
    simp only [Set.mem_iUnion, mem_normal_iff, Set.mem_image, Set.mem_Ici, exists_prop]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    constructor <;> intro h <;> linear_combination -h
  rw [h]
  rcases le_or_gt (X 1) (1 / (2 * a)) with hk | hk
  · rw [image_r_eq_Ici ha (isLeast_r_of_le ha hk)]
    exact ⟨fun h ↦ ⟨fun _ ↦ h, fun h' ↦ absurd hk h'.not_ge⟩, fun h ↦ h.1 hk⟩
  · rw [image_r_eq_Ici ha (isLeast_r_of_lt ha hk)]
    exact ⟨fun h ↦ ⟨fun h' ↦ absurd h' hk.not_ge, fun _ ↦ h⟩, fun h ↦ h.2 hk⟩

/-- 1/(2a) ≤ y ≤ 2/a のとき，曲線 x = -√6(2ay - 1)^(3/2)/(9a) は放物線 y = ax² の上側にある
（4(2ay - 1)³ ≤ 27 · 2ay，すなわち (4 - 2ay)(4ay + 1)² ≥ 0 から）。等号は y = 2/a のとき。 -/
theorem f_leftCurve_le {a y : ℝ} (ha : 0 < a) (h₁ : 1 / (2 * a) ≤ y) (h₂ : y ≤ 2 / a) :
    f a (-(√6 * (2 * a * y - 1) ^ ((3 : ℝ) / 2)) / (9 * a)) ≤ y := by
  rw [div_le_iff₀ (by positivity)] at h₁
  rw [le_div_iff₀ ha] at h₂
  have hm : 0 ≤ 2 * a * y - 1 := by linarith
  have hg : ((2 * a * y - 1) ^ ((3 : ℝ) / 2)) ^ 2 = (2 * a * y - 1) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm, ← Real.rpow_natCast]
    norm_num
  rw [f, div_pow, neg_sq, mul_pow, Real.sq_sqrt (by norm_num), hg, mul_div_assoc',
    div_le_iff₀ (by positivity)]
  have h : 0 ≤ a * ((4 - 2 * a * y) * (2 * (2 * a * y) + 1) ^ 2) :=
    mul_nonneg ha.le (mul_nonneg (by linarith) (sq_nonneg _))
  linear_combination 3 / 2 * h

/-- 領域 D のなかで直線 ℓ が通る部分を y 軸で分けると，x ≤ 0 の部分は
1/(2a) ≤ y ≤ 2/a，-√6(2ay - 1)^(3/2)/(9a) ≤ x ≤ 0，x ≥ 0 の部分は
0 ≤ x ≤ √2/a，ax² ≤ y ≤ 2/a。 -/
theorem preimage_swept_eq {a : ℝ} (ha : 0 < a) :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' swept a =
      {p | p.2 ∈ Set.Icc (1 / (2 * a)) (2 / a) ∧
          p.1 ∈ Set.Icc (-(√6 * (2 * a * p.2 - 1) ^ ((3 : ℝ) / 2)) / (9 * a)) 0} ∪
        {p | p.1 ∈ Set.Icc 0 (√2 / a) ∧ p.2 ∈ Set.Icc (a * p.1 ^ 2) (2 / a)} := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext ⟨x, y⟩
  rw [Set.mem_preimage, swept, Set.mem_inter_iff, mem_iUnion_normal_iff ha]
  simp only [D, f, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_union,
    Set.mem_Icc]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    rcases le_total 0 x with hx | hx
    · refine Or.inr ⟨⟨hx, ?_⟩, h₂, h₁⟩
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [div_pow, h2, le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ ha).1 (h₂.trans h₁)
      linarith
    · rcases le_or_gt y (1 / (2 * a)) with hy | hy
      · have hx₀ : x = 0 := le_antisymm hx (h₃ hy)
        subst hx₀
        exact Or.inr ⟨⟨le_rfl, by positivity⟩, h₂, h₁⟩
      · exact Or.inl ⟨⟨hy.le, h₁⟩, h₄ hy, hx⟩
  · rintro (⟨⟨h₁, h₂⟩, h₃, h₄⟩ | ⟨⟨h₁, h₂⟩, h₃, h₄⟩)
    · refine ⟨⟨h₂, ?_⟩, fun hy ↦ ?_, fun _ ↦ h₃⟩
      · refine le_trans ?_ (f_leftCurve_le ha h₁ h₂)
        rw [f]
        exact mul_le_mul_of_nonneg_left (sq_le_sq.2 (abs_le_abs_of_nonpos h₄ h₃)) ha.le
      · have hy' : y = 1 / (2 * a) := le_antisymm hy h₁
        have hm : 2 * a * y - 1 = 0 := by
          rw [hy']
          field_simp
          ring
        rw [hm, Real.zero_rpow (by norm_num)] at h₃
        simpa using h₃
    · refine ⟨⟨h₄, h₃⟩, fun _ ↦ h₁, fun hy ↦ le_trans ?_ h₁⟩
      rw [div_lt_iff₀ (by positivity)] at hy
      have hm : 0 ≤ 2 * a * y - 1 := by linarith
      rw [neg_div]
      exact neg_nonpos.2 (by positivity)

/-- y 軸より左の部分の面積：∫_{1/(2a)}^{2/a} √6(2ay - 1)^(3/2)/(9a) dy = 3√2/(5a²)。 -/
theorem integral_left {a : ℝ} (ha : 0 < a) :
    ∫ y in (1 / (2 * a))..(2 / a), (0 - -(√6 * (2 * a * y - 1) ^ ((3 : ℝ) / 2)) / (9 * a)) =
      3 * √2 / (5 * a ^ 2) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hpow : (3 : ℝ) ^ ((5 : ℝ) / 2) = 9 * √3 := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  have h₁ : 2 * a * (1 / (2 * a)) - 1 = 0 := by field_simp; ring
  have h₂ : 2 * a * (2 / a) - 1 = 3 := by field_simp; ring
  calc _ = ∫ y in (1 / (2 * a))..(2 / a), √6 / (9 * a) * (2 * a * y - 1) ^ ((3 : ℝ) / 2) := by
        congr 1
        ext y
        ring
    _ = √6 / (9 * a) * ((2 * a)⁻¹ * (3 ^ ((5 : ℝ) / 2) / (5 / 2))) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_sub (fun m ↦ m ^ ((3 : ℝ) / 2)) (by positivity) 1,
          h₁, h₂, integral_rpow (Or.inl (by norm_num)), smul_eq_mul,
          show (3 : ℝ) / 2 + 1 = 5 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
    _ = _ := by
        rw [hpow, h6]
        field_simp
        rw [h3]

/-- y 軸より右の部分の面積：∫_0^{√2/a} (2/a - ax²) dx = 4√2/(3a²)。 -/
theorem integral_right {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..(√2 / a), (2 / a - a * x ^ 2) = 4 * √2 / (3 * a ^ 2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul,
    show 2 + 1 = 3 from rfl, div_pow, show √2 ^ 3 = 2 * √2 by linear_combination √2 * h2]
  field_simp
  norm_num
  ring

/-- (4) 領域 D のなかで直線 ℓ が通る部分の面積は S(a) = 29√2/(15a²)。 -/
theorem part4 {a : ℝ} (ha : 0 < a) : S a = 29 * √2 / (15 * a ^ 2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcont : Continuous fun y : ℝ ↦ -(√6 * (2 * a * y - 1) ^ ((3 : ℝ) / 2)) / (9 * a) := by
    have : Continuous fun y : ℝ ↦ (2 * a * y - 1) ^ ((3 : ℝ) / 2) :=
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
    fun_prop
  have hle : 1 / (2 * a) ≤ 2 / a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have hL : IsCompact {p : ℝ × ℝ | p.2 ∈ Set.Icc (1 / (2 * a)) (2 / a) ∧
      p.1 ∈ Set.Icc (-(√6 * (2 * a * p.2 - 1) ^ ((3 : ℝ) / 2)) / (9 * a)) 0} :=
    (Homeomorph.prodComm ℝ ℝ).isCompact_preimage.2
      (NyushiMath.isCompact_between (v := fun _ ↦ 0) hcont.continuousOn continuousOn_const)
  have hR : IsCompact {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (√2 / a) ∧
      p.2 ∈ Set.Icc (a * p.1 ^ 2) (2 / a)} :=
    NyushiMath.isCompact_between (u := fun x ↦ a * x ^ 2) (v := fun _ ↦ 2 / a)
      (by fun_prop) continuousOn_const
  rw [S, ← NyushiMath.volume_preimage_toLp_fin_two, preimage_swept_eq ha,
    NyushiMath.volume_union_of_inter_subset_line hL hR (a := 1) (b := 0) (Or.inl one_ne_zero) 0
      fun p hp ↦ by simpa using le_antisymm hp.1.2.2 hp.2.1.1,
    NyushiMath.area_between_y (g := fun _ ↦ 0) hle hcont.continuousOn.integrableOn_Icc
      continuousOn_const.integrableOn_Icc fun y hy ↦ ?_,
    NyushiMath.area_between (f := fun x ↦ a * x ^ 2) (g := fun _ ↦ 2 / a) (by positivity)
      (Continuous.integrableOn_Icc (by fun_prop)) continuousOn_const.integrableOn_Icc
      fun x hx ↦ ?_, integral_left ha, integral_right ha]
  · field_simp
    ring
  · have h := pow_le_pow_left₀ hx.1 hx.2 2
    rw [div_pow, h2, le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ ha]
    linarith
  · have h := (div_le_iff₀ (by positivity)).1 hy.1
    have hm : 0 ≤ 2 * a * y - 1 := by linarith
    rw [neg_div]
    exact neg_nonpos.2 (by positivity)

/-- S(a) = 29√2/(15a²) は a > 0 の範囲で単調に減少するので，S(a) の大小は a の大小の逆。 -/
theorem S_le_S_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : S a ≤ S b ↔ b ≤ a := by
  rw [part4 ha, part4 hb, div_le_div_iff_of_pos_left (by positivity) (by positivity)
    (by positivity), mul_le_mul_iff_right₀ (by norm_num),
    pow_le_pow_iff_left₀ hb.le ha.le two_ne_zero]

/-- u > 0 のとき a = ue^(-3u) > 0。 -/
theorem aOf_pos {u : ℝ} (hu : 0 < u) : 0 < aOf u := by
  unfold aOf
  positivity

/-- a = ue^(-3u)（u > 0）が u = 1/3 だけで最大になるなら，S(a) は u = 1/3 だけで最小になり，
その値は 29√2/(15((1/3)e^(-1))²) = (87√2/5)e²。 -/
theorem part5_of_lt (hlt : ∀ u, 0 < u → u ≠ 1 / 3 → aOf u < aOf (1 / 3)) :
    minimizers = {1 / 3} ∧ S (aOf (1 / 3)) = 87 * √2 / 5 * Real.exp 1 ^ 2 := by
  constructor
  · ext u
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hmin⟩
      by_contra hne
      have h := (S_le_S_iff (aOf_pos hu) (aOf_pos (by norm_num))).1 (hmin (1 / 3) (by norm_num))
      exact h.not_gt (hlt u hu hne)
    · rintro rfl
      refine ⟨by norm_num, fun v hv ↦ (S_le_S_iff (aOf_pos (by norm_num)) (aOf_pos hv)).2 ?_⟩
      rcases eq_or_ne v (1 / 3) with rfl | hne
      · exact le_rfl
      · exact (hlt v hv hne).le
  · have h : aOf (1 / 3) = 1 / (3 * Real.exp 1) := by
      rw [aOf, show (-3 : ℝ) * (1 / 3) = -1 by norm_num, Real.exp_neg]
      field_simp
    rw [part4 (aOf_pos (by norm_num)), h]
    field_simp
    ring

/-- da/du = (1 - 3u)e^(-3u)。 -/
theorem hasDerivAt_aOf (u : ℝ) : HasDerivAt aOf ((1 - 3 * u) * Real.exp (-3 * u)) u := by
  refine ((hasDerivAt_id u).mul (((hasDerivAt_id u).const_mul (-3)).exp)).congr_deriv ?_
  simp only [id]
  ring

/-- 増減表から，a = ue^(-3u)（u > 0）は u = 1/3 だけで最大になる。 -/
theorem aOf_lt {u : ℝ} (hu : 0 < u) (hne : u ≠ 1 / 3) : aOf u < aOf (1 / 3) := by
  have hc : Continuous aOf := by unfold aOf; fun_prop
  refine NyushiMath.lt_of_strictMonoOn_of_strictAntiOn (D := Set.Ioi 0)
    (strictMonoOn_of_deriv_pos ((convex_Ioi 0).inter (convex_Iic _)) hc.continuousOn fun v hv ↦ ?_)
    (strictAntiOn_of_deriv_neg ((convex_Ioi 0).inter (convex_Ici _)) hc.continuousOn fun v hv ↦ ?_)
    (by norm_num) hu hne
  · rw [interior_inter, interior_Iic] at hv
    have hv' : v < 1 / 3 := hv.2
    rw [(hasDerivAt_aOf v).deriv]
    exact mul_pos (by linarith) (Real.exp_pos _)
  · rw [interior_inter, interior_Ici] at hv
    have hv' : 1 / 3 < v := hv.2
    rw [(hasDerivAt_aOf v).deriv]
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)

/-- (5) S(a) が最小となる u はただ1つで u = 1/3，そのときの S(a) の値は (87√2/5)e²。 -/
theorem part5 :
    minimizers = {1 / 3} ∧ S (aOf (1 / 3)) = 87 * √2 / 5 * Real.exp 1 ^ 2 :=
  part5_of_lt fun _ ↦ aOf_lt

/-! ### (2) 別解（微分） -/

namespace Alt.Derivative

/-- q = -(t + 1/(2a²t)) を t で微分すると dq/dt = 1/(2a²t²) - 1。 -/
theorem hasDerivAt_q {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun t ↦ -(t + 1 / (2 * a ^ 2 * t))) (1 / (2 * a ^ 2 * t ^ 2) - 1) t := by
  have h : HasDerivAt (fun t ↦ 2 * a ^ 2 * t) (2 * a ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * a ^ 2)
  refine ((hasDerivAt_id t).add
    ((hasDerivAt_const t (1 : ℝ)).div h (by positivity))).neg.congr_deriv ?_
  field_simp
  ring

/-- q の t = 1/(√2 a) での値は -√2/a。 -/
theorem q_critical {a : ℝ} (ha : 0 < a) :
    1 / (√2 * a) + 1 / (2 * a ^ 2 * (1 / (√2 * a))) = √2 / a := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination -h2

/-- 増減表から，q（t > 0）は t = 1/(√2 a) だけで最大になる。 -/
theorem q_lt {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hne : t ≠ 1 / (√2 * a)) :
    √2 / a < t + 1 / (2 * a ^ 2 * t) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < 1 / (√2 * a) := by positivity
  have hs2 : 2 * a ^ 2 * (1 / (√2 * a)) ^ 2 = 1 := by
    rw [div_pow, mul_pow, h2]
    field_simp
  have hc : ContinuousOn (fun t ↦ -(t + 1 / (2 * a ^ 2 * t))) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_q ha ht).continuousAt.continuousWithinAt
  have h := NyushiMath.lt_of_strictMonoOn_of_strictAntiOn (D := Set.Ioi 0) (b := 1 / (√2 * a))
    (strictMonoOn_of_deriv_pos ((convex_Ioi 0).inter (convex_Iic _))
      (hc.mono Set.inter_subset_left) fun v hv ↦ ?_)
    (strictAntiOn_of_deriv_neg ((convex_Ioi 0).inter (convex_Ici _))
      (hc.mono Set.inter_subset_left) fun v hv ↦ ?_) hs ht hne
  · rw [← q_critical ha]
    exact neg_lt_neg_iff.1 h
  · rw [interior_inter, interior_Iic, interior_Ioi] at hv
    have hv₀ : 0 < v := hv.1
    have hv₁ : v ^ 2 < (1 / (√2 * a)) ^ 2 := pow_lt_pow_left₀ hv.2 hv₀.le two_ne_zero
    rw [(hasDerivAt_q ha hv₀).deriv, sub_pos, lt_div_iff₀ (by positivity), one_mul, ← hs2]
    exact mul_lt_mul_of_pos_left hv₁ (by positivity)
  · rw [interior_inter, interior_Ici, interior_Ioi] at hv
    have hv₀ : 0 < v := hv.1
    have hv₁ : (1 / (√2 * a)) ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv.2 hs.le two_ne_zero
    rw [(hasDerivAt_q ha hv₀).deriv, sub_neg, div_lt_iff₀ (by positivity), one_mul, ← hs2]
    exact mul_lt_mul_of_pos_left hv₁ (by positivity)

/-- (2) 別解（微分）：q = -(t + 1/(2a²t)) の増減を調べると，q が最大となるときの点 Q の y 座標は
2/a，q の最大値を与える t の値は 1/(√2 a)（かつそのときだけ）。 -/
theorem part2 {a : ℝ} (ha : 0 < a) :
    (fun p ↦ (p.1, p.2 1)) '' maximizers a = {(1 / (√2 * a), 2 / a)} := by
  refine part2_of_le ha (fun t ht ↦ ?_) fun t ht ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ q_critical ha⟩
  · rcases eq_or_ne t (1 / (√2 * a)) with rfl | hne
    · exact (q_critical ha).ge
    · exact (q_lt ha ht hne).le
  · by_contra hne
    exact (q_lt ha ht hne).ne' h

end Alt.Derivative

/-! ### (2) 別解（判別式） -/

namespace Alt.Discriminant

/-- s = t + 1/(2a²t)（= -q）は，t の2次方程式 2a²t² - 2a²st + 1 = 0 が t を解にもつことと同値。 -/
theorem add_eq_iff {a s t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    t + 1 / (2 * a ^ 2 * t) = s ↔ 2 * a ^ 2 * t ^ 2 + 2 * (-(a ^ 2 * s)) * t + 1 = 0 := by
  rw [← eq_sub_iff_add_eq', div_eq_iff (by positivity)]
  constructor <;> intro h <;> linear_combination h

/-- (2) 別解（判別式）：q をとる t > 0 があるとき，t の2次方程式 2a²t² + 2a²qt + 1 = 0 が実数解を
もつので a⁴q² - 2a² ≥ 0，q < 0 とあわせて q ≤ -√2/a。等号のとき t = -q/2 = 1/(√2 a) は重解。
q が最大となるときの点 Q の y 座標は 2/a，q の最大値を与える t の値は 1/(√2 a)
（かつそのときだけ）。 -/
theorem part2 {a : ℝ} (ha : 0 < a) :
    (fun p ↦ (p.1, p.2 1)) '' maximizers a = {(1 / (√2 * a), 2 / a)} := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 1 / (√2 * a) = √2 / a / 2 := by
    field_simp
    exact h2.symm
  refine part2_of_le ha (fun t ht ↦ ?_) fun t ht ↦ ?_
  · have hdisc := (NyushiMath.exists_quadratic_eq_zero_iff_two_mul (by positivity)).1
      ⟨t, (add_eq_iff ha ht).1 rfl⟩
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, h2, div_le_iff₀ (by positivity)]
    have : 0 ≤ a ^ 2 * ((t + 1 / (2 * a ^ 2 * t)) ^ 2 * a ^ 2 - 2) := by linear_combination hdisc
    linarith [nonneg_of_mul_nonneg_right this (by positivity)]
  · have hfac : 2 * a ^ 2 * t ^ 2 + 2 * (-(a ^ 2 * (√2 / a))) * t + 1 =
        2 * a ^ 2 * (t - 1 / (√2 * a)) ^ 2 := by
      rw [hs]
      field_simp
      linear_combination -h2
    rw [add_eq_iff ha ht, hfac, mul_eq_zero_iff_left (by positivity),
      pow_eq_zero_iff two_ne_zero, sub_eq_zero]

end Alt.Discriminant

/-! ### (3) 別解（相加平均と相乗平均の関係） -/

namespace Alt.MeanInequality

/-- t, s ≥ 0 のとき，t³，s³，s³ の相加平均と相乗平均の関係から 3ts² ≤ t³ + 2s³。 -/
theorem three_mul_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 3 * (t * s ^ 2) ≤ t ^ 3 + 2 * s ^ 3 := by
  have h := NyushiMath.mul_mul_le_add_add_div_three_pow (pow_nonneg ht 3) (pow_nonneg hs 3)
    (pow_nonneg hs 3)
  have h' := le_of_pow_le_pow_left₀ three_ne_zero (by positivity)
    ((by ring : (t * s ^ 2) ^ 3 = t ^ 3 * s ^ 3 * s ^ 3).trans_le h)
  linarith

/-- (3) 別解（相加平均と相乗平均の関係）：k ≤ 1/(2a) のとき，r = 2a²t³ + (1 - 2ak)t の各項は
t ≥ 0 で 0 以上だから，r の最小値は t = 0 のときの 0。k > 1/(2a) のとき，s = √(2ak - 1)/(√6 a) と
おくと 2ak - 1 = 6a²s² だから r = 2a²(t³ - 3ts²) ≥ -4a²s³（t³ + s³ + s³ ≥ 3ts²。等号は t = s）で，
r の最小値は -√6(2ak - 1)^(3/2)/(9a)。 -/
theorem part3 {a : ℝ} (ha : 0 < a) (k : ℝ) :
    (k ≤ 1 / (2 * a) → IsLeast {r | ∃ t R, 0 ≤ t ∧ IsR a k t R ∧ R 0 = r} 0) ∧
      (1 / (2 * a) < k → IsLeast {r | ∃ t R, 0 ≤ t ∧ IsR a k t R ∧ R 0 = r}
        (-(√6 * (2 * a * k - 1) ^ ((3 : ℝ) / 2)) / (9 * a))) := by
  rw [setOf_isR_eq]
  refine ⟨fun hk ↦ ⟨⟨0, Set.self_mem_Ici, by simp⟩, ?_⟩, fun hk ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [le_div_iff₀ (by positivity)] at hk
    have h₁ : 0 ≤ 2 * a ^ 2 * t ^ 3 := mul_nonneg (by positivity) (pow_nonneg ht 3)
    have h₂ : 0 ≤ (1 - 2 * a * k) * t := mul_nonneg (by linarith) ht
    linear_combination h₁ + h₂
  · rw [div_lt_iff₀ (by positivity)] at hk
    have hm : 0 < 2 * a * k - 1 := by linarith
    have hs := criticalPoint_sq ha hm
    have hs₀ : 0 ≤ √(2 * a * k - 1) / (√6 * a) := by positivity
    rw [← r_criticalPoint ha hm]
    refine ⟨⟨_, hs₀, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h := mul_le_mul_of_nonneg_left (three_mul_le hs₀ ht) (by positivity : 0 ≤ 2 * a ^ 2)
    linear_combination h + (√(2 * a * k - 1) / (√6 * a) - t) * hs

end Alt.MeanInequality

/-! ### (5) 別解（e^x の接線の不等式） -/

namespace Alt.TangentLine

/-- (5) 別解（e^x の接線の不等式）：e^x ≥ x + 1（等号は x = 0 のときだけ）で x = 3u - 1 とおくと
3u ≤ e^(3u - 1)，すなわち ue^(-3u) ≤ (1/3)e^(-1)（等号は u = 1/3 のときだけ）。S(a) が最小となる u は
ただ1つで u = 1/3，そのときの S(a) の値は (87√2/5)e²。 -/
theorem part5 :
    minimizers = {1 / 3} ∧ S (aOf (1 / 3)) = 87 * √2 / 5 * Real.exp 1 ^ 2 := by
  refine part5_of_lt fun u _ hne ↦ ?_
  have h : 3 * u < Real.exp (3 * u - 1) := by
    have := Real.add_one_lt_exp (x := 3 * u - 1) fun h ↦ hne (by linarith)
    linarith
  calc aOf u = 1 / 3 * (3 * u * Real.exp (-3 * u)) := by rw [aOf]; ring
    _ < 1 / 3 * (Real.exp (3 * u - 1) * Real.exp (-3 * u)) := by gcongr
    _ = aOf (1 / 3) := by
        rw [aOf, ← Real.exp_add]
        ring_nf

end Alt.TangentLine

end NyushiMath.TUS.Y2025.Math.Problem02
