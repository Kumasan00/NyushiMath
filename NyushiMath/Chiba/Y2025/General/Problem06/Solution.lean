module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Sphere

/-!
# 千葉大学 2025年度入試 文理共通 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem06

open EuclideanGeometry MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 D：y = log x (x > 0)。 -/
def D : Set Plane := {X | 0 < X 0 ∧ X 1 = Real.log (X 0)}

/-- 点 A(a, log a)。 -/
noncomputable def A (a : ℝ) : Plane := !₂[a, Real.log a]

/-- x 軸。 -/
def xAxis : Set Plane := {X | X 1 = 0}

/-- y 軸。 -/
def yAxis : Set Plane := {X | X 0 = 0}

/-- 曲線 D の点 A(a, log a) における接線：y = (log)'(a) (x - a) + log a。 -/
noncomputable def tangentD (a : ℝ) : Set Plane :=
  {X | X 1 = deriv Real.log a * (X 0 - a) + Real.log a}

/-- 設定：A(a, log a) は曲線 D 上の点，円 C の半径は r，C は y 軸に接し（共有点がただ1つ），
C は曲線 D と点 A で同一の接線を持ち（D の A での接線と C の共有点が A だけ），r < a。 -/
def IsSetting (a r : ℝ) (C : Sphere Plane) : Prop :=
  A a ∈ D ∧ C.radius = r ∧ (yAxis ∩ C).encard = 1 ∧ tangentD a ∩ C = {A a} ∧ r < a

/-- 点 A は曲線 D 上にあるので a > 0。 -/
theorem pos_of_mem_D {a : ℝ} (h : A a ∈ D) : 0 < a := by
  simpa [A, D] using h.1

/-- (0, 0) ≠ (0, 1)。 -/
theorem origin_ne : (!₂[0, 0] : Plane) ≠ !₂[0, 1] := by
  intro h
  have := congrArg (· 1) h
  simp at this

/-- y 軸は2点 (0, 0)，(0, 1) を通る直線。 -/
theorem yAxis_eq : yAxis = (line[ℝ, (!₂[0, 0] : Plane), !₂[0, 1]] : Set Plane) := by
  rw [NyushiMath.coe_affineSpan_pair_eq origin_ne]
  ext X
  simp [yAxis]

/-- 曲線 D の点 A における接線は，傾きが (log)'(a) = 1/a なので，A と点 (2a, log a + 1) を通る直線
（方向ベクトル (a, 1)）。 -/
theorem tangentD_eq {a : ℝ} (ha : 0 < a) :
    tangentD a = (line[ℝ, A a, !₂[2 * a, Real.log a + 1]] : Set Plane) := by
  have hne : A a ≠ !₂[2 * a, Real.log a + 1] := by
    intro h
    have := congrArg (· 0) h
    simp [A] at this
    linarith
  rw [NyushiMath.coe_affineSpan_pair_eq hne]
  ext X
  simp only [tangentD, A, Real.deriv_log, Set.mem_ofPred_eq]
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel_left,
    Matrix.cons_val_zero, one_mul]
  constructor
  · intro h
    rw [h]
    field_simp
    ring
  · intro h
    have : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
    linear_combination (-a⁻¹) * h - (X 1 - Real.log a) * this

/-- 円 C が y 軸に接する（共有点がただ1つ）ので，中心と y 軸の距離 |中心の x 座標| は半径に等しい。 -/
theorem abs_center_zero {C : Sphere Plane} (h : (yAxis ∩ C).encard = 1) :
    |C.center 0| = C.radius := by
  rw [yAxis_eq, NyushiMath.encard_inter_affineSpan_pair_eq_one_iff C origin_ne] at h
  simpa using h

/-- 円 C は曲線 D と点 A で同一の接線を持つ（接線と C の共有点が A だけ）ので，A は C 上にあり，
C の中心 T は接線に垂直な向きにあって AT→ = t(-1, a) と表せる。 -/
theorem exists_center_eq {a : ℝ} {C : Sphere Plane} (ha : 0 < a)
    (h : tangentD a ∩ C = {A a}) :
    A a ∈ C ∧ ∃ t, C.center 0 = a - t ∧ C.center 1 = Real.log a + t * a := by
  rw [tangentD_eq ha, NyushiMath.inter_sphere_eq_singleton_iff] at h
  have hB := h.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ _ _)
  refine ⟨h.mem_sphere, a - C.center 0, by ring, ?_⟩
  simp [A, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct] at hB
  linear_combination -hB

/-- |AT→| = r より |t|√(1 + a²) = r。 -/
theorem abs_mul_sqrt_eq {a t : ℝ} {C : Sphere Plane} (hA : A a ∈ C)
    (h₀ : C.center 0 = a - t) (h₁ : C.center 1 = Real.log a + t * a) :
    |t| * √(1 + a ^ 2) = C.radius := by
  rw [EuclideanGeometry.mem_sphere, EuclideanSpace.dist_eq, Fin.sum_univ_two] at hA
  rw [← hA]
  simp only [A, h₀, h₁, Real.dist_eq, sq_abs]
  simp only [Fin.isValue, Matrix.cons_val_zero, sub_sub_cancel, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_add_cancel_left, even_two, Even.neg_pow]
  rw [show t ^ 2 + (t * a) ^ 2 = t ^ 2 * (1 + a ^ 2) by ring, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq_eq_abs]

/-- 円 C は y 軸に接し（|a - t| = r），r < a なので，t > 0 で，中心の x 座標は r：a - t = r。 -/
theorem pos_and_sub_eq {a r t : ℝ} (ha : 0 < a) (hr : r < a) (habs : |a - t| = r)
    (hrt : |t| * √(1 + a ^ 2) = r) : 0 < t ∧ a - t = r := by
  have hs : 1 ≤ √(1 + a ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have hr0 : 0 ≤ r := habs ▸ abs_nonneg _
  have ht : 0 < t := by
    by_contra ht
    push Not at ht
    rw [abs_of_nonneg (by linarith)] at habs
    linarith
  refine ⟨ht, ?_⟩
  rcases (abs_eq hr0).1 habs with h | h
  · exact h
  · -- a - t = -r とすると t = a + r で，r = t√(1 + a²) ≥ t > r となり矛盾
    rw [abs_of_pos ht] at hrt
    nlinarith [mul_le_mul_of_nonneg_left hs ht.le]

/-- 設定のもとで，a > 0，中心は T(r, log a + (a - r)a) で，(a - r)√(1 + a²) = r
（中心の x 座標 a - t = r と |AT→| = t√(1 + a²) = r から t を消去する）。 -/
theorem center_and_eq {a r : ℝ} {C : Sphere Plane} (h : IsSetting a r C) :
    0 < a ∧ C.center 0 = r ∧ C.center 1 = Real.log a + (a - r) * a ∧
      (a - r) * √(1 + a ^ 2) = r := by
  obtain ⟨hAD, hrad, hy, ht, hra⟩ := h
  have ha := pos_of_mem_D hAD
  obtain ⟨hA, t, h₀, h₁⟩ := exists_center_eq ha ht
  have habs := abs_center_zero hy
  rw [h₀, hrad] at habs
  have hrt := abs_mul_sqrt_eq hA h₀ h₁
  rw [hrad] at hrt
  obtain ⟨htpos, hat⟩ := pos_and_sub_eq ha hra habs hrt
  have hteq : t = a - r := by linarith
  rw [abs_of_pos htpos, hteq] at hrt
  refine ⟨ha, by rw [h₀, hat], by rw [h₁, hteq], hrt⟩

/-- 曲線 D 上の任意の点 A(a, log a)（a > 0）に対し，条件を満たす r と円 C が存在する。 -/
theorem exists_isSetting {a : ℝ} (ha : 0 < a) : ∃ r, ∃ C : Sphere Plane, IsSetting a r C := by
  have hs1 : 1 < √(1 + a ^ 2) := (Real.lt_sqrt zero_le_one).2 (by nlinarith)
  set s := √(1 + a ^ 2) with hs_def
  set r := a * s / (1 + s) with hr_def
  have hrs : (a - r) * s = r := by
    rw [hr_def]
    field_simp
    ring
  have hr0 : 0 < r := by positivity
  have hra : r < a := by
    rw [hr_def, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨r, ⟨!₂[r, Real.log a + (a - r) * a], r⟩, ⟨?_, rfl, ?_, ?_, hra⟩⟩
  · simp [A, D, ha]
  · rw [yAxis_eq, NyushiMath.encard_inter_affineSpan_pair_eq_one_iff _ origin_ne]
    simp [abs_of_pos hr0]
  · rw [tangentD_eq ha, NyushiMath.inter_sphere_eq_singleton_iff]
    refine ⟨?_, left_mem_affineSpan_pair _ _ _,
      affineSpan_pair_le_of_mem_of_mem (Sphere.self_mem_orthRadius _ _) ?_⟩
    · rw [EuclideanGeometry.mem_sphere, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [A, Real.dist_eq, sq_abs]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_add_cancel_left, even_two, Even.neg_pow]
      rw [show (a - r) ^ 2 + ((a - r) * a) ^ 2 = (a - r) ^ 2 * (1 + a ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), hrs]
    · rw [Sphere.mem_orthRadius_iff_inner_left]
      simp [A, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
      ring

/-- (1) r = a√(1 + a²)/(1 + √(1 + a²))。 -/
theorem part1 (a r : ℝ) (C : Sphere Plane) (h : IsSetting a r C) :
    r = a * √(1 + a ^ 2) / (1 + √(1 + a ^ 2)) := by
  obtain ⟨-, -, -, hrt⟩ := center_and_eq h
  rw [eq_div_iff (by positivity)]
  linear_combination -hrt

/-- (2) r > a/2。 -/
theorem part2 (a r : ℝ) (C : Sphere Plane) (h : IsSetting a r C) : a / 2 < r := by
  have ha := pos_of_mem_D h.1
  have hs : 1 < √(1 + a ^ 2) := (Real.lt_sqrt zero_le_one).2 (by nlinarith)
  -- r - a/2 = a(√(1 + a²) - 1)/(2(1 + √(1 + a²))) > 0
  have key : r - a / 2 = a * (√(1 + a ^ 2) - 1) / (2 * (1 + √(1 + a ^ 2))) := by
    rw [part1 a r C h]
    field_simp
    ring
  have : 0 < a * (√(1 + a ^ 2) - 1) / (2 * (1 + √(1 + a ^ 2))) :=
    div_pos (mul_pos ha (by linarith)) (by positivity)
  linarith

/-- 円 C の下半分：C の点のうち y 座標が中心の y 座標以下のもの（両端を含む）。 -/
def lowerHalf (C : Sphere Plane) : Set Plane := {X | X ∈ C ∧ X 1 ≤ C.center 1}

/-- 境界：x 軸，y 軸，円 C の下半分，曲線 D の和集合。 -/
def boundary (C : Sphere Plane) : Set Plane := xAxis ∪ yAxis ∪ lowerHalf C ∪ D

/-- x 軸，y 軸，円 C の下半分と曲線 D によって囲まれる領域：境界上にない点のうち，属する境界の
補集合の連結成分が有界であるもの全体の閉包（囲まれた領域は境界を含む）。 -/
def region (C : Sphere Plane) : Set Plane :=
  closure {p | p ∉ boundary C ∧ Bornology.IsBounded (connectedComponentIn (boundary C)ᶜ p)}

/-- a = √3 のとき，r = 2√3/3 で，円 C の中心は (2√3/3, log √3 + 1)（√(1 + a²) = 2，
t = a - r = √3/3）。 -/
theorem center_eq_of_sqrt3 {r : ℝ} {C : Sphere Plane} (h : IsSetting √3 r C) :
    C.radius = 2 * √3 / 3 ∧ C.center 0 = 2 * √3 / 3 ∧ C.center 1 = Real.log √3 + 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨-, h₀, h₁, hrt⟩ := center_and_eq h
  have h2 : √(1 + √3 ^ 2) = 2 := by
    rw [h3, show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2] at hrt
  have hr : r = 2 * √3 / 3 := by linarith
  refine ⟨h.2.1.trans hr, h₀.trans hr, ?_⟩
  rw [h₁, hr]
  linear_combination h3 / 3

/-- 平面の点 (x, y) を `ℝ × ℝ` の元とみなすと，境界上にあることは，y = 0（x 軸），x = 0（y 軸），
(x - 2√3/3)² + (y - (log √3 + 1))² = (2√3/3)² かつ y ≤ log √3 + 1（円 C の下半分），
x > 0 かつ y = log x（曲線 D）のいずれか。 -/
theorem mem_boundary_iff {C : Sphere Plane} (hr : C.radius = 2 * √3 / 3)
    (h₀ : C.center 0 = 2 * √3 / 3) (h₁ : C.center 1 = Real.log √3 + 1) (q : ℝ × ℝ) :
    q ∈ (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' boundary C ↔
      q.2 = 0 ∨ q.1 = 0 ∨
        ((q.1 - 2 * √3 / 3) ^ 2 + (q.2 - (Real.log √3 + 1)) ^ 2 = (2 * √3 / 3) ^ 2 ∧
          q.2 ≤ Real.log √3 + 1) ∨
        (0 < q.1 ∧ q.2 = Real.log q.1) := by
  have hr0 : 0 ≤ C.radius := by rw [hr]; positivity
  have key (X : Plane) : X ∈ C ↔
      (X 0 - 2 * √3 / 3) ^ 2 + (X 1 - (Real.log √3 + 1)) ^ 2 = (2 * √3 / 3) ^ 2 := by
    rw [EuclideanGeometry.mem_sphere, ← Metric.mem_sphere, NyushiMath.mem_sphere_iff_fin_two hr0,
      h₀, h₁, hr]
  simp only [Set.mem_preimage, boundary, Set.mem_union, xAxis, yAxis, lowerHalf, D,
    Set.mem_ofPred_eq, key, h₁]
  simp [or_assoc]

/-- 円 C の最下点 y = log √3 + 1 - 2√3/3 は x 軸より上：2√3/3 < log √3 + 1
（log √3 ≥ 1 - 1/√3 による）。 -/
theorem radius_lt_center : 2 * √3 / 3 < Real.log √3 + 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hs0)
  rw [Real.log_inv] at hlog
  have hinv : (√3)⁻¹ = √3 / 3 :=
    (eq_inv_of_mul_eq_one_right (by linear_combination h3 / 3 : √3 * (√3 / 3) = 1)).symm
  rw [hinv] at hlog
  nlinarith

/-- 円 C 上の点は x 軸より上にある。 -/
theorem pos_of_mem_circle {X Y : ℝ}
    (h : (X - 2 * √3 / 3) ^ 2 + (Y - (Real.log √3 + 1)) ^ 2 = (2 * √3 / 3) ^ 2) : 0 < Y := by
  have := radius_lt_center
  have hr0 : 0 < 2 * √3 / 3 := by positivity
  by_contra hY
  push Not at hY
  nlinarith [sq_nonneg (X - 2 * √3 / 3)]

/-- 曲線 D は点 A での接線 y = (x - √3)/√3 + log √3 の下にある：x > 0 のとき
log x ≤ log √3 + (x - √3)√3/3（log t ≤ t - 1 で t = x/√3 とする）。 -/
theorem log_le_tangent {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.log √3 + (x - √3) * √3 / 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hs0)
  rw [Real.log_div hx.ne' hs0.ne'] at h
  have : x / √3 = x * √3 / 3 := by
    rw [div_eq_iff hs0.ne']
    linear_combination (-x / 3) * h3
  rw [this] at h
  linarith

/-- 円 C は点 A での接線の上にある：C 上の点 (X, Y) について
Y ≥ log √3 + (X - √3)√3/3 + (X - √3)²/2（TA→ ⊥ 接線と |TP| = |TA| から
2 AP→ · AT→ = |AP→|² となる）。 -/
theorem tangent_le_of_mem_circle {X Y : ℝ}
    (h : (X - 2 * √3 / 3) ^ 2 + (Y - (Real.log √3 + 1)) ^ 2 = (2 * √3 / 3) ^ 2) :
    Real.log √3 + (X - √3) * √3 / 3 + (X - √3) ^ 2 / 2 ≤ Y := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (Y - Real.log √3)]

/-- 円 C の下半分の点 (X, Y) は Y = log √3 + 1 - √((2√3/3)² - (X - 2√3/3)²) を満たす。 -/
theorem eq_of_mem_lowerHalf {X Y : ℝ}
    (h : (X - 2 * √3 / 3) ^ 2 + (Y - (Real.log √3 + 1)) ^ 2 = (2 * √3 / 3) ^ 2)
    (hY : Y ≤ Real.log √3 + 1) :
    Y = Real.log √3 + 1 - √((2 * √3 / 3) ^ 2 - (X - 2 * √3 / 3) ^ 2) := by
  rw [show (2 * √3 / 3) ^ 2 - (X - 2 * √3 / 3) ^ 2 = (Real.log √3 + 1 - Y) ^ 2 by linarith,
    Real.sqrt_sq (by linarith)]
  ring

/-- (X - 2√3/3)² ≤ (2√3/3)² のとき，点 (X, log √3 + 1 - √((2√3/3)² - (X - 2√3/3)²)) は
円 C の下半分にある。 -/
theorem mem_lowerHalf_of_le {X : ℝ} (hX : (X - 2 * √3 / 3) ^ 2 ≤ (2 * √3 / 3) ^ 2) :
    (X - 2 * √3 / 3) ^ 2 +
        (Real.log √3 + 1 - √((2 * √3 / 3) ^ 2 - (X - 2 * √3 / 3) ^ 2) - (Real.log √3 + 1)) ^ 2 =
      (2 * √3 / 3) ^ 2 ∧
      Real.log √3 + 1 - √((2 * √3 / 3) ^ 2 - (X - 2 * √3 / 3) ^ 2) ≤ Real.log √3 + 1 := by
  have hw := Real.sq_sqrt (sub_nonneg.2 hX)
  have hw0 := Real.sqrt_nonneg ((2 * √3 / 3) ^ 2 - (X - 2 * √3 / 3) ^ 2)
  constructor
  · rw [show ∀ w : ℝ, Real.log √3 + 1 - w - (Real.log √3 + 1) = -w by intro w; ring, neg_sq, hw]
    ring
  · linarith

/-- 0 ≤ X ≤ √3 のとき (X - 2√3/3)² ≤ (2√3/3)²（円 C の下半分は 0 ≤ x ≤ √3 の範囲にわたる）。 -/
theorem sq_le_of_mem_Icc {X : ℝ} (hX : X ∈ Set.Icc 0 √3) :
    (X - 2 * √3 / 3) ^ 2 ≤ (2 * √3 / 3) ^ 2 := by
  have hs0 : 0 < √3 := by positivity
  nlinarith [hX.1, hX.2]

/-- 0 ≤ x < √3 のとき，下側の境界（x 軸または曲線 D）は円 C の下半分より下にある：
log (max 1 x) < log √3 + 1 - √((2√3/3)² - (x - 2√3/3)²)。 -/
theorem lower_lt_upper {x : ℝ} (hx₀ : 0 ≤ x) (hx : x < √3) :
    Real.log (max 1 x) < Real.log √3 + 1 - √((2 * √3 / 3) ^ 2 - (x - 2 * √3 / 3) ^ 2) := by
  have hle := sq_le_of_mem_Icc ⟨hx₀, hx.le⟩
  rcases le_or_gt x 1 with h1 | h1
  · -- x ≤ 1 では下側は x 軸で，円 C は x 軸より上
    rw [max_eq_left h1, Real.log_one]
    have hr0 : 0 ≤ 2 * √3 / 3 := by positivity
    have hw : √((2 * √3 / 3) ^ 2 - (x - 2 * √3 / 3) ^ 2) ≤ 2 * √3 / 3 := by
      calc √((2 * √3 / 3) ^ 2 - (x - 2 * √3 / 3) ^ 2) ≤ √((2 * √3 / 3) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - 2 * √3 / 3)])
        _ = 2 * √3 / 3 := Real.sqrt_sq hr0
    linarith [radius_lt_center]
  · -- 1 < x < √3 では下側は曲線 D で，D は接線の下，円 C は接線の上（x ≠ √3 では真に上）
    rw [max_eq_right h1.le]
    have hC := tangent_le_of_mem_circle (mem_lowerHalf_of_le hle).1
    have hD := log_le_tangent (by linarith : 0 < x)
    have : 0 < (x - √3) ^ 2 := by
      have : x - √3 ≠ 0 := by linarith
      positivity
    linarith

/-- x = √3 では円 C の下半分は点 A(√3, log √3) を通る。 -/
theorem upper_sqrt3 :
    Real.log √3 + 1 - √((2 * √3 / 3) ^ 2 - (√3 - 2 * √3 / 3) ^ 2) = Real.log √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show (2 * √3 / 3) ^ 2 - (√3 - 2 * √3 / 3) ^ 2 = 1 by linear_combination h3 / 3,
    Real.sqrt_one]
  ring

/-- 領域（平面の点 (x, y) を `ℝ × ℝ` の元とみなす）は，0 ≤ x ≤ √3 で
log (max 1 x) ≤ y ≤ log √3 + 1 - √((2√3/3)² - (x - 2√3/3)²) の部分（下側は 0 ≤ x ≤ 1 で x 軸，
1 ≤ x ≤ √3 で曲線 D，上側は円 C の下半分）。 -/
theorem region_eq {C : Sphere Plane} (hr : C.radius = 2 * √3 / 3)
    (h₀ : C.center 0 = 2 * √3 / 3) (h₁ : C.center 1 = Real.log √3 + 1) :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' region C =
      {p | p.1 ∈ Set.Icc 0 √3 ∧ p.2 ∈ Set.Icc (Real.log (max 1 p.1))
        (Real.log √3 + 1 - √((2 * √3 / 3) ^ 2 - (p.1 - 2 * √3 / 3) ^ 2))} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have hs1 : 1 < √3 := by nlinarith
  have hl0 : 0 < Real.log √3 := Real.log_pos hs1
  have hu : Continuous fun x : ℝ ↦ Real.log (max 1 x) :=
    (continuous_const.max continuous_id).log fun x ↦ (lt_max_of_lt_left one_pos).ne'
  have hu0 (x : ℝ) : 0 ≤ Real.log (max 1 x) := Real.log_nonneg (le_max_left 1 x)
  rw [region, NyushiMath.preimage_toLp_fin_two_closure_enclosed]
  refine NyushiMath.closure_enclosed_eq_between hu (by fun_prop) hs0
    (fun x hx ↦ lower_lt_upper hx.1.le hx.2) ?_ ?_ ?_
  · -- 領域は境界と交わらない
    rintro ⟨x, y⟩ ⟨hx, h₁', h₂'⟩ hq
    dsimp only at hx h₁' h₂'
    rcases (mem_boundary_iff hr h₀ h₁ _).1 hq with hq | hq | ⟨hq, hqb⟩ | ⟨-, hq⟩
    · linarith [hu0 x]
    · exact hx.1.ne' hq
    · exact h₂'.ne (eq_of_mem_lowerHalf hq hqb)
    · have := Real.log_le_log hx.1 (le_max_right 1 x)
      dsimp only at hq
      linarith
  · -- 境界を含めた部分のうち境界上にない点は領域に入る
    rintro ⟨x, y⟩ ⟨hx₀, hx₁⟩ ⟨h₁', h₂'⟩ hq
    rw [Set.mem_compl_iff, mem_boundary_iff hr h₀ h₁] at hq
    dsimp only at hx₀ hx₁ h₁' h₂' hq
    push Not at hq
    obtain ⟨hy0, hx0, hC, hD⟩ := hq
    have hx : 0 < x := lt_of_le_of_ne hx₀ (Ne.symm hx0)
    have hxs : x < √3 := by
      refine lt_of_le_of_ne hx₁ ?_
      rintro rfl
      rw [upper_sqrt3] at h₂'
      rw [max_eq_right hs1.le] at h₁'
      exact hD hs0 (le_antisymm h₂' h₁')
    refine ⟨⟨hx, hxs⟩, lt_of_le_of_ne h₁' ?_, lt_of_le_of_ne h₂' ?_⟩
    · intro he
      dsimp only at he
      rcases le_or_gt x 1 with h1 | h1
      · rw [max_eq_left h1, Real.log_one] at he
        exact hy0 he.symm
      · rw [max_eq_right h1.le] at he
        exact hD hx he.symm
    · intro he
      dsimp only at he
      have hlh := mem_lowerHalf_of_le (sq_le_of_mem_Icc ⟨hx₀, hx₁⟩)
      rw [← he] at hlh
      exact (hC hlh.1).not_ge hlh.2
  · -- 領域の外の点を含む連結成分は有界でない
    rintro ⟨x, y⟩ hpS hR
    rw [mem_boundary_iff hr h₀ h₁] at hpS
    dsimp only at hpS
    push Not at hpS
    obtain ⟨hy0, hx0, hC, hD⟩ := hpS
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · -- x < 0：左向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp)
        (fun t ht hq ↦ ?_)
      rcases (mem_boundary_iff hr h₀ h₁ _).1 hq with hq | hq | ⟨hq, -⟩ | ⟨hq, -⟩ <;>
        dsimp only at hq
      · exact hy0 (by linarith)
      · linarith
      · nlinarith
      · linarith
    rcases lt_or_gt_of_ne (hD hx) with hyl | hyl
    · -- 曲線 D より下：右向きの半直線（D は右上がりで，円 C は D より上）
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 0)) (by simp)
        (fun t ht hq ↦ ?_)
      have hxt : 0 < x + t * 1 := by linarith
      have hlog := Real.log_le_log hx (by linarith : x ≤ x + t * 1)
      rcases (mem_boundary_iff hr h₀ h₁ _).1 hq with hq | hq | ⟨hq, -⟩ | ⟨-, hq⟩ <;>
        dsimp only at hq
      · exact hy0 (by linarith)
      · linarith
      · have := tangent_le_of_mem_circle hq
        have := log_le_tangent hxt
        nlinarith [sq_nonneg (x + t * 1 - √3)]
      · linarith
    rcases lt_or_gt_of_ne hy0 with hy | hy
    · -- D より上で x 軸より下：(x e⁻ᵗ, y - t) と y 軸に沿って下へ進む道
      refine NyushiMath.not_isBounded_connectedComponentIn_of_path
        (fun t ↦ (x * Real.exp (-t), y - t)) (by fun_prop) (by simp) (fun t ht hq ↦ ?_)
        (fun c ↦ ⟨|c| + |y| + 1, by positivity, Or.inr ?_⟩)
      · rcases (mem_boundary_iff hr h₀ h₁ _).1 hq with hq | hq | ⟨hq, -⟩ | ⟨-, hq⟩ <;>
          dsimp only at hq
        · linarith
        · exact (mul_pos hx (Real.exp_pos _)).ne' hq
        · linarith [pos_of_mem_circle hq]
        · rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at hq
          exact hD hx (by linarith)
      · dsimp only
        rw [abs_of_neg (by linarith [abs_nonneg c, abs_nonneg y])]
        linarith [le_abs_self c, neg_abs_le y]
    by_cases hA : √3 ≤ x ∧
        (2 * √3 / 3) ^ 2 < (x - 2 * √3 / 3) ^ 2 + (y - (Real.log √3 + 1)) ^ 2
    · -- x ≥ √3 で円 C の外：接線方向 (√3, 1) の半直線（C から遠ざかり，D より上にとどまる）
      obtain ⟨hxs, hout⟩ := hA
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (√3, 1)) (by simp)
        (fun t ht hq ↦ ?_)
      have hlx : Real.log √3 ≤ Real.log x := Real.log_le_log hs0 hxs
      rcases (mem_boundary_iff hr h₀ h₁ _).1 hq with hq | hq | ⟨hq, -⟩ | ⟨-, hq⟩ <;>
        dsimp only at hq
      · linarith
      · nlinarith
      · -- (√3, 1)·(P - T) = √3x - 3 + y - log √3 ≥ 0 なので中心からの距離は増える
        have hdot : 0 ≤ √3 * (x - 2 * √3 / 3) + (y - (Real.log √3 + 1)) := by nlinarith
        nlinarith [mul_nonneg ht hdot, sq_nonneg t]
      · -- log(x + √3t) ≤ log x + √3t/x ≤ log x + t
        have hxt : 0 < x + t * √3 := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hxt hx)
        rw [Real.log_div hxt.ne' hx.ne', div_sub_one hx.ne'] at h
        have h2 : (x + t * √3 - x) / x ≤ t := by
          rw [div_le_iff₀ hx]
          nlinarith [mul_nonneg ht (by linarith : 0 ≤ x - √3)]
        linarith
    · -- それ以外は円 C の下半分より上：上向きの半直線
      have hv : Real.log √3 + 1 - √((2 * √3 / 3) ^ 2 - (x - 2 * √3 / 3) ^ 2) < y := by
        have hcase : x < √3 ∨
            (x - 2 * √3 / 3) ^ 2 + (y - (Real.log √3 + 1)) ^ 2 ≤ (2 * √3 / 3) ^ 2 := by
          by_contra hc
          push Not at hc
          exact hA ⟨hc.1, hc.2⟩
        have hle : (x - 2 * √3 / 3) ^ 2 ≤ (2 * √3 / 3) ^ 2 := by
          rcases hcase with hc | hc
          · exact sq_le_of_mem_Icc ⟨hx.le, hc.le⟩
          · nlinarith [sq_nonneg (y - (Real.log √3 + 1))]
        have hne : y ≠ Real.log √3 + 1 - √((2 * √3 / 3) ^ 2 - (x - 2 * √3 / 3) ^ 2) := by
          intro he
          have hlh := mem_lowerHalf_of_le hle
          rw [← he] at hlh
          exact (hC hlh.1).not_ge hlh.2
        refine lt_of_le_of_ne ?_ (Ne.symm hne)
        rcases hcase with hc | hc
        · -- 0 < x < √3 で下側の境界より上なので，領域に入らないことから
          by_contra hlt
          push Not at hlt
          refine hR ⟨⟨hx, hc⟩, ?_, hlt⟩
          dsimp only
          rcases le_or_gt x 1 with h1 | h1
          · rw [max_eq_left h1, Real.log_one]
            exact hy
          · rwa [max_eq_right h1.le]
        · -- 円 C の周および内部の点
          have := Real.abs_le_sqrt (by linarith : (y - (Real.log √3 + 1)) ^ 2 ≤
            (2 * √3 / 3) ^ 2 - (x - 2 * √3 / 3) ^ 2)
          rw [abs_le] at this
          linarith [this.1]
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
        (fun t ht hq ↦ ?_)
      rcases (mem_boundary_iff hr h₀ h₁ _).1 hq with hq | hq | ⟨hq, hqb⟩ | ⟨-, hq⟩ <;>
        simp only [mul_zero, add_zero, mul_one] at hq
      · linarith
      · exact hx0 hq
      · simp only [mul_one] at hqb
        have := eq_of_mem_lowerHalf hq hqb
        linarith
      · linarith

/-- 円 C の下半分と x 軸の間で 0 ≤ x ≤ √3 の部分の面積：
∫_0^√3 √((2√3/3)² - (x - 2√3/3)²) dx = 4π/9 + √3/6。x - 2√3/3 = s と置き，半径 R = 2√3/3 の
半円の面積 πR²/2 から，中心からの距離 R cos(π/3) = √3/3 の弦で切り取られる弓形の面積の半分
R²(π/3 - sin(π/3) cos(π/3))/2 を除く（扇形 TLA と △ATN の面積の和に当たる）。 -/
theorem integral_upper :
    ∫ x in (0 : ℝ)..√3, √((2 * √3 / 3) ^ 2 - (x - 2 * √3 / 3) ^ 2) = 4 * π / 9 + √3 / 6 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set R := 2 * √3 / 3 with hR
  have hR0 : 0 ≤ R := by positivity
  have hc : Continuous fun x : ℝ ↦ √(R ^ 2 - x ^ 2) := by fun_prop
  have h1 := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ √(R ^ 2 - x ^ 2)) R
    (a := 0) (b := √3)
  rw [h1, zero_sub, show √3 - R = R * cos (π / 3) by rw [cos_pi_div_three, hR]; ring]
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-R) (R * cos (π / 3)))
    (hc.intervalIntegrable (μ := volume) (R * cos (π / 3)) R)
  have h4 := NyushiMath.integral_sqrt_sq_sub_sq_cos hR0 (φ := π / 3)
    ⟨by positivity, by linarith [pi_pos]⟩
  rw [intervalIntegral.integral_const_mul] at h4
  have h5 : R ^ 2 * (π / 3 - sin (π / 3) * cos (π / 3)) = 4 * π / 9 - √3 / 3 := by
    rw [sin_pi_div_three, cos_pi_div_three, hR]
    linear_combination (4 * π / 27 - √3 / 9) * h3
  have h6 : R ^ 2 = 4 / 3 := by
    rw [hR]
    linear_combination 4 / 9 * h3
  rw [h5] at h4
  have h7 : π * R ^ 2 / 2 = 2 * π / 3 := by
    rw [h6]
    ring
  rw [NyushiMath.integral_sqrt_sq_sub_sq_neg_self hR0, h7] at h2
  linarith

/-- 下側の境界（0 ≤ x ≤ 1 で x 軸，1 ≤ x ≤ √3 で曲線 D）と x 軸の間の面積：
∫_0^√3 log (max 1 x) dx = ∫_1^√3 log x dx = √3 log √3 - √3 + 1。 -/
theorem integral_lower : ∫ x in (0 : ℝ)..√3, Real.log (max 1 x) = √3 * Real.log √3 - √3 + 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hu : Continuous fun x : ℝ ↦ Real.log (max 1 x) :=
    (continuous_const.max continuous_id).log fun x ↦ (lt_max_of_lt_left one_pos).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable 0 1)
    (hu.intervalIntegrable 1 √3)]
  have e1 : ∫ x in (0 : ℝ)..1, Real.log (max 1 x) = ∫ x in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [max_eq_left hx.2, Real.log_one]
  have e2 : ∫ x in (1 : ℝ)..√3, Real.log (max 1 x) = ∫ x in (1 : ℝ)..√3, Real.log x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hs1] at hx
    simp only [max_eq_right hx.1]
  rw [e1, e2, integral_log]
  simp

/-- (3) a = √3 のとき，領域の面積は 11√3/6 - 1 - 4π/9。 -/
theorem part3 (r : ℝ) (C : Sphere Plane) (h : IsSetting √3 r C) :
    (volume (region C)).toReal = 11 * √3 / 6 - 1 - 4 * π / 9 := by
  obtain ⟨hr, h₀, h₁⟩ := center_eq_of_sqrt3 h
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hu : Continuous fun x : ℝ ↦ Real.log (max 1 x) :=
    (continuous_const.max continuous_id).log fun x ↦ (lt_max_of_lt_left one_pos).ne'
  have hw : Continuous fun x : ℝ ↦ √((2 * √3 / 3) ^ 2 - (x - 2 * √3 / 3) ^ 2) := by fun_prop
  have hv : Continuous fun x : ℝ ↦
      Real.log √3 + 1 - √((2 * √3 / 3) ^ 2 - (x - 2 * √3 / 3) ^ 2) := by fun_prop
  -- 面積は ∫_0^√3 {(円 C の下半分) - (x 軸または曲線 D)} dx
  rw [← NyushiMath.volume_preimage_toLp_fin_two, region_eq hr h₀ h₁,
    NyushiMath.area_between hu.measurable hv.measurable hs0 hu.integrableOn_Icc
      hv.integrableOn_Icc fun x hx ↦ ?_]
  · rw [intervalIntegral.integral_sub (hv.intervalIntegrable _ _) (hu.intervalIntegrable _ _),
      intervalIntegral.integral_sub intervalIntegrable_const (hw.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_upper, integral_lower, smul_eq_mul]
    ring
  · rcases eq_or_lt_of_le hx.2 with hx' | hx'
    · rw [hx', upper_sqrt3, max_eq_right (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])]
    · exact (lower_lt_upper hx.1 hx').le

namespace Alt.Relation

/-- (2) 別解（関係式 (a - r)√(1 + a²) = r による評価）：(a - r)√(1 + a²) = r で，a - r > 0，√(1 + a²) > 1 なので
r > a - r，すなわち r > a/2。 -/
theorem part2 (a r : ℝ) (C : Sphere Plane) (h : IsSetting a r C) : a / 2 < r := by
  obtain ⟨ha, -, -, hrt⟩ := center_and_eq h
  have hs : 1 < √(1 + a ^ 2) := (Real.lt_sqrt zero_le_one).2 (by nlinarith)
  have hra : 0 < a - r := sub_pos.2 h.2.2.2.2
  nlinarith [mul_lt_mul_of_pos_left hs hra]

end Alt.Relation

end NyushiMath.Chiba.Y2025.General.Problem06
