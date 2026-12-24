module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Area
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.InscribedAngle
import NyushiMath.Lib.Polygon
import NyushiMath.Lib.RegularPolygon
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Trigonometric

/-!
# 早稲田大学 2026年度入試 商学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Commerce/Problem01/README.md)

(2) の解 α₁，α₂，…，α₁₁ を `α : Fin 11 → ℂ` の `α 0`，`α 1`，…，`α 10` で表す。(3) の点 P₀，P₁，…，P₄ₙ を
`P : ℕ → Space` の `P 0`，`P 1`，…，`P (4 * n)` で表す（それより後の `P i` は使わない）。(4) の頂点
A₁，A₂，…，Aₙ を順に `A : Fin n → Space` の `A 0`，`A 1`，…，`A (n - 1)` で表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Commerce.Problem01

open EuclideanGeometry MeasureTheory Polynomial Real RealInnerProductSpace

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-! ### (1) -/

/-- 設定：O を中心とする半径 1 の円に，∠A が鈍角である三角形 ABC が内接していて，∠C = α。 -/
def Setting (α : ℝ) (O A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ (dist A O = 1 ∧ dist B O = 1 ∧ dist C O = 1) ∧
    π / 2 < ∠ B A C ∧ ∠ A C B = α

/-- O を中心とする半径 1 の円の，点 Z を含まない弧 XY：円周上の点のうち，直線 XY に関して Z と反対側に
あるもの全体（両端 X，Y を含む）。 -/
def arc (O X Y Z : Plane) : Set Plane := {Q | dist Q O = 1 ∧ line[ℝ, X, Y].WOppSide Z Q}

/-- 点 P を含まない弧 AB と 2 つの弦 AP，BP の和集合。 -/
def boundary (O A B P : Plane) : Set Plane := arc O A B P ∪ segment ℝ A P ∪ segment ℝ B P

/-- 点 P を含まない弧 AB と 2 つの弦 AP，BP で囲まれる部分：これらの上にない点のうち，これらを横切らずに
行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれる部分は境界を含む）。 -/
def region (O A B P : Plane) : Set Plane :=
  closure {p | p ∉ boundary O A B P ∧
    Bornology.IsBounded (connectedComponentIn (boundary O A B P)ᶜ p)}

/-- (1) の対象：点 P が A を含まない弧 BC 上を動くとき（弦 BP があるので P ≠ B）の，面積 D の値全体。 -/
def areas (O A B C : Plane) : Set ℝ :=
  {D | ∃ P ∈ arc O B C A, P ≠ B ∧ D = (volume (region O A B P)).toReal}

/-- 0 < α < π/2 のとき，設定をみたす三角形が存在する。 -/
theorem exists_setting {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2)) :
    ∃ O A B C : Plane, Setting α O A B C := by
  obtain ⟨h0, h1⟩ := hα
  -- 単位円周上に，偏角 0，2α，α - π/2 の点 A，B，C をとる。
  have hd : ∀ t, dist (!₂[cos t, sin t] : Plane) 0 = 1 := fun t ↦ by
    rw [dist_zero_right, NyushiMath.norm_eq_fin_two]
    simp
  have hs : ∀ t, (!₂[cos t, sin t] : Plane) - 0 = (1 : ℝ) • !₂[cos t, sin t] := fun t ↦ by simp
  have hs' : ∀ t, (!₂[cos t, sin t] : Plane) - 0 =
      (1 : ℝ) • !₂[cos (t + 2 * π), sin (t + 2 * π)] := fun t ↦ by simp
  refine ⟨0, !₂[cos 0, sin 0], !₂[cos (2 * α), sin (2 * α)],
    !₂[cos (α - π / 2), sin (α - π / 2)], ?_, ⟨hd _, hd _, hd _⟩, ?_, ?_⟩
  · rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_two]
    have h : 0 < 2 * sin α * cos α :=
      mul_pos (mul_pos two_pos (sin_pos_of_pos_of_lt_pi h0 (by linarith)))
        (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩)
    refine ne_of_gt (h.trans_eq ?_)
    simp only [cos_zero, sin_zero, cos_sub_pi_div_two, sin_sub_pi_div_two, cos_two_mul, sin_two_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (2 * cos α) * sin_sq_add_cos_sq α
  · rw [angle_comm, NyushiMath.angle_eq_pi_sub_of_arg one_pos (by linarith) (by linarith)
      (by linarith) (hs _) (hs _) (hs _)]
    linarith
  · rw [angle_comm, NyushiMath.angle_eq_pi_sub_of_arg one_pos (by linarith) (by linarith)
      (by linarith) (hs (2 * α)) (hs' (α - π / 2)) (hs' 0)]
    ring

/-- 外積 AB→ × AZ→：三角形 ABZ の符号付き面積の 2 倍で，直線 AB のどちら側に Z があるかを符号で表す。 -/
def cross (A B Z : Plane) : ℝ := (B 0 - A 0) * (Z 1 - A 1) - (B 1 - A 1) * (Z 0 - A 0)

/-- 三角形 ABX の頂点を基準に，点 Z は Z = aA + bB + xX（a + b + x = 1）と表せる。係数は三角形 ZBX，AZX，
ABZ の符号付き面積の，三角形 ABX の符号付き面積に対する比。 -/
theorem exists_weights {A B X : Plane} (h : cross A B X ≠ 0) (Z : Plane) :
    cross B X Z / cross A B X + cross X A Z / cross A B X + cross A B Z / cross A B X = 1 ∧
      Z = (cross B X Z / cross A B X) • A + (cross X A Z / cross A B X) • B +
        (cross A B Z / cross A B X) • X := by
  constructor
  · rw [← add_div, ← add_div, div_eq_one_iff_eq h]
    unfold cross
    ring
  · ext i
    rw [← mul_right_inj' h]
    have h1 : ∀ c d : ℝ, cross A B X * (c / cross A B X * d) = c * d := fun c d ↦ by
      rw [← mul_assoc, mul_div_cancel₀ _ h]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, h1]
    unfold cross
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> ring

/-- 点 Z が Z = aA + bB + xX（a + b + x = 1）と表されるときの外積。 -/
theorem cross_weights (A B X : Plane) {a b x : ℝ} (h : a + b + x = 1) :
    cross B X (a • A + b • B + x • X) = a * cross A B X ∧
      cross X A (a • A + b • B + x • X) = b * cross A B X ∧
        cross A B (a • A + b • B + x • X) = x * cross A B X := by
  obtain rfl : a = 1 - b - x := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp [cross] <;> ring

/-- A，B を入れ替えると外積の符号が変わる。 -/
theorem cross_swap (A B Z : Plane) : cross B A Z = -cross A B Z := by unfold cross; ring

/-- 頂点を順に回しても外積は変わらない。 -/
theorem cross_rotate (A B Z : Plane) : cross B Z A = cross A B Z := by unfold cross; ring

/-- 外積は点について連続。 -/
theorem continuous_cross (A B : Plane) : Continuous fun Z ↦ cross A B Z := by
  unfold cross
  fun_prop

/-- 円周上の点 B から見て，円の 2 点 A，X に向かう向きと逆の向き（両方の係数が 0 以下）に進むと円の外に出る：
Z = B + a(A - B) + x(X - B)（a ≦ 0，x ≦ 0）が円の周または内部にあるのは Z = B のときだけ。 -/
theorem eq_of_nonpos_of_nonpos {O A B X Z : Plane} {a x : ℝ} (hB : dist B O = 1)
    (hA : dist A O ≤ 1) (hX : dist X O ≤ 1) (hZ : dist Z O ≤ 1)
    (h : Z = a • A + (1 - a - x) • B + x • X) (ha : a ≤ 0) (hx : x ≤ 0) : Z = B := by
  have key : ∀ Y : Plane, dist Y O ≤ 1 → ‖Y - B‖ ^ 2 + 2 * ⟪Y - B, B - O⟫ ≤ 0 := fun Y hY ↦ by
    have h1 := norm_add_sq_real (Y - B) (B - O)
    rw [sub_add_sub_cancel, ← dist_eq_norm Y O, ← dist_eq_norm B O, hB] at h1
    nlinarith [dist_nonneg (x := Y) (y := O)]
  have hZB : Z - B = a • (A - B) + x • (X - B) := by rw [h]; module
  have h1 := key Z hZ
  have h2 := key A hA
  have h3 := key X hX
  have h4 : ⟪Z - B, B - O⟫ = a * ⟪A - B, B - O⟫ + x * ⟪X - B, B - O⟫ := by
    rw [hZB, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h5 : 0 ≤ a * ⟪A - B, B - O⟫ := mul_nonneg_of_nonpos_of_nonpos ha (by nlinarith)
  have h6 : 0 ≤ x * ⟪X - B, B - O⟫ := mul_nonneg_of_nonpos_of_nonpos hx (by nlinarith)
  have h7 : ‖Z - B‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7))

/-- 直線 AB 上にない点 P と，直線 AB に関して反対側（直線上を含む）に Z があるのは，外積の比が 0 以下の
とき。 -/
theorem wOppSide_iff {A B P : Plane} (h : cross A B P ≠ 0) (Z : Plane) :
    line[ℝ, A, B].WOppSide P Z ↔ cross A B Z / cross A B P ≤ 0 := by
  have hAB : A ≠ B := by
    rintro rfl
    exact h (by unfold cross; ring)
  have hline : ∀ Y, Y ∈ line[ℝ, A, B] ↔ cross A B Y = 0 := fun Y ↦ by
    rw [← SetLike.mem_coe, NyushiMath.coe_affineSpan_pair_eq_fin_two hAB]
    simp only [Set.mem_ofPred_eq, cross]
    constructor <;> intro h <;> linear_combination -h
  have hcr : ∀ t, cross A B (AffineMap.lineMap P Z t) =
      (1 - t) * cross A B P + t * cross A B Z := fun t ↦ by
    simp [cross, AffineMap.lineMap_apply_module]
    ring
  rw [AffineSubspace.wOppSide_iff_exists_wbtw]
  constructor
  · rintro ⟨_, hY, t, ⟨h0, h1⟩, rfl⟩
    rw [hline, hcr] at hY
    have ht : 0 < t := h0.lt_of_ne fun h' ↦ h (by rw [← h'] at hY; linarith)
    have h2 : cross A B Z / cross A B P = -((1 - t) / t) := by
      field_simp
      linear_combination hY
    rw [h2]
    exact neg_nonpos.2 (div_nonneg (by linarith) h0)
  · intro hx
    set x := cross A B Z / cross A B P with hxdef
    have hZ : cross A B Z = x * cross A B P := by rw [hxdef, div_mul_cancel₀ _ h]
    have h1 : 0 < 1 - x := by linarith
    refine ⟨AffineMap.lineMap P Z (1 / (1 - x)), ?_, _,
      ⟨by positivity, (div_le_one h1).2 (by linarith)⟩, rfl⟩
    rw [hline, hcr, hZ]
    field_simp
    ring

/-- 線分 AX は，Z = aA + bB + xX と表したときに a ≧ 0，b = 0，x ≧ 0 となる点 Z の全体。 -/
theorem mem_segment_iff {A B X : Plane} (h : cross A B X ≠ 0) (Z : Plane) :
    Z ∈ segment ℝ A X ↔ 0 ≤ cross B X Z / cross A B X ∧ cross X A Z / cross A B X = 0 ∧
      0 ≤ cross A B Z / cross A B X := by
  constructor
  · rintro ⟨a, x, ha, hx, hax, rfl⟩
    obtain ⟨h1, h2, h3⟩ := cross_weights A B X (a := a) (b := 0) (x := x) (by linarith)
    rw [zero_smul, add_zero] at h1 h2 h3
    rw [h1, h2, h3, mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h,
      mul_div_cancel_right₀ _ h]
    exact ⟨ha, rfl, hx⟩
  · rintro ⟨ha, hb, hx⟩
    obtain ⟨h1, h2⟩ := exists_weights h Z
    rw [hb] at h1 h2
    exact ⟨_, _, ha, hx, by linarith, by rw [zero_smul, add_zero] at h2; exact h2.symm⟩

/-- 円の周と内部のうち，直線 BX に関して A の側，直線 AX に関して B の側にある部分（境界を含む）。X が円周上の点 P
なら弧 AB と弦 AP，BP で囲まれる部分，X = O なら扇形 OAB になる。 -/
def piece (O A B X : Plane) : Set Plane :=
  {Z | dist Z O ≤ 1 ∧ 0 ≤ cross B X Z / cross A B X ∧ 0 ≤ cross X A Z / cross A B X}

/-- 円の周と内部のうち，直線 AB に関して X と反対側にある部分（弓形。境界を含む）。 -/
def bow (O A B X : Plane) : Set Plane := {Z | dist Z O ≤ 1 ∧ cross A B Z / cross A B X ≤ 0}

/-- 円の周と内部の点 Z を Z = aA + bB + xX と表すと，a ≦ 0，x ≦ 0 となるのは Z = B のときだけ
（`eq_of_nonpos_of_nonpos`）。 -/
theorem eq_of_weights_nonpos {O A B X Z : Plane} (hA : dist A O ≤ 1) (hB : dist B O = 1)
    (hX : dist X O ≤ 1) (h : cross A B X ≠ 0) (hZ : dist Z O ≤ 1)
    (ha : cross B X Z / cross A B X ≤ 0) (hx : cross A B Z / cross A B X ≤ 0) : Z = B := by
  obtain ⟨h1, h2⟩ := exists_weights h Z
  refine eq_of_nonpos_of_nonpos hB hA hX hZ (h2.trans ?_) ha hx
  rw [show cross X A Z / cross A B X =
    1 - cross B X Z / cross A B X - cross A B Z / cross A B X by linarith]

/-- 円の周と内部の点 Z を Z = aA + bB + xX と表すと，b ≦ 0，x ≦ 0 となるのは Z = A のときだけ
（`eq_of_weights_nonpos` で A と B を入れ替えたもの）。 -/
theorem eq_of_weights_nonpos' {O A B X Z : Plane} (hA : dist A O = 1) (hB : dist B O ≤ 1)
    (hX : dist X O ≤ 1) (h : cross A B X ≠ 0) (hZ : dist Z O ≤ 1)
    (hb : cross X A Z / cross A B X ≤ 0) (hx : cross A B Z / cross A B X ≤ 0) : Z = A := by
  refine eq_of_weights_nonpos hB hA hX (by rw [cross_swap]; exact neg_ne_zero.2 h) hZ ?_ ?_
  · rwa [cross_swap X A, cross_swap A B, neg_div_neg_eq]
  · rwa [cross_swap A B, cross_swap A B, neg_div_neg_eq]

/-- 弓形の点を Z = aA + bB + xX と表すと，a ≧ 0，b ≧ 0。 -/
theorem nonneg_of_mem_bow {O A B X Z : Plane} (hA : dist A O = 1) (hB : dist B O = 1)
    (hX : dist X O ≤ 1) (h : cross A B X ≠ 0) (hZ : Z ∈ bow O A B X) :
    0 ≤ cross B X Z / cross A B X ∧ 0 ≤ cross X A Z / cross A B X := by
  constructor
  · by_contra! ha
    rw [eq_of_weights_nonpos hA.le hB hX h hZ.1 ha.le hZ.2,
      show cross B X B = 0 by unfold cross; ring, zero_div] at ha
    exact ha.false
  · by_contra! hb
    rw [eq_of_weights_nonpos' hA hB.le hX h hZ.1 hb.le hZ.2,
      show cross X A A = 0 by unfold cross; ring, zero_div] at hb
    exact hb.false

/-- 円周上の点 A，B，P に対し，Z = aA + bB + xP（a + b + x = 1）なら
OZ² = 1 - (ab AB² + ax AP² + bx BP²)。 -/
theorem dist_sq_weights {O A B P : Plane} (hA : dist A O = 1) (hB : dist B O = 1)
    (hP : dist P O = 1) {a b x : ℝ} (h : a + b + x = 1) :
    dist (a • A + b • B + x • P) O ^ 2 =
      1 - (a * b * dist A B ^ 2 + a * x * dist A P ^ 2 + b * x * dist B P ^ 2) := by
  have h1 : dist A O ^ 2 = 1 := by rw [hA, one_pow]
  have h2 : dist B O ^ 2 = 1 := by rw [hB, one_pow]
  have h3 : dist P O ^ 2 = 1 := by rw [hP, one_pow]
  rw [NyushiMath.dist_sq_eq_fin_two] at h1 h2 h3
  simp only [NyushiMath.dist_sq_eq_fin_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain rfl : a = 1 - b - x := by linarith
  linear_combination (1 - b - x) * h1 + b * h2 + x * h3

/-- 外積が 0 でない 3 点は互いに異なる。 -/
theorem ne_of_cross_ne_zero {A B X : Plane} (h : cross A B X ≠ 0) : A ≠ B ∧ B ≠ X := by
  constructor <;> rintro rfl <;> exact h (by unfold cross; ring)

/-- 三角形 ABX は，Z = aA + bB + xX と表したときに a，b，x ≧ 0 となる点 Z の全体。 -/
theorem mem_triangle_iff {A B X : Plane} (h : cross A B X ≠ 0) (Z : Plane) :
    Z ∈ convexHull ℝ {A, B, X} ↔ 0 ≤ cross B X Z / cross A B X ∧
      0 ≤ cross X A Z / cross A B X ∧ 0 ≤ cross A B Z / cross A B X := by
  rw [NyushiMath.mem_convexHull_triangle_iff]
  constructor
  · rintro ⟨b, x, hb, hx, hbx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := cross_weights A B X (a := 1 - b - x) (b := b) (x := x) (by ring)
    rw [show A + b • (B - A) + x • (X - A) = (1 - b - x) • A + b • B + x • X by module, h1, h2, h3,
      mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h]
    exact ⟨by linarith, hb, hx⟩
  · rintro ⟨ha, hb, hx⟩
    obtain ⟨h1, h2⟩ := exists_weights h Z
    refine ⟨_, _, hb, hx, by linarith, ?_⟩
    nth_rw 1 [h2]
    rw [show cross B X Z / cross A B X =
      1 - cross X A Z / cross A B X - cross A B Z / cross A B X by linarith]
    module

/-- 外積の比は，点 Z を直線上で動かすと 1 次式で変わる。 -/
theorem cross_combo (A B Y Z : Plane) {s t : ℝ} (h : s + t = 1) :
    cross A B (s • Y + t • Z) = s * cross A B Y + t * cross A B Z := by
  obtain rfl : s = 1 - t := by linarith
  simp [cross]
  ring

/-- 直線 AB の片側（境界を含む）は凸な閉集合。 -/
theorem convex_isClosed_halfPlane (A B : Plane) (d : ℝ) :
    Convex ℝ {Z | 0 ≤ cross A B Z / d} ∧ IsClosed {Z | 0 ≤ cross A B Z / d} := by
  refine ⟨fun Y hY Z hZ s t hs ht hst ↦ ?_, isClosed_le continuous_const
    ((continuous_cross A B).div_const d)⟩
  rw [Set.mem_ofPred_eq, cross_combo A B Y Z hst, add_div, mul_div_assoc, mul_div_assoc]
  exact add_nonneg (mul_nonneg hs hY) (mul_nonneg ht hZ)

/-- `piece` は有界な凸の閉集合。 -/
theorem piece_props (O A B X : Plane) :
    Convex ℝ (piece O A B X) ∧ IsCompact (piece O A B X) := by
  have h : piece O A B X = Metric.closedBall O 1 ∩
      ({Z | 0 ≤ cross B X Z / cross A B X} ∩ {Z | 0 ≤ cross X A Z / cross A B X}) := rfl
  obtain ⟨c1, i1⟩ := convex_isClosed_halfPlane B X (cross A B X)
  obtain ⟨c2, i2⟩ := convex_isClosed_halfPlane X A (cross A B X)
  rw [h]
  exact ⟨(convex_closedBall O 1).inter (c1.inter c2),
    (isCompact_closedBall O 1).inter_right (i1.inter i2)⟩

/-- 図形の内部の点 Z では，図形全体で 0 以上である 1 次式（直線 AB の片側を表す式）は正になる：0 だと，点 Y
（式の値が正）と反対の向きに少し動いた点で負になる。 -/
theorem pos_of_mem_interior {K : Set Plane} {A B Y Z : Plane} {d : ℝ}
    (hK : ∀ Z ∈ K, 0 ≤ cross A B Z / d) (hY : 0 < cross A B Y / d) (hZ : Z ∈ interior K) :
    0 < cross A B Z / d := by
  refine (hK Z (interior_subset hZ)).lt_of_ne fun h0 ↦ ?_
  have hc : Continuous fun t : ℝ ↦ (1 + t) • Z + (-t) • Y := by fun_prop
  have hnhds : ∀ᶠ t : ℝ in nhds 0, (1 + t) • Z + (-t) • Y ∈ interior K :=
    hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by simpa using hZ))
  obtain ⟨t, ht, ht0⟩ := ((hnhds.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  have h1 := hK _ (interior_subset ht)
  rw [cross_combo A B Z Y (by ring), add_div, mul_div_assoc, mul_div_assoc, ← h0] at h1
  have : 0 < t * (cross A B Y / d) := mul_pos ht0 hY
  linarith

/-- `piece` の内部は，円の内部のうち，直線 BX，AX に関して（直線上を除いて）A の側，B の側にある部分。 -/
theorem interior_piece {O A B X : Plane} (h : cross A B X ≠ 0) :
    interior (piece O A B X) =
      {Z | dist Z O < 1 ∧ 0 < cross B X Z / cross A B X ∧ 0 < cross X A Z / cross A B X} := by
  apply subset_antisymm
  · intro Z hZ
    have h1 : Z ∈ interior (Metric.closedBall O 1) :=
      interior_mono (show piece O A B X ⊆ Metric.closedBall O 1 from fun _ h ↦ h.1) hZ
    rw [interior_closedBall O one_ne_zero] at h1
    refine ⟨h1, pos_of_mem_interior (fun _ (h : _ ∧ _ ∧ _) ↦ h.2.1) (Y := A) ?_ hZ,
      pos_of_mem_interior (fun _ (h : _ ∧ _ ∧ _) ↦ h.2.2) (Y := B) ?_ hZ⟩
    · rw [cross_rotate, div_self h]; exact one_pos
    · rw [← cross_rotate X A B, div_self h]; exact one_pos
  · refine interior_maximal (fun Z h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩) ?_
    exact (isOpen_lt (continuous_id.dist continuous_const) continuous_const).and
      ((isOpen_lt continuous_const ((continuous_cross B X).div_const _)).and
        (isOpen_lt continuous_const ((continuous_cross X A).div_const _)))

/-- 点 P が円周上にあるとき，`piece` の周は，P を含まない弧 AB と 2 つの弦 AP，BP の和集合。 -/
theorem frontier_piece {O A B P : Plane} (hA : dist A O = 1) (hB : dist B O = 1)
    (hP : dist P O = 1) (h : cross A B P ≠ 0) :
    frontier (piece O A B P) = boundary O A B P := by
  have h' : cross B A P ≠ 0 := by rw [cross_swap]; exact neg_ne_zero.2 h
  have hAP : segment ℝ A P ⊆ Metric.closedBall O 1 :=
    (convex_closedBall O 1).segment_subset hA.le hP.le
  have hBP : segment ℝ B P ⊆ Metric.closedBall O 1 :=
    (convex_closedBall O 1).segment_subset hB.le hP.le
  have hmB : ∀ Z, Z ∈ segment ℝ B P ↔ 0 ≤ cross P A Z / cross A B P ∧
      cross B P Z / cross A B P = 0 ∧ 0 ≤ cross A B Z / cross A B P := fun Z ↦ by
    rw [mem_segment_iff h' Z, cross_swap A B, cross_swap P A, cross_swap B P, cross_swap A B,
      neg_div_neg_eq, neg_div_neg_eq, neg_div_neg_eq]
  rw [(piece_props O A B P).2.isClosed.frontier_eq, interior_piece h]
  ext Z
  simp only [Set.mem_sdiff, boundary, arc, Set.mem_union, wOppSide_iff h, mem_segment_iff h,
    hmB, Set.mem_ofPred_eq, not_and_or, not_lt]
  obtain ⟨h1, h2⟩ := exists_weights h Z
  constructor
  · rintro ⟨⟨hd, ha, hb⟩, hZ⟩
    rcases le_or_gt (cross A B Z / cross A B P) 0 with hx | hx
    · -- 直線 AB に関して P と反対側：弧 AB の上にあるか，端点 A，B。
      refine .inl (.inl ⟨?_, hx⟩)
      rcases hZ with hZ | hZ | hZ
      · exact le_antisymm hd hZ
      · rw [eq_of_weights_nonpos hA.le hB hP.le h hd hZ hx, hB]
      · rw [eq_of_weights_nonpos' hA hB.le hP.le h hd hZ hx, hA]
    · rcases hZ with hZ | hZ | hZ
      · -- 円周上にあるのは点 P だけ。
        have h3 := dist_sq_weights hA hB hP h1
        rw [← h2, le_antisymm hd hZ, one_pow] at h3
        have hBP : 0 < dist B P := dist_pos.2 (ne_of_cross_ne_zero h).2
        have h4 : cross P A Z / cross A B P * (cross A B Z / cross A B P * dist B P ^ 2) ≤ 0 := by
          have := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (dist A B))
          have := mul_nonneg (mul_nonneg ha hx.le) (sq_nonneg (dist A P))
          linarith
        exact .inl (.inr ⟨ha, le_antisymm (nonpos_of_mul_nonpos_left h4 (by positivity)) hb, hx.le⟩)
      · exact .inr ⟨hb, le_antisymm hZ ha, hx.le⟩
      · exact .inl (.inr ⟨ha, le_antisymm hZ hb, hx.le⟩)
  · rintro ((⟨hd, hx⟩ | ⟨ha, hb, hx⟩) | ⟨hb, ha, hx⟩)
    · exact ⟨⟨hd.le, nonneg_of_mem_bow hA hB hP.le h ⟨hd.le, hx⟩⟩, .inl hd.ge⟩
    · exact ⟨⟨hAP ((mem_segment_iff h Z).2 ⟨ha, hb, hx⟩), ha, hb.ge⟩, .inr (.inr hb.le)⟩
    · exact ⟨⟨hBP ((hmB Z).2 ⟨hb, ha, hx⟩), ha.ge, hb⟩, .inr (.inl ha.le)⟩

/-- 点 P を含まない弧 AB と 2 つの弦 AP，BP で囲まれる部分は `piece`：凸な図形の周で囲まれる部分は，その図形の
内部。 -/
theorem region_eq_piece {O A B P : Plane} (hA : dist A O = 1) (hB : dist B O = 1)
    (hP : dist P O = 1) (h : cross A B P ≠ 0) : region O A B P = piece O A B P := by
  obtain ⟨hc, hK⟩ := piece_props O A B P
  -- 三角形 ABP の重心は内部の点
  have hne : (interior (piece O A B P)).Nonempty := by
    obtain ⟨h1, h2, h3⟩ := cross_weights A B P (a := 1 / 3) (b := 1 / 3) (x := 1 / 3) (by norm_num)
    refine ⟨(1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • P, ?_⟩
    rw [interior_piece h, Set.mem_ofPred_eq, h1, h2, mul_div_cancel_right₀ _ h]
    refine ⟨(sq_lt_one_iff₀ dist_nonneg).1 ?_, by norm_num, by norm_num⟩
    rw [dist_sq_weights hA hB hP (by norm_num)]
    have := dist_pos.2 (ne_of_cross_ne_zero h).1
    have : 0 < dist A B ^ 2 := by positivity
    nlinarith [sq_nonneg (dist A P), sq_nonneg (dist B P)]
  rw [region, ← frontier_piece hA hB hP h,
    NyushiMath.enclosed_frontier_eq_interior hc hK.isBounded (hne.mono interior_subset),
    hc.closure_interior_eq_closure_of_nonempty_interior hne, hK.isClosed.closure_eq]

/-- `piece` を直線 AB で弓形と三角形 ABX に分けると，面積は（弓形の面積）+（三角形 ABX の面積）。 -/
theorem volume_piece {O A B X : Plane} (hA : dist A O = 1) (hB : dist B O = 1)
    (hX : dist X O ≤ 1) (h : cross A B X ≠ 0) :
    (volume (piece O A B X)).toReal = (volume (bow O A B X)).toReal + |cross A B X| / 2 := by
  have hT : convexHull ℝ {A, B, X} ⊆ Metric.closedBall O 1 :=
    convexHull_min (by rintro _ (rfl | rfl | rfl) <;> [exact hA.le; exact hB.le; exact hX])
      (convex_closedBall O 1)
  have hK : piece O A B X = bow O A B X ∪ convexHull ℝ {A, B, X} := by
    ext Z
    rw [Set.mem_union, mem_triangle_iff h]
    constructor
    · rintro ⟨hd, ha, hb⟩
      rcases le_total (cross A B Z / cross A B X) 0 with hx | hx
      · exact .inl ⟨hd, hx⟩
      · exact .inr ⟨ha, hb, hx⟩
    · rintro (hZ | hZ)
      · exact ⟨hZ.1, nonneg_of_mem_bow hA hB hX h hZ⟩
      · exact ⟨hT ((mem_triangle_iff h Z).2 hZ), hZ.1, hZ.2.1⟩
  have hbow : IsCompact (bow O A B X) := (isCompact_closedBall O 1).inter_right
    (isClosed_le ((continuous_cross A B).div_const _) continuous_const)
  rw [hK, NyushiMath.volume_union_of_inter_subset_affineSpan_pair (by simp) volume hbow
    (Set.Finite.isCompact_convexHull ℝ (by simp)) (P := A) (Q := B),
    NyushiMath.area_triangle_fin_two]
  · congr 3
    unfold cross
    ring
  · rintro Z ⟨hZ, hZ'⟩
    have hx := le_antisymm hZ.2 ((mem_triangle_iff h Z).1 hZ').2.2
    rw [NyushiMath.coe_affineSpan_pair_eq_fin_two (ne_of_cross_ne_zero h).1, Set.mem_ofPred_eq]
    have := (div_eq_zero_iff.1 hx).resolve_right h
    unfold cross at this
    linear_combination -this

/-- 直線 AB に関して同じ側にある 2 点 X，Y について，反対側の弓形は同じ。 -/
theorem bow_congr {O A B X Y : Plane} (h : 0 < cross A B X * cross A B Y) :
    bow O A B X = bow O A B Y := by
  have hX : cross A B X ≠ 0 := left_ne_zero_of_mul h.ne'
  have hY : cross A B Y ≠ 0 := right_ne_zero_of_mul h.ne'
  have hXY : 0 < cross A B X / cross A B Y := by
    rw [← mul_div_mul_right _ _ hY]
    exact div_pos h (mul_self_pos.2 hY)
  ext Z
  have : cross A B Z / cross A B Y = cross A B Z / cross A B X * (cross A B X / cross A B Y) := by
    field_simp
  rw [bow, bow, Set.mem_ofPred_eq, Set.mem_ofPred_eq, this]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ mul_nonpos_of_nonpos_of_nonneg h hXY.le, fun h ↦ ?_⟩
  exact nonpos_of_mul_nonpos_left h hXY

/-- 中心角 2α（0 < α < π/2）の扇形 OAB の面積は α。A，B の偏角を p，p + 2α とする。 -/
theorem volume_sector {O A B : Plane} {α p : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2))
    (hA : A - O = (1 : ℝ) • !₂[cos p, sin p])
    (hB : B - O = (1 : ℝ) • !₂[cos (p + 2 * α), sin (p + 2 * α)]) :
    (volume (piece O A B O)).toReal = α ∧ cross A B O = sin (2 * α) := by
  obtain ⟨hA0, hA1⟩ := NyushiMath.coord_of_sub_eq_smul hA
  obtain ⟨hB0, hB1⟩ := NyushiMath.coord_of_sub_eq_smul hB
  have hO : cross A B O = sin (2 * α) := by
    rw [show 2 * α = p + 2 * α - p by ring, sin_sub, cross, hA0, hA1, hB0, hB1]
    ring
  have hs : 0 < sin (2 * α) := sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
  refine ⟨?_, hO⟩
  rw [← NyushiMath.volume_preimage_toLp_fin_two]
  have hset : (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' piece O A B O =
      {z : ℝ × ℝ | (z.1 - O 0) ^ 2 + (z.2 - O 1) ^ 2 ≤ 1 ^ 2 ∧
        0 ≤ (z.2 - O 1) * cos p - (z.1 - O 0) * sin p ∧
        0 ≤ (z.1 - O 0) * sin (p + 2 * α) - (z.2 - O 1) * cos (p + 2 * α)} := by
    ext z
    rw [Set.mem_preimage, piece, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hO,
      le_div_iff₀ hs, le_div_iff₀ hs, zero_mul,
      ← sq_le_sq₀ dist_nonneg zero_le_one, NyushiMath.dist_sq_eq_fin_two]
    have e1 : cross B O !₂[z.1, z.2] =
        (z.1 - O 0) * sin (p + 2 * α) - (z.2 - O 1) * cos (p + 2 * α) := by
      simp only [cross, hB0, hB1, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have e2 : cross O A !₂[z.1, z.2] = (z.2 - O 1) * cos p - (z.1 - O 0) * sin p := by
      simp only [cross, hA0, hA1, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e1, e2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hset, NyushiMath.volume_disk_inter_halfPlanes (O 0, O 1) zero_le_one (by linarith [hα.1])
    (by linarith [hα.2]), ENNReal.toReal_ofReal (by linarith [hα.1])]
  ring

/-- 円周角と中心角：中心 O，半径 1 の円周上の 3 点 X，Y，Z について，θ = ∠XZY とおくと
OX→ · OY→ = 2cos²θ - 1（= cos 2θ）。また (XY→ × XO→)(ZX · ZY)² = 2cosθ (ZX · ZY)(XY→ × XZ→) なので，O が
直線 XY に関して Z と同じ側にあるのは θ が鋭角のとき，反対側にあるのは θ が鈍角のとき。 -/
theorem inscribed_angle {O X Y Z : Plane} (hX : dist X O = 1) (hY : dist Y O = 1)
    (hZ : dist Z O = 1) (h : cross X Y Z ≠ 0) :
    ⟪X - O, Y - O⟫ = 2 * cos (∠ X Z Y) ^ 2 - 1 ∧
      cross X Y O * (dist X Z * dist Y Z) ^ 2 =
        2 * cos (∠ X Z Y) * (dist X Z * dist Y Z) * cross X Y Z := by
  obtain ⟨u, -, hu⟩ := NyushiMath.exists_sub_eq_polar_fin_two hX 0
  obtain ⟨v, -, hv⟩ := NyushiMath.exists_sub_eq_polar_fin_two hY 0
  obtain ⟨z, -, hz⟩ := NyushiMath.exists_sub_eq_polar_fin_two hZ 0
  obtain ⟨x, rfl⟩ : ∃ x, u = z + 2 * x := ⟨(u - z) / 2, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, v = z + 2 * y := ⟨(v - z) / 2, by ring⟩
  obtain ⟨X0, X1⟩ := NyushiMath.coord_of_sub_eq_smul hu
  obtain ⟨Y0, Y1⟩ := NyushiMath.coord_of_sub_eq_smul hv
  obtain ⟨Z0, Z1⟩ := NyushiMath.coord_of_sub_eq_smul hz
  -- 弦 ZX，ZY の向きは，接線方向から x，y だけ回した向き
  have hc : ∀ t, cos (z + 2 * t) - cos z = -2 * sin t * sin (z + t) := fun t ↦ by
    rw [cos_sub_cos, show (z + 2 * t + z) / 2 = z + t by ring, show (z + 2 * t - z) / 2 = t by ring]
    ring
  have hs : ∀ t, sin (z + 2 * t) - sin z = 2 * sin t * cos (z + t) := fun t ↦ by
    rw [sin_sub_sin, show (z + 2 * t + z) / 2 = z + t by ring, show (z + 2 * t - z) / 2 = t by ring]
  have a0 : X 0 - Z 0 = -2 * sin x * sin (z + x) := by rw [X0, Z0, ← hc]; ring
  have a1 : X 1 - Z 1 = 2 * sin x * cos (z + x) := by rw [X1, Z1, ← hs]; ring
  have b0 : Y 0 - Z 0 = -2 * sin y * sin (z + y) := by rw [Y0, Z0, ← hc]; ring
  have b1 : Y 1 - Z 1 = 2 * sin y * cos (z + y) := by rw [Y1, Z1, ← hs]; ring
  have hyx : y - x = z + y - (z + x) := by ring
  have hXZ : dist X Z ^ 2 = 4 * sin x ^ 2 := by
    rw [NyushiMath.dist_sq_eq_fin_two, a0, a1]
    linear_combination (4 * sin x ^ 2) * sin_sq_add_cos_sq (z + x)
  have hYZ : dist Y Z ^ 2 = 4 * sin y ^ 2 := by
    rw [NyushiMath.dist_sq_eq_fin_two, b0, b1]
    linear_combination (4 * sin y ^ 2) * sin_sq_add_cos_sq (z + y)
  have hinner : cos (∠ X Z Y) * (dist X Z * dist Y Z) = 4 * sin x * sin y * cos (y - x) := by
    have h1 := NyushiMath.cos_angle_mul_dist_mul_dist_fin_two Z X Y
    rw [dist_comm Z X, dist_comm Z Y, a0, a1, b0, b1] at h1
    rw [hyx, cos_sub]
    linear_combination h1
  have hcross : cross X Y Z = 4 * sin x * sin y * sin (y - x) := by
    have h1 : cross X Y Z = (X 0 - Z 0) * (Y 1 - Z 1) - (X 1 - Z 1) * (Y 0 - Z 0) := by
      unfold cross; ring
    rw [h1, a0, a1, b0, b1, hyx, sin_sub]
    ring
  have hO : cross X Y O = 2 * sin (y - x) * cos (y - x) := by
    rw [← sin_two_mul, show 2 * (y - x) = z + 2 * y - (z + 2 * x) by ring, sin_sub, cross, X0, X1,
      Y0, Y1]
    ring
  have hne : 4 * sin x * sin y ≠ 0 := left_ne_zero_of_mul (hcross ▸ h)
  have hcos : cos (∠ X Z Y) ^ 2 = cos (y - x) ^ 2 := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hne) ?_
    linear_combination (cos (∠ X Z Y) * (dist X Z * dist Y Z) + 4 * sin x * sin y * cos (y - x)) *
      hinner - cos (∠ X Z Y) ^ 2 * dist Y Z ^ 2 * hXZ - cos (∠ X Z Y) ^ 2 * 4 * sin x ^ 2 * hYZ
  constructor
  · rw [hcos, ← cos_two_mul, show 2 * (y - x) = z + 2 * y - (z + 2 * x) by ring, cos_sub, hu, hv,
      NyushiMath.inner_eq_fin_two]
    simp
    ring
  · rw [hO, hcross]
    linear_combination (2 * sin (y - x) * cos (y - x)) * (dist Y Z ^ 2 * hXZ + 4 * sin x ^ 2 * hYZ)
      - 2 * (4 * sin x * sin y * sin (y - x)) * hinner

/-- ∠A が鈍角なので，∠C = α は鋭角で，中心 O は直線 AB に関して C と同じ側，直線 BC に関して A と反対側にある。 -/
theorem setting_props {α : ℝ} {O A B C : Plane} (h : Setting α O A B C) :
    α ∈ Set.Ioo 0 (π / 2) ∧ 0 < cross A B O * cross A B C ∧ cross B C O / cross B C A < 0 := by
  obtain ⟨hind, ⟨hA, hB, hC⟩, hobt, rfl⟩ := h
  have hcr : cross A B C ≠ 0 := NyushiMath.cross_ne_zero_of_affineIndependent hind
  have hcol := affineIndependent_iff_not_collinear_set.1 hind
  obtain ⟨hAB, hBC⟩ := ne_of_cross_ne_zero hcr
  have hAC : A ≠ C := (ne_of_cross_ne_zero (by rwa [cross_rotate] : cross B C A ≠ 0)).2.symm
  have hsum := angle_add_angle_add_angle_eq_pi C hAB.symm
  have hB0 : 0 < ∠ A B C := angle_pos_of_not_collinear hcol
  have hα0 : 0 < ∠ A C B :=
    angle_pos_of_not_collinear (by rwa [Set.pair_comm C B])
  have hα1 : ∠ A C B < π / 2 := by
    rw [angle_comm B C A, angle_comm C A B] at hsum
    linarith
  refine ⟨⟨hα0, hα1⟩, ?_, ?_⟩
  · have h1 := (inscribed_angle hA hB hC hcr).2
    have hd : 0 < dist A C * dist B C := mul_pos (dist_pos.2 hAC) (dist_pos.2 hBC)
    have hcos : 0 < cos (∠ A C B) := cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
    refine pos_of_mul_pos_left (b := (dist A C * dist B C) ^ 2) ?_ (by positivity)
    rw [show cross A B O * cross A B C * (dist A C * dist B C) ^ 2 =
      2 * cos (∠ A C B) * (dist A C * dist B C) * cross A B C ^ 2 by
        linear_combination cross A B C * h1]
    positivity
  · have hcr' : cross B C A ≠ 0 := by rwa [cross_rotate]
    have h1 := (inscribed_angle hB hC hA hcr').2
    have hd : 0 < dist B A * dist C A := mul_pos (dist_pos.2 hAB.symm) (dist_pos.2 hAC.symm)
    have hcos : cos (∠ B A C) < 0 := cos_neg_of_pi_div_two_lt_of_lt hobt
      (by linarith [angle_le_pi B A C, pi_pos])
    have h2 : cross B C O / cross B C A = 2 * cos (∠ B A C) / (dist B A * dist C A) := by
      rw [div_eq_div_iff hcr' hd.ne']
      refine mul_right_cancel₀ hd.ne' ?_
      linear_combination h1
    rw [h2]
    exact div_neg_of_neg_of_pos (by linarith) hd

/-- 中心角 ∠AOB は円周角 ∠C の 2 倍：A，B の偏角の差は 2α。 -/
theorem exists_arg_setting {α : ℝ} {O A B C : Plane} (h : Setting α O A B C) :
    ∃ p, (A - O = (1 : ℝ) • !₂[cos p, sin p] ∧
        B - O = (1 : ℝ) • !₂[cos (p + 2 * α), sin (p + 2 * α)]) ∨
      (B - O = (1 : ℝ) • !₂[cos p, sin p] ∧
        A - O = (1 : ℝ) • !₂[cos (p + 2 * α), sin (p + 2 * α)]) := by
  obtain ⟨hind, ⟨hA, hB, hC⟩, -, rfl⟩ := h
  obtain ⟨p, -, hp⟩ := NyushiMath.exists_sub_eq_polar_fin_two hA 0
  obtain ⟨q, -, hq⟩ := NyushiMath.exists_sub_eq_polar_fin_two hB 0
  have h1 := (inscribed_angle hA hB hC (NyushiMath.cross_ne_zero_of_affineIndependent hind)).1
  rw [← cos_two_mul, hp, hq, NyushiMath.inner_eq_fin_two] at h1
  have h2 : cos (2 * ∠ A C B) = cos (q - p) := by
    rw [← h1, cos_sub]
    simp
    ring
  obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 h2
  · refine ⟨p, .inl ⟨hp, ?_⟩⟩
    rw [hq, show q = p + 2 * ∠ A C B + k * (2 * π) by linear_combination hk, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]
  · refine ⟨q, .inr ⟨hq, ?_⟩⟩
    rw [hp, show q + 2 * ∠ A C B = p + k * (2 * π) by linear_combination hk, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]

/-- 弦 AB で切りとられる弓形の面積は，扇形 OAB から三角形 OAB を除いた α - ½sin 2α。三角形 OAB の面積は
½sin 2α，弦 AB の長さは 2sin α。 -/
theorem volume_bow {α : ℝ} {O A B C : Plane} (h : Setting α O A B C) :
    (volume (bow O A B O)).toReal = α - sin (2 * α) / 2 ∧ |cross A B O| = sin (2 * α) ∧
      dist A B = 2 * sin α := by
  obtain ⟨hα, -, -⟩ := setting_props h
  obtain ⟨p, hp⟩ := exists_arg_setting h
  obtain ⟨-, ⟨hA, hB, -⟩, -, -⟩ := h
  have hs : 0 < sin (2 * α) := sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
  have hs' : 0 < sin α := sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])
  have hO : dist O O ≤ 1 := by simp
  rcases hp with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · obtain ⟨h1, h2⟩ := volume_sector hα hp hq
    have h3 := volume_piece hA hB hO (by rw [h2]; exact hs.ne')
    rw [h1, h2, abs_of_pos hs] at h3
    refine ⟨by linarith, by rw [h2, abs_of_pos hs], ?_⟩
    rw [NyushiMath.dist_of_sub_eq_smul zero_le_one hp hq,
      show (p - (p + 2 * α)) / 2 = -α by ring, sin_neg, abs_neg, abs_of_pos hs', mul_one]
  · obtain ⟨h1, h2⟩ := volume_sector hα hp hq
    have h3 := volume_piece hB hA hO (by rw [h2]; exact hs.ne')
    have h4 : bow O B A O = bow O A B O := by
      simp only [bow, cross_swap A B, neg_div_neg_eq]
    rw [h1, h2, abs_of_pos hs, h4] at h3
    refine ⟨by linarith, by rw [← abs_neg, ← cross_swap, h2, abs_of_pos hs], ?_⟩
    rw [NyushiMath.dist_of_sub_eq_smul zero_le_one hq hp,
      show (p + 2 * α - p) / 2 = α by ring, abs_of_pos hs', mul_one]

/-- 点 P が A を含まない弧 BC 上（P ≠ B）にあるとき，P は直線 AB に関して O と同じ側にあり，
D =（弓形の面積）+（三角形 ABP の面積）。 -/
theorem volume_region {α : ℝ} {O A B C P : Plane} (h : Setting α O A B C) (hP : P ∈ arc O B C A)
    (hPB : P ≠ B) :
    cross A B P ≠ 0 ∧
      (volume (region O A B P)).toReal = α - sin (2 * α) / 2 + |cross A B P| / 2 := by
  obtain ⟨-, hOC, -⟩ := setting_props h
  have hbow := (volume_bow h).1
  obtain ⟨hind, ⟨hA, hB, hC⟩, -, -⟩ := h
  have hcr : cross A B C ≠ 0 := NyushiMath.cross_ne_zero_of_affineIndependent hind
  have hcr' : cross B C A ≠ 0 := by rwa [cross_rotate]
  obtain ⟨hPO, hPA⟩ := hP
  rw [wOppSide_iff hcr', cross_rotate A B C] at hPA
  -- 直線 AB に関して P は C と同じ側
  have hPC : 0 < cross A B P / cross A B C := by
    by_contra! hx
    exact hPB (eq_of_weights_nonpos hA.le hB hC.le hcr hPO.le hPA hx)
  have hcP : cross A B P ≠ 0 := fun h0 ↦ by simp [h0] at hPC
  refine ⟨hcP, ?_⟩
  have hside : 0 < cross A B P * cross A B O := by
    have h1 : cross A B P * cross A B O =
        cross A B P / cross A B C * (cross A B O * cross A B C) := by field_simp
    rw [h1]
    exact mul_pos hPC hOC
  rw [region_eq_piece hA hB hPO hcP, volume_piece hA hB hPO.le hcP, bow_congr hside, hbow]

/-- 三角形 ABP の面積は，P が直線 AB から最も遠いとき最大で，(1 + cos α)sin α 以下：底辺 AB の長さは 2sin α，
高さは（O と AB の距離 cos α）+（半径 1）以下。 -/
theorem abs_cross_le {α : ℝ} {O A B C P : Plane} (h : Setting α O A B C) (hP : dist P O = 1) :
    |cross A B P| ≤ sin (2 * α) + 2 * sin α := by
  obtain ⟨-, hO, hAB⟩ := volume_bow h
  have h1 : cross A B P =
      cross A B O + ((B 0 - A 0) * (P 1 - O 1) - (B 1 - A 1) * (P 0 - O 0)) := by
    unfold cross; ring
  have h2 : |(B 0 - A 0) * (P 1 - O 1) - (B 1 - A 1) * (P 0 - O 0)| ≤ dist A B * dist P O := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, NyushiMath.dist_sq_eq_fin_two, NyushiMath.dist_sq_eq_fin_two]
    linarith [sq_nonneg ((B 0 - A 0) * (P 0 - O 0) + (B 1 - A 1) * (P 1 - O 1))]
  rw [hAB, hP, mul_one] at h2
  rw [h1, ← hO]
  exact (abs_add_le _ _).trans (by linarith)

/-- 弦 AB の中点 M と O を通る直線が円と O の側で交わる点 T は，A を含まない弧 BC 上にあり，P = T のとき
|AB→ × AT→| = sin 2α + 2sin α。 -/
theorem exists_top {α : ℝ} {O A B C : Plane} (h : Setting α O A B C) :
    ∃ T ∈ arc O B C A, |cross A B T| = sin (2 * α) + 2 * sin α := by
  obtain ⟨hα, -, hBC⟩ := setting_props h
  obtain ⟨-, hO, hAB⟩ := volume_bow h
  obtain ⟨hind, ⟨hA, hB, hC⟩, -, -⟩ := h
  have hcr' : cross B C A ≠ 0 := by
    rw [cross_rotate]; exact NyushiMath.cross_ne_zero_of_affineIndependent hind
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], hα.2⟩
  set k := 1 / (2 * cos α) with hk
  have hk0 : 0 < k := by positivity
  have hkc : k * cos α = 1 / 2 := by rw [hk]; field_simp
  -- OT→ = -(OA→ + OB→)/(2cos α)
  have hT0 : ∀ i, (O - k • ((A - O) + (B - O))) i = O i - k * ((A i - O i) + (B i - O i)) :=
    fun i ↦ by simp [mul_add]
  refine ⟨O - k • ((A - O) + (B - O)), ⟨?_, (wOppSide_iff hcr' _).2 ?_⟩, ?_⟩
  · -- |OA→ + OB→| = 2cos α
    have h1 : dist A B ^ 2 = 4 * sin α ^ 2 := by rw [hAB]; ring
    have h2 : dist A O ^ 2 = 1 := by rw [hA, one_pow]
    have h3 : dist B O ^ 2 = 1 := by rw [hB, one_pow]
    rw [NyushiMath.dist_sq_eq_fin_two] at h1 h2 h3
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, NyushiMath.dist_sq_eq_fin_two, hT0, hT0]
    linear_combination k ^ 2 * (2 * h2 + 2 * h3 - h1 - 4 * sin_sq_add_cos_sq α) +
      4 * (k * cos α + 1 / 2) * hkc
  · -- 直線 BC に関して，O は A と反対側，B は直線上にある。
    have h1 : cross B C (O - k • ((A - O) + (B - O))) =
        (1 + 2 * k) * cross B C O - k * cross B C A := by
      simp only [cross, hT0]
      ring
    rw [h1, sub_div, mul_div_assoc, mul_div_cancel_right₀ _ hcr']
    have := mul_neg_of_pos_of_neg (show 0 < 1 + 2 * k by linarith) hBC
    linarith
  · have h1 : cross A B (O - k • ((A - O) + (B - O))) = (1 + 2 * k) * cross A B O := by
      simp only [cross, hT0]
      ring
    rw [h1, abs_mul, hO, abs_of_pos (by linarith), sin_two_mul]
    linear_combination (4 * sin α) * hkc

/-- (1) (ア) D の最大値は α + sin α。 -/
theorem part1 {α : ℝ} {O A B C : Plane} (h : Setting α O A B C) :
    IsGreatest (areas O A B C) (α + sin α) := by
  constructor
  · obtain ⟨T, hT, hcr⟩ := exists_top h
    have hα := (setting_props h).1
    have hTB : T ≠ B := by
      rintro rfl
      have h0 : cross A T T = 0 := by unfold cross; ring
      have h1 : 0 < sin (2 * α) :=
        sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
      have h2 : 0 < sin α := sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])
      rw [h0, abs_zero] at hcr
      linarith
    refine ⟨T, hT, hTB, ?_⟩
    rw [(volume_region h hT hTB).2, hcr]
    ring
  · rintro _ ⟨P, hP, hPB, rfl⟩
    rw [(volume_region h hP hPB).2]
    linarith [abs_cross_le h hP.1]

/-! ### (2) -/

/-- 方程式 x¹¹ + 17x + 5 = 0 の（複素数の範囲の）解全体が α₁，α₂，…，α₁₁。 -/
def IsSolutions (α : Fin 11 → ℂ) : Prop := Set.range α = {x | x ^ 11 + 17 * x + 5 = 0}

/-- 条件：f(x) は 11 次の多項式で，(i) x¹¹ の係数は 1，(ii) 方程式 f(x) = 0 は α₁²，α₂²，…，α₁₁² を解に
もつ。 -/
def IsF (α : Fin 11 → ℂ) (f : ℂ[X]) : Prop :=
  f.natDegree = 11 ∧ f.coeff 11 = 1 ∧ ∀ i, f.eval (α i ^ 2) = 0

/-- g(x) = x¹¹ + 17x + 5 は 11 次で，最高次の係数は 1。 -/
theorem g_monic_natDegree :
    (X ^ 11 + 17 * X + 5 : ℂ[X]).Monic ∧ (X ^ 11 + 17 * X + 5 : ℂ[X]).natDegree = 11 := by
  have hd : (X ^ 11 + 17 * X + 5 : ℂ[X]).natDegree = 11 := by compute_degree!
  exact ⟨by rw [Monic, leadingCoeff, hd]; compute_degree!, hd⟩

/-- g(x) = x¹¹ + 17x + 5 の根全体は，方程式 x¹¹ + 17x + 5 = 0 の解全体。 -/
theorem mem_roots_g {x : ℂ} :
    x ∈ (X ^ 11 + 17 * X + 5 : ℂ[X]).roots ↔ x ^ 11 + 17 * x + 5 = 0 := by
  rw [mem_roots g_monic_natDegree.1.ne_zero, IsRoot]
  simp

/-- 方程式 x¹¹ + 17x + 5 = 0 は重解をもたない：重解 x は 11x¹⁰ + 17 = 0 もみたすので，x = -11/34 となるが，
実数 x に対し 11x¹⁰ + 17 > 0 なので矛盾する。 -/
theorem nodup_roots_g : (X ^ 11 + 17 * X + 5 : ℂ[X]).roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_contra! h
  obtain ⟨h0, h1⟩ := (one_lt_rootMultiplicity_iff_isRoot g_monic_natDegree.1.ne_zero).1 h
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at h0
  have h1 : 11 * x ^ 10 + 17 = 0 := by
    simp only [IsRoot, derivative_add, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_C, eval_zero,
      eval_one] at h1
    norm_num at h1
    exact h1
  have hx : x = -11 / 34 := by linear_combination (11 * h0 - x * h1) / 170
  rw [hx] at h1
  norm_num at h1

/-- 方程式 x¹¹ + 17x + 5 = 0 の異なる解はちょうど 11 個ある。 -/
theorem ncard_solutions : {x : ℂ | x ^ 11 + 17 * x + 5 = 0}.ncard = 11 := by
  classical
  have h : {x : ℂ | x ^ 11 + 17 * x + 5 = 0} = (X ^ 11 + 17 * X + 5 : ℂ[X]).roots.toFinset := by
    ext x
    rw [Set.mem_ofPred_eq, ← mem_roots_g, Finset.mem_coe, Multiset.mem_toFinset]
  rw [h, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup nodup_roots_g,
    IsAlgClosed.card_roots_eq_natDegree, g_monic_natDegree.2]

/-- 方程式 x¹¹ + 17x + 5 = 0 の解は α₁，α₂，…，α₁₁ と番号を付けられる。 -/
theorem exists_isSolutions : ∃ α, IsSolutions α := by
  have hfin : {x : ℂ | x ^ 11 + 17 * x + 5 = 0}.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [ncard_solutions]; norm_num)
  have := hfin.to_subtype
  have e := Finite.equivFinOfCardEq (α := {x : ℂ | x ^ 11 + 17 * x + 5 = 0}) ncard_solutions
  exact ⟨fun i ↦ e.symm i, by
    rw [IsSolutions, show (fun i ↦ (e.symm i : ℂ)) = Subtype.val ∘ e.symm from rfl,
      Set.range_comp, e.symm.range_eq_univ, Set.image_univ, Subtype.range_coe]⟩

/-- 解 α₁，α₂，…，α₁₁ は互いに異なる。 -/
theorem injective_of_isSolutions {α : Fin 11 → ℂ} (hα : IsSolutions α) : Function.Injective α := by
  refine Set.injOn_univ.1 ((Set.ncard_image_iff Set.finite_univ).1 ?_)
  rw [Set.image_univ, hα, ncard_solutions, Set.ncard_univ, Nat.card_fin]

/-- α₁²，α₂²，…，α₁₁² も互いに異なる：αᵢ = -αⱼ とすると，2 式 αⱼ¹¹ + 17αⱼ + 5 = 0，
-αⱼ¹¹ - 17αⱼ + 5 = 0 の和が 10 = 0 となり矛盾する。 -/
theorem injective_sq_of_isSolutions {α : Fin 11 → ℂ} (hα : IsSolutions α) :
    Function.Injective fun i ↦ α i ^ 2 := by
  have hroot : ∀ i, α i ^ 11 + 17 * α i + 5 = 0 := fun i ↦
    hα.subset (Set.mem_range_self i)
  intro i j h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact injective_of_isSolutions hα h
  · have h1 := hroot i
    rw [h] at h1
    have : (10 : ℂ) = 0 := by linear_combination h1 + hroot j
    norm_num at this

/-- 因数定理：11 次で最高次の係数が 1 の多項式 p が互いに異なる 11 個の解 β₁，β₂，…，β₁₁ をもつなら，
p(x) = (x - β₁)(x - β₂)…(x - β₁₁)。 -/
theorem eq_prod_of_roots {p : ℂ[X]} (hd : p.natDegree = 11) (hc : p.coeff 11 = 1)
    {β : Fin 11 → ℂ} (hβ : Function.Injective β) (h : ∀ i, p.eval (β i) = 0) :
    p = ∏ i, (X - C (β i)) := by
  have hm : p.Monic := by rw [Monic, leadingCoeff, hd, hc]
  have hm' : (∏ i, (X - C (β i))).Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  refine (eq_of_monic_of_dvd_of_natDegree_le hm' hm ?_ ?_)
  · exact Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ pairwise_coprime_X_sub_C hβ hij)
      fun i _ ↦ dvd_iff_isRoot.2 (h i)
  · rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]
    simp [hd]

/-- g(x)g(-x) = -(x² - α₁²)(x² - α₂²)…(x² - α₁₁²)，g(x)g(-x) = -(x²² + 34x¹² + 289x² - 25) から，
y¹¹ + 34y⁶ + 289y - 25 = (y - α₁²)(y - α₂²)…(y - α₁₁²)。 -/
theorem prod_X_sub_sq {α : Fin 11 → ℂ} (hα : IsSolutions α) :
    ∏ i, (X - C (α i ^ 2)) = (X ^ 11 + 34 * X ^ 6 + 289 * X - 25 : ℂ[X]) := by
  have hg : (X ^ 11 + 17 * X + 5 : ℂ[X]) = ∏ i, (X - C (α i)) :=
    eq_prod_of_roots g_monic_natDegree.2 (by compute_degree!) (injective_of_isSolutions hα)
      fun i ↦ by simpa using hα.subset (Set.mem_range_self i)
  have hneg : (-X ^ 11 - 17 * X + 5 : ℂ[X]) = -∏ i, (X + C (α i)) := by
    have h := congrArg (fun p : ℂ[X] ↦ p.comp (-X)) hg
    simp only [prod_comp, sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp, ofNat_comp] at h
    have h2 : ∀ i, (-X - C (α i) : ℂ[X]) = -(X + C (α i)) := fun i ↦ by ring
    simp only [h2, Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at h
    linear_combination h
  -- x² = y とおく
  refine expand_injective (R := ℂ) (n := 2) (by norm_num) ?_
  have h1 : expand ℂ 2 (∏ i, (X - C (α i ^ 2))) =
      (∏ i, (X - C (α i))) * ∏ i, (X + C (α i)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, expand_X, expand_C, C_pow]
    ring
  have h2 : ∏ i, (X + C (α i)) = -(-X ^ 11 - 17 * X + 5 : ℂ[X]) := by rw [hneg, neg_neg]
  rw [h1, ← hg, h2]
  simp only [map_sub, map_add, map_mul, map_pow, expand_X, map_ofNat]
  ring

/-- (2) (イ) f(x) = x¹¹ + 34x⁶ + 289x - 25。 -/
theorem part2 {α : Fin 11 → ℂ} (hα : IsSolutions α) (f : ℂ[X]) :
    IsF α f ↔ f = X ^ 11 + 34 * X ^ 6 + 289 * X - 25 := by
  constructor
  · rintro ⟨hd, hc, h⟩
    rw [← prod_X_sub_sq hα]
    exact eq_prod_of_roots hd hc (injective_sq_of_isSolutions hα) h
  · rintro rfl
    refine ⟨by compute_degree!, by compute_degree!, fun i ↦ ?_⟩
    rw [← prod_X_sub_sq hα, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

namespace Alt.Substitution

/-- 解 α に対し y = α² とおくと，α(α¹⁰ + 17) = -5 の両辺を 2 乗して y(y⁵ + 17)² = 25，つまり
y¹¹ + 34y⁶ + 289y - 25 = 0。 -/
theorem eval_sq {x : ℂ} (hx : x ^ 11 + 17 * x + 5 = 0) :
    (X ^ 11 + 34 * X ^ 6 + 289 * X - 25 : ℂ[X]).eval (x ^ 2) = 0 := by
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  linear_combination (x ^ 11 + 17 * x - 5) * hx

/-- (2) 別解（y = x² の置き換え）：(イ) f(x) = x¹¹ + 34x⁶ + 289x - 25。 -/
theorem part2 {α : Fin 11 → ℂ} (hα : IsSolutions α) (f : ℂ[X]) :
    IsF α f ↔ f = X ^ 11 + 34 * X ^ 6 + 289 * X - 25 := by
  have hF : IsF α (X ^ 11 + 34 * X ^ 6 + 289 * X - 25) :=
    ⟨by compute_degree!, by compute_degree!, fun i ↦ eval_sq (hα.subset (Set.mem_range_self i))⟩
  refine ⟨fun ⟨hd, hc, h⟩ ↦ ?_, fun h ↦ h ▸ hF⟩
  -- どちらも異なる 11 個の解 α₁²，α₂²，…，α₁₁² をもつので，因数定理から一致する。
  have hinj := injective_sq_of_isSolutions hα
  rw [eq_prod_of_roots hd hc hinj h, ← eq_prod_of_roots hF.1 hF.2.1 hinj hF.2.2]

end Alt.Substitution

/-! ### (3) -/

/-- ABCD は 1 辺の長さが 1 の正四面体（6 辺の長さがすべて 1）。 -/
def IsRegularTetrahedron (A B C D : Space) : Prop :=
  dist A B = 1 ∧ dist A C = 1 ∧ dist A D = 1 ∧ dist B C = 1 ∧ dist B D = 1 ∧ dist C D = 1

/-- 点 P₀，P₁，…，P₄ₙ の条件：(i) k = 0, 1, …, n - 1 に対し，P₄ₖ，P₄ₖ₊₁，P₄ₖ₊₂，P₄ₖ₊₃ はそれぞれ辺 AB，BC，
CD，DA 上にある。(ii) P₀ = A，P₄ₙ = B。 -/
def IsPath (n : ℕ) (A B C D : Space) (P : ℕ → Space) : Prop :=
  (∀ k < n, P (4 * k) ∈ segment ℝ A B ∧ P (4 * k + 1) ∈ segment ℝ B C ∧
      P (4 * k + 2) ∈ segment ℝ C D ∧ P (4 * k + 3) ∈ segment ℝ D A) ∧
    P 0 = A ∧ P (4 * n) = B

/-- 1 辺の長さが 1 の正四面体が存在する。 -/
theorem exists_isRegularTetrahedron : ∃ A B C D : Space, IsRegularTetrahedron A B C D := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  refine ⟨!₂[0, 0, 0], !₂[√2 / 2, √2 / 2, 0], !₂[√2 / 2, 0, √2 / 2], !₂[0, √2 / 2, √2 / 2],
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [NyushiMath.vec_dist_fin_three, sqrt_eq_one]
    linear_combination h2 / 2

/-- 正四面体の頂点を A，B，C，D，A，B，C，D，… と周期 4 で並べた列。点 Pᵢ は i 番目と i + 1 番目の
頂点を結ぶ辺の上にある。 -/
def vertex (A B C D : Space) (i : ℕ) : Space := ![A, B, C, D] (Fin.ofNat 4 i)

/-- 正四面体の面をつぎつぎに開いた展開図での頂点の列：上の直線 y = √3/2 と下の直線 y = 0 の上に交互に，
x 座標が 1/2 ずつ増えるように並ぶ。 -/
noncomputable def net (i : ℕ) : Plane := !₂[(i : ℝ) / 2, if Even i then √3 / 2 else 0]

/-- 頂点の列は周期 4。 -/
theorem vertex_congr {A B C D : Space} {j r : ℕ} (h : j % 4 = r % 4) :
    vertex A B C D j = vertex A B C D r := by
  unfold vertex
  congr 1
  exact Fin.ext h

/-- 正四面体の頂点の列では，1 つ隣，2 つ隣の頂点との距離はどちらも 1。 -/
theorem dist_vertex {A B C D : Space} (h : IsRegularTetrahedron A B C D) (i : ℕ) :
    dist (vertex A B C D i) (vertex A B C D (i + 1)) = 1 ∧
      dist (vertex A B C D i) (vertex A B C D (i + 2)) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain h | h | h | h : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  · rw [vertex_congr (r := 0) (j := i) (by omega),
      vertex_congr (r := 1) (j := i + 1) (by omega),
      vertex_congr (r := 2) (j := i + 2) (by omega)]
    exact ⟨h1, h2⟩
  · rw [vertex_congr (r := 1) (j := i) (by omega),
      vertex_congr (r := 2) (j := i + 1) (by omega),
      vertex_congr (r := 3) (j := i + 2) (by omega)]
    exact ⟨h4, h5⟩
  · rw [vertex_congr (r := 2) (j := i) (by omega),
      vertex_congr (r := 3) (j := i + 1) (by omega),
      vertex_congr (r := 0) (j := i + 2) (by omega)]
    exact ⟨h6, (dist_comm _ _).trans h2⟩
  · rw [vertex_congr (r := 3) (j := i) (by omega),
      vertex_congr (r := 0) (j := i + 1) (by omega),
      vertex_congr (r := 1) (j := i + 2) (by omega)]
    exact ⟨(dist_comm _ _).trans h3, (dist_comm _ _).trans h5⟩

/-- 展開図でも，1 つ隣，2 つ隣の頂点との距離はどちらも 1（開いた面は 1 辺の長さが 1 の正三角形）。 -/
theorem dist_net (i : ℕ) : dist (net i) (net (i + 1)) = 1 ∧ dist (net i) (net (i + 2)) = 1 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  unfold net
  rw [NyushiMath.vec_dist_fin_two, NyushiMath.vec_dist_fin_two, sqrt_eq_one, sqrt_eq_one]
  push_cast
  rcases Nat.even_or_odd i with h | h
  · rw [ite_eq_left h, ite_eq_right (by simpa [Nat.even_add_one] using h),
      ite_eq_left (by simpa [Nat.even_add] using h)]
    exact ⟨by linear_combination h3 / 4, by ring⟩
  · rw [← Nat.not_even_iff_odd] at h
    rw [ite_eq_right h, ite_eq_left (by simpa [Nat.even_add_one] using h),
      ite_eq_right (by simpa [Nat.even_add] using h)]
    exact ⟨by linear_combination h3 / 4, by ring⟩

/-- 1 辺の長さが 1 の正三角形 XYZ の辺 XY 上の点と辺 YZ 上の点の距離は，辺上の位置 s，t だけで決まる
（余弦定理）。 -/
theorem dist_sq_lineMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X Y Z : E}
    (hXY : dist X Y = 1) (hYZ : dist Y Z = 1) (hXZ : dist X Z = 1) (s t : ℝ) :
    dist (AffineMap.lineMap X Y s) (AffineMap.lineMap Y Z t) ^ 2 =
      (1 - s) ^ 2 + t ^ 2 - (1 - s) * t := by
  have hu : ‖X - Y‖ = 1 := by rw [← dist_eq_norm, hXY]
  have hv : ‖Z - Y‖ = 1 := by rw [← dist_eq_norm, dist_comm, hYZ]
  have huv : ‖(X - Y) - (Z - Y)‖ = 1 := by rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hXZ]
  have h := norm_sub_sq_real (X - Y) (Z - Y)
  rw [hu, hv, huv] at h
  rw [dist_eq_norm, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    show (1 - s) • X + s • Y - ((1 - t) • Y + t • Z) = (1 - s) • (X - Y) - t • (Z - Y) by module,
    norm_sub_sq_real, norm_smul, norm_smul, hu, hv, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  linear_combination (-(1 - s) * t) * h

/-- 展開図に写しても P₀P₁ + P₁P₂ + … + P₄ₙ₋₁P₄ₙ は変わらない：隣り合う 2 点 Pᵢ，Pᵢ₊₁ は 1 つの面の
2 辺の上にあるから。 -/
theorem sum_dist_eq_net {A B C D : Space} (h : IsRegularTetrahedron A B C D) (t : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m,
        dist (AffineMap.lineMap (vertex A B C D i) (vertex A B C D (i + 1)) (t i))
          (AffineMap.lineMap (vertex A B C D (i + 1)) (vertex A B C D (i + 2)) (t (i + 1))) =
      ∑ i ∈ Finset.range m, dist (AffineMap.lineMap (net i) (net (i + 1)) (t i))
        (AffineMap.lineMap (net (i + 1)) (net (i + 2)) (t (i + 1))) := by
  refine Finset.sum_congr rfl fun i _ ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_lineMap (dist_vertex h i).1 (dist_vertex h (i + 1)).1 (dist_vertex h i).2,
    dist_sq_lineMap (dist_net i).1 (dist_net (i + 1)).1 (dist_net i).2]

/-- 条件をみたす点 Pᵢ は，i 番目と i + 1 番目の頂点を結ぶ辺の上にあり，P₀ = A，P₄ₙ = B は辺の両端。 -/
theorem exists_param_of_isPath {n : ℕ} {A B C D : Space} (h : IsRegularTetrahedron A B C D)
    {P : ℕ → Space} (hP : IsPath n A B C D P) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧ t (4 * n) = 1 ∧ ∀ i ≤ 4 * n,
      P i = AffineMap.lineMap (vertex A B C D i) (vertex A B C D (i + 1)) (t i) := by
  obtain ⟨hs, h0, hn⟩ := hP
  have hAB : A ≠ B := fun h' ↦ by simpa [h'] using h.1
  have hex : ∀ i ≤ 4 * n, ∃ t : ℝ,
      P i = AffineMap.lineMap (vertex A B C D i) (vertex A B C D (i + 1)) t := fun i hi ↦ by
    rcases hi.eq_or_lt with rfl | hi
    · refine ⟨1, ?_⟩
      rw [hn, AffineMap.lineMap_apply_one, vertex_congr (show (4 * n + 1) % 4 = 1 % 4 by omega)]
      rfl
    · obtain ⟨h1, h2, h3, h4⟩ := hs (i / 4) (by omega)
      simp only [segment_eq_image_lineMap] at h1 h2 h3 h4
      obtain ⟨k, hk⟩ : ∃ k, k = i / 4 := ⟨_, rfl⟩
      rw [← hk] at h1 h2 h3 h4
      obtain h | h | h | h : i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 := by omega
      · obtain ⟨t, -, ht⟩ := h1
        refine ⟨t, ?_⟩
        rw [vertex_congr (r := 0) (j := i) (by omega),
          vertex_congr (r := 1) (j := i + 1) (by omega), h, ← ht]
        rfl
      · obtain ⟨t, -, ht⟩ := h2
        refine ⟨t, ?_⟩
        rw [vertex_congr (r := 1) (j := i) (by omega),
          vertex_congr (r := 2) (j := i + 1) (by omega), h, ← ht]
        rfl
      · obtain ⟨t, -, ht⟩ := h3
        refine ⟨t, ?_⟩
        rw [vertex_congr (r := 2) (j := i) (by omega),
          vertex_congr (r := 3) (j := i + 1) (by omega), h, ← ht]
        rfl
      · obtain ⟨t, -, ht⟩ := h4
        refine ⟨t, ?_⟩
        rw [vertex_congr (r := 3) (j := i) (by omega),
          vertex_congr (r := 0) (j := i + 1) (by omega), h, ← ht]
        rfl
  choose! t ht using hex
  refine ⟨t, ?_, ?_, ht⟩
  · have h1 := ht 0 (by omega)
    rw [h0] at h1
    exact (AffineMap.lineMap_eq_left_iff.1 h1.symm).resolve_left hAB
  · have h1 := ht (4 * n) le_rfl
    rw [hn,
      vertex_congr (r := 0) (j := 4 * n) (by omega),
      vertex_congr (r := 1) (j := 4 * n + 1) (by omega)] at h1
    exact (AffineMap.lineMap_eq_right_iff.1 h1.symm).resolve_left hAB

/-- 展開図での両端 P₀，P₄ₙ の距離は √(4n² + 2n + 1)。 -/
theorem dist_net_ends (n : ℕ) : dist (net 0) (net (4 * n + 1)) = √(4 * n ^ 2 + 2 * n + 1) := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  unfold net
  rw [NyushiMath.vec_dist_fin_two, ite_eq_left (by simp), ite_eq_right (by simp [parity_simps])]
  congr 1
  push_cast
  linear_combination h3 / 4

/-- 展開図の両端を結ぶ線分が i 番目の辺と交わる位置（その辺の始点からの距離）。 -/
noncomputable def crossing (n i : ℕ) : ℝ :=
  if Even i then (i : ℝ) / (4 * n) else (4 * n + 1 - i) / (4 * n + 2)

/-- 展開図の両端を結ぶ線分は，i = 0, 1, …, 4n のどの辺とも交わる。 -/
theorem crossing_mem {n i : ℕ} (hn : 0 < n) (hi : i ≤ 4 * n) : crossing n i ∈ Set.Icc 0 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi' : (i : ℝ) ≤ 4 * n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := by positivity
  unfold crossing
  split_ifs
  · exact ⟨by positivity, (div_le_one (by positivity)).2 hi'⟩
  · exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩

/-- 展開図の両端を結ぶ線分は，最後の辺とその終点で交わる。 -/
theorem crossing_last {n : ℕ} (hn : 0 < n) : crossing n (4 * n) = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [crossing, ite_eq_left (by simp [parity_simps])]
  push_cast
  exact div_self (by positivity)

/-- 交点は，両端を結ぶ線分を (i + tᵢ) : (4n + 1 - i - tᵢ) に内分する点（tᵢ は辺の上での位置）。 -/
theorem lineMap_net_crossing {n : ℕ} (hn : 0 < n) (i : ℕ) :
    AffineMap.lineMap (net i) (net (i + 1)) (crossing n i) =
      AffineMap.lineMap (net 0) (net (4 * n + 1)) ((i + crossing n i) / (4 * n + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : ¬ Even (4 * n + 1) := by simp [parity_simps]
  unfold net crossing
  rcases Nat.even_or_odd i with h | h
  · have h1 : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using h
    ext j
    fin_cases j <;> simp [AffineMap.lineMap_apply_module, h, h1, e1] <;> field_simp
    ring
  · rw [← Nat.not_even_iff_odd] at h
    have h1 : Even (i + 1) := by simpa [Nat.even_add_one] using h
    ext j
    fin_cases j <;> simp [AffineMap.lineMap_apply_module, h, h1, e1] <;> field_simp <;> ring

/-- 展開図で Pᵢ がすべて両端を結ぶ線分の上に並ぶとき，折れ線の長さは両端の距離に等しい。 -/
theorem sum_dist_net_crossing {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range (4 * n), dist (AffineMap.lineMap (net i) (net (i + 1)) (crossing n i))
        (AffineMap.lineMap (net (i + 1)) (net (i + 2)) (crossing n (i + 1))) =
      dist (net 0) (net (4 * n + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < 4 * n + 1 := by positivity
  let r : ℕ → ℝ := fun i ↦ (i + crossing n i) / (4 * n + 1)
  have hstep : ∀ i ∈ Finset.range (4 * n),
      dist (AffineMap.lineMap (net i) (net (i + 1)) (crossing n i))
        (AffineMap.lineMap (net (i + 1)) (net (i + 2)) (crossing n (i + 1))) =
      (r (i + 1) - r i) * dist (net 0) (net (4 * n + 1)) := fun i hi ↦ by
    have hi := Finset.mem_range.1 hi
    have h1 := (crossing_mem hn hi.le).2
    have h2 := (crossing_mem hn (show i + 1 ≤ 4 * n from hi)).1
    have hr : r i ≤ r (i + 1) := by
      simp only [r]
      refine div_le_div_of_nonneg_right ?_ hN.le
      push_cast
      linarith
    rw [lineMap_net_crossing hn, lineMap_net_crossing hn (i + 1), dist_lineMap_lineMap,
      dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr)]
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, Finset.sum_range_sub]
  have h0 : r 0 = 0 := by simp [r, crossing]
  have h1 : r (4 * n) = 1 := by
    simp only [r, crossing_last hn]
    push_cast
    exact div_self hN.ne'
  rw [h0, h1, sub_zero, one_mul]

/-- (3) (ウ) 和 P₀P₁ + P₁P₂ + … + P₄ₙ₋₁P₄ₙ のとりうる値の最小値は √(4n² + 2n + 1)。 -/
theorem part3 {n : ℕ} (hn : 0 < n) {A B C D : Space} (h : IsRegularTetrahedron A B C D) :
    IsLeast {L | ∃ P, IsPath n A B C D P ∧ L = ∑ i ∈ Finset.range (4 * n), dist (P i) (P (i + 1))}
      √(4 * n ^ 2 + 2 * n + 1) := by
  rw [← dist_net_ends]
  constructor
  · -- 展開図で一直線に並ぶようにとる。
    have hmem : ∀ i r s, i ≤ 4 * n → i % 4 = r % 4 → (i + 1) % 4 = s % 4 →
        AffineMap.lineMap (vertex A B C D i) (vertex A B C D (i + 1)) (crossing n i) ∈
          segment ℝ (vertex A B C D r) (vertex A B C D s) := fun i r s hi hr hs ↦ by
      rw [← vertex_congr hr, ← vertex_congr hs, segment_eq_image_lineMap]
      exact ⟨_, crossing_mem hn hi, rfl⟩
    refine ⟨fun i ↦ AffineMap.lineMap (vertex A B C D i) (vertex A B C D (i + 1)) (crossing n i),
      ⟨fun k hk ↦ ⟨hmem (4 * k) 0 1 (by omega) (by omega) (by omega),
        hmem (4 * k + 1) 1 2 (by omega) (by omega) (by omega),
        hmem (4 * k + 2) 2 3 (by omega) (by omega) (by omega),
        hmem (4 * k + 3) 3 0 (by omega) (by omega) (by omega)⟩, ?_, ?_⟩, ?_⟩
    · simp [crossing, vertex]
    · simp only [crossing_last hn, AffineMap.lineMap_apply_one]
      rw [vertex_congr (show (4 * n + 1) % 4 = 1 % 4 by omega)]
      rfl
    · rw [sum_dist_eq_net h, sum_dist_net_crossing hn]
  · -- 展開図で，折れ線の長さは両端の距離以上。
    rintro L ⟨P, hP, rfl⟩
    obtain ⟨t, h0, h1, ht⟩ := exists_param_of_isPath h hP
    have hsum : ∑ i ∈ Finset.range (4 * n), dist (P i) (P (i + 1)) =
        ∑ i ∈ Finset.range (4 * n),
          dist (AffineMap.lineMap (vertex A B C D i) (vertex A B C D (i + 1)) (t i))
            (AffineMap.lineMap (vertex A B C D (i + 1)) (vertex A B C D (i + 2)) (t (i + 1))) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi := Finset.mem_range.1 hi
        rw [ht i hi.le, ht (i + 1) hi]
    rw [hsum, sum_dist_eq_net h]
    have := dist_le_range_sum_dist
      (fun i ↦ AffineMap.lineMap (net i) (net (i + 1)) (t i)) (4 * n)
    simpa only [h0, h1, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using this

/-! ### (4) -/

/-- 空間の点 A₁，A₂，…，Aₙ がこの順に正 n 角形の頂点：同一平面上にあり，どの辺についても残りの頂点が辺を
含む直線の同じ側にあって（凸多角形），辺の長さがすべて等しく，内角がすべて等しい。 -/
def IsRegularPolygon {n : ℕ} [NeZero n] (A : Fin n → Space) : Prop :=
  Coplanar ℝ (Set.range A) ∧
    (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, A i, A (i + 1)].SSameSide (A j) (A k)) ∧
    (∀ i j, dist (A i) (A (i + 1)) = dist (A j) (A (j + 1))) ∧
    ∀ i j, ∠ (A (i - 1)) (A i) (A (i + 1)) = ∠ (A (j - 1)) (A j) (A (j + 1))

/-- 設定：正 n 角形 A₁A₂…Aₙ の頂点は点 O を中心とする半径 3 の球面上にあり，O から正 n 角形を含む平面に
下ろした垂線を OH とすると（H は平面上の点で，OH は平面に垂直），OH = 2。 -/
def PolygonSetting {n : ℕ} [NeZero n] (O H : Space) (A : Fin n → Space) : Prop :=
  IsRegularPolygon A ∧ (∀ i, dist (A i) O = 3) ∧
    H ∈ affineSpan ℝ (Set.range A) ∧
    (∀ X ∈ affineSpan ℝ (Set.range A), ⟪X - H, H - O⟫ = 0) ∧ dist O H = 2

/-- 0 でないベクトル n に垂直なベクトル全体は平面なので，長さと角を保って複素数平面と同一視できる。 -/
theorem exists_isometry_orthogonal {n : Space} (hn : n ≠ 0) :
    ∃ φ : ℂ →ₗᵢ[ℝ] Space, ∀ v, v ∈ Set.range φ ↔ ⟪v, n⟫ = 0 := by
  have h2 : Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 := by
    have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact Submodule.finrank_orthogonal_span_singleton (n := 2) hn
  let e := Complex.orthonormalBasisOneI.repr.trans
    ((stdOrthonormalBasis ℝ (ℝ ∙ n)ᗮ).reindex (finCongr h2)).repr.symm
  refine ⟨(ℝ ∙ n)ᗮ.subtypeₗᵢ.comp e.toLinearIsometry, fun v ↦ ?_⟩
  rw [real_inner_comm, ← Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · rintro ⟨z, rfl⟩
    exact (e z).property
  · intro hv
    exact ⟨e.symm ⟨v, hv⟩, by simp⟩

/-- 平面を複素数平面と同一視して Aᵢ = H + φ(Vᵢ) と書くとき，正 n 角形の条件（同じ側にあること，辺の長さ，
内角）は A₁A₂…Aₙ と V₁V₂…Vₙ で同じ。 -/
theorem regularPolygon_map_iff {n : ℕ} [NeZero n] (φ : ℂ →ₗᵢ[ℝ] Space) (H : Space)
    (V : Fin n → ℂ) :
    (∀ i j k, line[ℝ, H + φ (V i), H + φ (V (i + 1))].SSameSide (H + φ (V j)) (H + φ (V k)) ↔
        line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k)) ∧
      (∀ i j, dist (H + φ (V i)) (H + φ (V j)) = dist (V i) (V j)) ∧
      ∀ i j k, ∠ (H + φ (V i)) (H + φ (V j)) (H + φ (V k)) = ∠ (V i) (V j) (V k) := by
  refine ⟨fun i j k ↦ ?_, fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · let f : ℂ →ᵃ[ℝ] Space := AffineMap.const ℝ ℂ H + φ.toLinearMap.toAffineMap
    have hf : ∀ z, f z = H + φ z := fun z ↦ rfl
    have hinj : Function.Injective f := fun x y h ↦ φ.injective (add_left_cancel h)
    have h := hinj.sSameSide_map_iff (s := line[ℝ, V i, V (i + 1)]) (x := V j) (y := V k)
    rwa [AffineSubspace.map_span, Set.image_pair] at h
  · rw [dist_add_left, φ.dist_map]
  · simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_add_left_eq_sub, ← map_sub]
    exact φ.angle_map _ _

/-- 複素数平面で，原点を中心とする円に内接する正 n 角形 V₁V₂…Vₙ の頂点の和 u は 0：頂点は 1 つ前の頂点に
回転を表す複素数 ω（1 の原始 n 乗根）をかけたものなので，u は 1 + ω + … + ωⁿ⁻¹ = 0 の V₁ 倍。 -/
theorem sum_regularPolygon_eq_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → ℂ} {r : ℝ}
    (hconv : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k))
    (hside : ∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1)))
    (hangle : ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1)))
    (hr : ∀ i, dist (V i) 0 = r) : ∑ i, V i = 0 := by
  obtain ⟨ω, hω, hrot⟩ :=
    NyushiMath.exists_isPrimitiveRoot_regularPolygon hn hconv hside hangle hr
  simp only [sub_zero] at hrot
  rw [Finset.sum_congr rfl fun i _ ↦ hrot i, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range fun k ↦ ω ^ k, hω.geom_sum_eq_zero (by omega), zero_mul]

/-- n ≧ 3 のとき，設定をみたす正 n 角形が存在する。 -/
theorem exists_polygonSetting {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∃ (O H : Space) (A : Fin n → Space), PolygonSetting O H A := by
  have : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  -- O = 0，H = (0, 0, 2) とし，H を通り OH に垂直な平面上に，中心 H，半径 √5 の円に内接する正 n 角形をとる。
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hH : ‖(!₂[0, 0, 2] : Space)‖ = 2 := by
    rw [NyushiMath.norm_eq_fin_three, sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    simp
    norm_num
  set H : Space := !₂[0, 0, 2]
  obtain ⟨φ, hφ⟩ := exists_isometry_orthogonal (n := H) (norm_pos_iff.1 (by rw [hH]; norm_num))
  obtain ⟨V, -, hV, hconv, hside, hangle⟩ := NyushiMath.exists_regularPolygon (E := ℂ) n hn 0
    ((√5 : ℝ) : ℂ) (by positivity : 0 < √5) (by simp [abs_of_nonneg])
  obtain ⟨m1, m2, m3⟩ := regularPolygon_map_iff φ H V
  have hinner : ∀ z, ⟪φ z, H⟫ = 0 := fun z ↦ (hφ _).1 ⟨z, rfl⟩
  -- 頂点はすべて平面 φ(z) + H の上にある。
  have hspan : ∀ X ∈ affineSpan ℝ (Set.range fun i ↦ H + φ (V i)), ∃ z, X = H + φ z := by
    intro X hX
    have hle : affineSpan ℝ (Set.range fun i ↦ H + φ (V i)) ≤
        AffineSubspace.mk' H φ.toLinearMap.range := by
      refine affineSpan_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact (AffineSubspace.mem_mk' ..).2 ⟨V i, by simp⟩
    obtain ⟨z, hz⟩ := (AffineSubspace.mem_mk' ..).1 (hle hX)
    exact ⟨z, by rw [show φ z = X - H from hz]; abel⟩
  refine ⟨0, H, fun i ↦ H + φ (V i), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Coplanar]
    have hle : vectorSpan ℝ (Set.range fun i ↦ H + φ (V i)) ≤ φ.toLinearMap.range := by
      rw [vectorSpan, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨V i - V j, by simp⟩
    refine (Submodule.rank_mono hle).trans ((rank_range_le _).trans ?_)
    rw [Complex.rank_real_complex]
  · exact fun i j k h1 h2 h3 h4 ↦ (m1 i j k).2 (hconv i j k h1 h2 h3 h4)
  · exact fun i j ↦ by rw [m2, m2, hside, hside]
  · exact fun i j ↦ by rw [m3, m3, hangle]
  · intro i
    rw [dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_add_sq_real,
      real_inner_comm, hinner, hH, φ.norm_map, ← dist_zero_right (V i), hV, h5]
    norm_num
  · -- H は頂点の重心
    have hsum := sum_regularPolygon_eq_zero hn hconv (fun i j ↦ by rw [hside, hside]) hangle hV
    have hc := centroid_mem_affineSpan_of_nonempty ℝ (fun i ↦ H + φ (V i))
      (Finset.univ_nonempty (α := Fin n))
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)] at hc
    simp only [Finset.centroidWeights_apply, ← Finset.smul_sum, Finset.sum_add_distrib,
      ← map_sum, hsum, map_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hc
    rwa [inv_mul_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega)), one_smul] at hc
  · intro X hX
    obtain ⟨z, rfl⟩ := hspan X hX
    rw [add_sub_cancel_left, sub_zero, hinner]
  · rw [dist_zero_left, hH]

/-- 正 n 角形の中心 H から頂点に向かうベクトルの和 HA₁→ + HA₂→ + … + HAₙ→ は 0→
（`sum_regularPolygon_eq_zero`）。 -/
theorem sum_sub_eq_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) {O H : Space} {A : Fin n → Space}
    (h : PolygonSetting O H A) : ∑ i, (A i - H) = 0 := by
  obtain ⟨⟨-, hconv, hside, hangle⟩, hO, -, hperp, hOH⟩ := h
  have hne : H - O ≠ 0 := fun h ↦ by
    rw [dist_comm, dist_eq_norm, h, norm_zero] at hOH
    norm_num at hOH
  -- 平面を，H を原点とする複素数平面とみる。
  obtain ⟨φ, hφ⟩ := exists_isometry_orthogonal hne
  have hA : ∀ i, ⟪A i - H, H - O⟫ = 0 := fun i ↦
    hperp _ (subset_affineSpan ℝ _ (Set.mem_range_self i))
  choose V hV using fun i ↦ (hφ _).2 (hA i)
  obtain rfl : A = fun i ↦ H + φ (V i) := funext fun i ↦ by rw [hV]; abel
  obtain ⟨m1, m2, m3⟩ := regularPolygon_map_iff φ H V
  -- 三平方の定理：HAᵢ² = 3² - 2² = 5
  have hr : ∀ i, dist (V i) 0 = √5 := fun i ↦ by
    have h1 := norm_add_sq_real (φ (V i)) (H - O)
    have h2 := hO i
    rw [dist_eq_norm, show H + φ (V i) - O = φ (V i) + (H - O) by abel] at h2
    rw [dist_comm, dist_eq_norm] at hOH
    rw [h2, hOH, show ⟪φ (V i), H - O⟫ = 0 from (hφ _).1 ⟨_, rfl⟩, φ.norm_map] at h1
    rw [dist_zero_right, eq_comm, sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _)]
    linear_combination h1
  have hsum := sum_regularPolygon_eq_zero hn
    (fun i j k h1 h2 h3 h4 ↦ (m1 i j k).1 (hconv i j k h1 h2 h3 h4))
    (fun i j ↦ by rw [← m2, ← m2]; exact hside i j)
    (fun i j ↦ by rw [← m3, ← m3]; exact hangle i j) hr
  simp only [add_sub_cancel_left, ← map_sum, hsum, map_zero]

/-- 異なる 2 つのベクトルの内積の総和は ½(|v₁ + v₂ + … + vₙ|² - (|v₁|² + |v₂|² + … + |vₙ|²))。 -/
theorem sum_inner_eq {n : ℕ} (v : Fin n → Space) :
    ∑ i, ∑ j ∈ Finset.Ioi i, ⟪v i, v j⟫ = (‖∑ i, v i‖ ^ 2 - ∑ i, ‖v i‖ ^ 2) / 2 := by
  have h1 : ‖∑ i, v i‖ ^ 2 = ∑ i, ∑ j, ⟪v i, v j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  have h2 : ∀ i, ∑ j, ⟪v i, v j⟫ =
      ∑ j ∈ Finset.Iio i, ⟪v i, v j⟫ + ‖v i‖ ^ 2 + ∑ j ∈ Finset.Ioi i, ⟪v i, v j⟫ := fun i ↦ by
    have h : ∀ j, ⟪v i, v j⟫ = (if j < i then ⟪v i, v j⟫ else 0) +
        (if i = j then ⟪v i, v j⟫ else 0) + if i < j then ⟪v i, v j⟫ else 0 := fun j ↦ by
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]
    rw [Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), real_inner_self_eq_norm_sq,
      ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio]
  have h3 : ∑ i, ∑ j ∈ Finset.Iio i, ⟪v i, v j⟫ = ∑ i, ∑ j ∈ Finset.Ioi i, ⟪v i, v j⟫ := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j ↦ Finset.Ioi j) (by simp)]
    simp only [real_inner_comm]
  rw [h1, Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.sum_add_distrib, Finset.sum_add_distrib, h3]
  ring

/-- (4) (エ) 1 ≦ i < j ≦ n である i，j に対する内積 OAᵢ→ · OAⱼ→ の総和は 2n² - (9/2)n。 -/
theorem part4 {n : ℕ} [NeZero n] (hn : 3 ≤ n) {O H : Space} {A : Fin n → Space}
    (h : PolygonSetting O H A) :
    ∑ i, ∑ j ∈ Finset.Ioi i, ⟪A i - O, A j - O⟫ = 2 * (n : ℝ) ^ 2 - 9 / 2 * n := by
  -- OA₁→ + OA₂→ + … + OAₙ→ = nOH→ + (HA₁→ + HA₂→ + … + HAₙ→) = nOH→
  have hsum : ∑ i, (A i - O) = (n : ℝ) • (H - O) := by
    have h1 : ∀ i, A i - O = (H - O) + (A i - H) := fun i ↦ by abel
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, sum_sub_eq_zero hn h, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hOH : ‖H - O‖ = 2 := by rw [← dist_eq_norm, dist_comm, h.2.2.2.2]
  have hOA : ∀ i, ‖A i - O‖ = 3 := fun i ↦ by rw [← dist_eq_norm, h.2.1 i]
  rw [sum_inner_eq, hsum, norm_smul, hOH, Finset.sum_congr rfl fun i _ ↦ by rw [hOA i],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Real.norm_natCast, nsmul_eq_mul]
  ring

end NyushiMath.Waseda.Y2026.Commerce.Problem01
