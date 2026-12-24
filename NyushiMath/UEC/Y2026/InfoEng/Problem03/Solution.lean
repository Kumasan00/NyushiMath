module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Trigonometric

/-!
# 電気通信大学 2026年度入試 情報理工学域 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/InfoEng/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.InfoEng.Problem03

open EuclideanGeometry Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 円 C₁：(x + 2)² + y² = 1。 -/
def C₁ : Set Plane := {X | (X 0 + 2) ^ 2 + X 1 ^ 2 = 1}

/-- 円 C₂：(x - 2)² + y² = 1。 -/
def C₂ : Set Plane := {X | (X 0 - 2) ^ 2 + X 1 ^ 2 = 1}

/-- 円 C₁ 上の点 Pα(-2 + cos α, sin α)。 -/
noncomputable def Pα (α : ℝ) : Plane := !₂[-2 + cos α, sin α]

/-- L(α)：点 Q が円 C₂ 上を動くときの線分 PαQ の長さの最小値が l。 -/
def IsL (α l : ℝ) : Prop := IsLeast ((fun Q ↦ dist (Pα α) Q) '' C₂) l

/-- 直線 ℓ の傾きが m：ℓ はある実数 c について直線 y = mx + c。 -/
def HasSlope (ℓ : AffineSubspace ℝ Plane) (m : ℝ) : Prop :=
  ∃ c, (ℓ : Set Plane) = {X | X 1 = m * X 0 + c}

/-- 四角形 PQRS が正方形：4辺の長さが等しく（P ≠ Q），4つの角がすべて直角。 -/
def IsSquareQuad (P Q R S : Plane) : Prop :=
  P ≠ Q ∧ dist P Q = dist Q R ∧ dist Q R = dist R S ∧ dist R S = dist S P ∧
    ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2 ∧ ∠ Q R S = π / 2 ∧ ∠ R S P = π / 2

/-- (iii)(iv) の設定：P は C₁ 上，Q は C₂ 上の点で，四角形 PQRS は正方形，R の y 座標は正。 -/
def Setting (P Q R S : Plane) : Prop :=
  P ∈ C₁ ∧ Q ∈ C₂ ∧ IsSquareQuad P Q R S ∧ 0 < R 1

/-- (iv) の対象：点 S の y 座標のとりうる値全体。 -/
def yValues : Set ℝ := {y | ∃ P Q R S, Setting P Q R S ∧ S 1 = y}

/-- (iv) の対象：P，Q のとき，ある R，S で設定をみたし，S の y 座標が最大となる。 -/
def IsMaximizer (P Q : Plane) : Prop := ∃ R S, Setting P Q R S ∧ IsGreatest yValues (S 1)

/-- C₂ は中心 (2, 0)，半径 1 の円。 -/
theorem C₂_eq_sphere : C₂ = Metric.sphere (!₂[2, 0] : Plane) 1 := by
  ext X
  rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg zero_le_one, NyushiMath.dist_sq_eq_fin_two]
  simp [C₂]

/-- Pα と C₂ の中心 (2, 0) の距離は √(17 - 8cos α)。 -/
theorem dist_center_Pα (α : ℝ) : dist (!₂[2, 0] : Plane) (Pα α) = √(17 - 8 * cos α) := by
  rw [Pα, NyushiMath.vec_dist_fin_two]
  congr 1
  linear_combination sin_sq_add_cos_sq α

/-- L(α) = √(17 - 8cos α) - 1（Pα は C₂ の外部にあり，最小値は中心との距離から半径を引いたもの）。 -/
theorem isL (α : ℝ) : IsL α (√(17 - 8 * cos α) - 1) := by
  -- 17 - 8cos α ≥ 9 > 1 より，Pα は C₂ の外部にある。
  have h1 : 1 < √(17 - 8 * cos α) := by
    rw [lt_sqrt zero_le_one]
    linarith [cos_le_one α]
  have hne : (!₂[2, 0] : Plane) ≠ Pα α := by
    rw [← dist_pos, dist_center_Pα]
    linarith
  have h := NyushiMath.isLeast_dist_sphere zero_le_one hne
  rw [dist_center_Pα, abs_sub_comm, abs_of_pos (by linarith), ← C₂_eq_sphere] at h
  simpa only [IsL, dist_comm (Pα α)] using h

/-- (i) L(α) = √(17 - 8cos α) - 1 で，L(α) の 0 ≤ α < 2π での最大値は 4。 -/
theorem part1 :
    (∀ α ∈ Set.Ico 0 (2 * π), IsL α (√(17 - 8 * cos α) - 1)) ∧
      IsGreatest {l | ∃ α ∈ Set.Ico 0 (2 * π), IsL α l} 4 := by
  refine ⟨fun α _ ↦ isL α, ⟨π, ⟨pi_pos.le, by linarith [pi_pos]⟩, ?_⟩, ?_⟩
  -- cos α = -1 のとき √25 - 1 = 4。
  · have h := isL π
    rwa [cos_pi, show (17 - 8 * -1 : ℝ) = 5 ^ 2 by norm_num, sqrt_sq (by norm_num),
      show (5 - 1 : ℝ) = 4 by norm_num] at h
  · rintro l ⟨α, -, hl⟩
    rw [hl.unique (isL α)]
    have : √(17 - 8 * cos α) ≤ 5 := by
      rw [sqrt_le_left (by norm_num)]
      linarith [neg_one_le_cos α]
    linarith

/-- C₁ 上の点の座標の範囲：-3 ≤ x ≤ -1。 -/
theorem mem_Icc_of_mem_C₁ {P : Plane} (hP : P ∈ C₁) : P 0 ∈ Set.Icc (-3) (-1) := by
  have h : (P 0 + 2) ^ 2 + P 1 ^ 2 = 1 := hP
  have := abs_le_of_sq_le_sq' (a := P 0 + 2) (b := 1) (by nlinarith [sq_nonneg (P 1)]) zero_le_one
  constructor <;> linarith

/-- C₂ 上の点の座標の範囲：1 ≤ x ≤ 3，-1 ≤ y ≤ 1。 -/
theorem mem_Icc_of_mem_C₂ {Q : Plane} (hQ : Q ∈ C₂) :
    Q 0 ∈ Set.Icc 1 3 ∧ Q 1 ∈ Set.Icc (-1) 1 := by
  have h : (Q 0 - 2) ^ 2 + Q 1 ^ 2 = 1 := hQ
  have h0 := abs_le_of_sq_le_sq' (a := Q 0 - 2) (b := 1) (by nlinarith [sq_nonneg (Q 1)])
    zero_le_one
  have h1 := abs_le_of_sq_le_sq' (a := Q 1) (b := 1) (by nlinarith [sq_nonneg (Q 0 - 2)])
    zero_le_one
  exact ⟨⟨by linarith, by linarith⟩, h1⟩

/-- 直線 XY の傾きが m ならば，y の増加量は x の増加量の m 倍。 -/
theorem sub_eq_mul_of_hasSlope {X Y : Plane} {m : ℝ} (h : HasSlope line[ℝ, X, Y] m) :
    Y 1 - X 1 = m * (Y 0 - X 0) := by
  obtain ⟨c, hc⟩ := h
  have hX : X ∈ (line[ℝ, X, Y] : Set Plane) := left_mem_affineSpan_pair ℝ X Y
  have hY : Y ∈ (line[ℝ, X, Y] : Set Plane) := right_mem_affineSpan_pair ℝ X Y
  rw [hc, Set.mem_ofPred_eq] at hX hY
  linear_combination hY - hX

/-- x 座標の異なる2点 X，Y について，y の増加量が x の増加量の m 倍ならば，直線 XY の傾きは m。 -/
theorem hasSlope_of_sub_eq_mul {X Y : Plane} {m : ℝ} (hne : X 0 ≠ Y 0)
    (h : Y 1 - X 1 = m * (Y 0 - X 0)) : HasSlope line[ℝ, X, Y] m := by
  refine ⟨X 1 - m * X 0, ?_⟩
  rw [NyushiMath.line_eq_setOf_fin_two (a := m) (b := -1) (c := X 1 - m * X 0)
    (.inr (by norm_num)) (fun e ↦ hne (by rw [e])) (by ring) (by linear_combination -h)]
  ext Z
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro hZ <;> linear_combination -hZ

/-- 直線 y = mx + n が中心 (x₀, 0)，半径 1 の円と共有点 X をもつならば，中心と直線の距離は 1 以下
なので |mx₀ + n| ≤ √(m² + 1)。 -/
theorem abs_le_sqrt_of_mem {m n x₀ : ℝ} {X : Plane} (hX : (X 0 - x₀) ^ 2 + X 1 ^ 2 = 1)
    (hl : X 1 = m * X 0 + n) : |m * x₀ + n| ≤ √(m ^ 2 + 1) := by
  have h := NyushiMath.infDist_line !₂[x₀, 0] (a := m) (b := -1) (.inr (by norm_num)) n
  have hd : dist !₂[x₀, 0] X = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, NyushiMath.dist_sq_eq_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hX
  have hle := Metric.infDist_le_dist_of_mem (x := !₂[x₀, 0])
    (s := {Y : Plane | m * Y 0 + -1 * Y 1 + n = 0}) (y := X)
    (by rw [Set.mem_ofPred_eq]; linear_combination -hl)
  rw [h, hd, div_le_one (by positivity)] at hle
  simpa using hle

/-- 2m ≤ √(m² + 1) ならば m ≤ √3/3（m > 0 のとき，両辺を2乗して m² ≤ 1/3）。 -/
theorem le_of_two_mul_le_sqrt {m : ℝ} (h : 2 * m ≤ √(m ^ 2 + 1)) : m ≤ √3 / 3 := by
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (by positivity)
  · have h2 := (le_sqrt' (by positivity)).1 h
    refine (sq_le_sq₀ hm.le (by positivity)).1 ?_
    rw [div_pow, sq_sqrt zero_le_three]
    linarith

/-- 直線 PQ の傾きは √3/3 以下：y = mx + n が C₁，C₂ の両方と共有点をもつ条件
2m - √(m² + 1) ≤ n ≤ -2m + √(m² + 1) を満たす n があることから，2m ≤ √(m² + 1)。 -/
theorem slope_le {P Q : Plane} {m : ℝ} (hP : P ∈ C₁) (hQ : Q ∈ C₂)
    (h : HasSlope line[ℝ, P, Q] m) : m ≤ √3 / 3 := by
  have hPQ := sub_eq_mul_of_hasSlope h
  have h1 := abs_le_sqrt_of_mem (m := m) (n := P 1 - m * P 0) (x₀ := -2) (X := P)
    (by rw [sub_neg_eq_add]; exact hP) (by ring)
  have h2 := abs_le_sqrt_of_mem (m := m) (n := P 1 - m * P 0) (x₀ := 2) (X := Q) hQ
    (by linear_combination hPQ)
  have h3 : 2 * m ≤ √(m ^ 2 + 1) := by linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]
  exact le_of_two_mul_le_sqrt h3

/-- P(-3/2, -√3/2)，Q(3/2, √3/2)（共通内接線の接点）は C₁，C₂ 上にある。 -/
theorem tangent_points_mem :
    (!₂[-(3 / 2), -(√3 / 2)] : Plane) ∈ C₁ ∧ (!₂[3 / 2, √3 / 2] : Plane) ∈ C₂ := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt zero_le_three
  constructor
  · simp only [C₁, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination h3 / 4
  · simp only [C₂, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination h3 / 4

/-- (ii) 直線 PQ の傾き m の最大値は √3/3。 -/
theorem part2 :
    IsGreatest {m | ∃ P ∈ C₁, ∃ Q ∈ C₂, HasSlope line[ℝ, P, Q] m} (√3 / 3) := by
  refine ⟨⟨_, tangent_points_mem.1, _, tangent_points_mem.2, hasSlope_of_sub_eq_mul ?_ ?_⟩, ?_⟩
  · simp only [Matrix.cons_val_zero]
    norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rintro m ⟨P, hP, Q, hQ, h⟩
    exact slope_le hP hQ h

/-- 正方形 PQRS で R の y 座標が正のとき，PS→ は PQ→ を反時計回りに π/2 回転したもの：
PQ→ = (a, b) とすると PS→ = QR→ = (-b, a)。 -/
theorem eq_of_setting {P Q R S : Plane} (h : Setting P Q R S) :
    S 0 = P 0 - (Q 1 - P 1) ∧ S 1 = P 1 + (Q 0 - P 0) ∧
      R 0 = Q 0 - (Q 1 - P 1) ∧ R 1 = Q 1 + (Q 0 - P 0) := by
  obtain ⟨hP, hQ, ⟨-, h1, h2, h3, a1, a2, a3, a4⟩, hR⟩ := h
  -- QR→ = PS→
  have hv := NyushiMath.sub_eq_sub_of_angle_eq_pi_div_two a1 a2 a3 a4
  have hv0 : R 0 - Q 0 = S 0 - P 0 := by simpa using congrArg (fun X : Plane ↦ X 0) hv
  have hv1 : R 1 - Q 1 = S 1 - P 1 := by simpa using congrArg (fun X : Plane ↦ X 1) hv
  -- PS→ ⊥ PQ→，|PS→| = |PQ→|
  have hin := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 a1
  simp only [vsub_eq_sub, NyushiMath.inner_eq_fin_two, PiLp.sub_apply] at hin
  have hd : dist S P ^ 2 = dist P Q ^ 2 := by rw [h1, h2, h3]
  rw [NyushiMath.dist_sq_eq_fin_two, NyushiMath.dist_sq_eq_fin_two] at hd
  have hP0 := mem_Icc_of_mem_C₁ hP
  obtain ⟨hQ0, hQ1⟩ := mem_Icc_of_mem_C₂ hQ
  have ha : 0 < Q 0 - P 0 := by linarith [hP0.2, hQ0.1]
  -- PS→ の y 成分 d は d² = a²。d = -a なら R の y 座標が負になる。
  have hsq : (S 1 - P 1) ^ 2 = (Q 0 - P 0) ^ 2 := by
    have hL : 0 < (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 := by positivity
    refine mul_left_cancel₀ hL.ne' ?_
    linear_combination (Q 0 - P 0) ^ 2 * hd -
      ((S 0 - P 0) * (Q 0 - P 0) - (S 1 - P 1) * (Q 1 - P 1)) * hin
  have hS1 : S 1 - P 1 = Q 0 - P 0 := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_right fun hneg ↦ ?_
    linarith [hP0.2, hQ0.1, hQ1.2]
  have hS0 : S 0 - P 0 = -(Q 1 - P 1) := by
    refine mul_right_cancel₀ ha.ne' ?_
    linear_combination hin - (Q 1 - P 1) * hS1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- C₁ 上の点 P，C₂ 上の点 Q に対し，PQ→ = (a, b) を反時計回りに π/2 回転した (-b, a) を
P，Q に加えた点を S，R とすると，設定をみたす。 -/
theorem setting_of_mem {P Q : Plane} (hP : P ∈ C₁) (hQ : Q ∈ C₂) :
    Setting P Q !₂[Q 0 - (Q 1 - P 1), Q 1 + (Q 0 - P 0)]
      !₂[P 0 - (Q 1 - P 1), P 1 + (Q 0 - P 0)] := by
  have hP0 := mem_Icc_of_mem_C₁ hP
  obtain ⟨hQ0, hQ1⟩ := mem_Icc_of_mem_C₂ hQ
  refine ⟨hP, hQ, ⟨fun e ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e] at hP0
    linarith [hP0.2, hQ0.1]
  iterate 3
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, NyushiMath.dist_sq_eq_fin_two,
      NyushiMath.dist_sq_eq_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  iterate 4
    refine (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 ?_
    simp only [vsub_eq_sub, NyushiMath.inner_eq_fin_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hP0.2, hQ0.1, hQ1.1]

/-- 直線 PQ の傾きを m とすると m < 1 で，直線 PR（PQ を P を中心に π/4 回転したもの）の傾き m' は
(1 + m)/(1 - m)。 -/
theorem slope_PR_eq {P Q R S : Plane} {m m' : ℝ} (h : Setting P Q R S)
    (hm : HasSlope line[ℝ, P, Q] m) (hm1 : m < 1) (hm' : HasSlope line[ℝ, P, R] m') :
    m' = (1 + m) / (1 - m) := by
  obtain ⟨-, -, hR0, hR1⟩ := eq_of_setting h
  have e := sub_eq_mul_of_hasSlope hm
  have e' := sub_eq_mul_of_hasSlope hm'
  have ha : 0 < Q 0 - P 0 := by
    linarith [(mem_Icc_of_mem_C₁ h.1).2, (mem_Icc_of_mem_C₂ h.2.1).1.1]
  rw [eq_div_iff (by linarith)]
  refine mul_right_cancel₀ ha.ne' ?_
  rw [hR0, hR1] at e'
  linear_combination -e' + (1 + m') * e

/-- √3/3 < 1。 -/
theorem sqrt_three_div_three_lt_one : √3 / 3 < 1 := by
  rw [div_lt_one three_pos, sqrt_lt' three_pos]
  norm_num

/-- m = √3/3 のとき (1 + m)/(1 - m) = 2 + √3。 -/
theorem slope_PR_value : (1 + √3 / 3) / (1 - √3 / 3) = 2 + √3 := by
  rw [div_eq_iff (by linarith [sqrt_three_div_three_lt_one])]
  linear_combination (1 / 3 : ℝ) * sq_sqrt (zero_le_three (α := ℝ))

/-- (iii) 直線 PR の傾き m' の最大値は 2 + √3。 -/
theorem part3 :
    IsGreatest {m' | ∃ P Q R S, Setting P Q R S ∧ HasSlope line[ℝ, P, R] m'} (2 + √3) := by
  constructor
  -- m = √3/3 となる P，Q をとる。
  · refine ⟨_, _, _, _, setting_of_mem tangent_points_mem.1 tangent_points_mem.2,
      hasSlope_of_sub_eq_mul ?_ ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · intro e
      linarith [sqrt_three_div_three_lt_one]
    · linear_combination sq_sqrt (zero_le_three (α := ℝ))
  · rintro m' ⟨P, Q, R, S, h, hm'⟩
    have ha : 0 < Q 0 - P 0 := by
      linarith [(mem_Icc_of_mem_C₁ h.1).2, (mem_Icc_of_mem_C₂ h.2.1).1.1]
    have hm : HasSlope line[ℝ, P, Q] ((Q 1 - P 1) / (Q 0 - P 0)) :=
      hasSlope_of_sub_eq_mul (by linarith) (div_mul_cancel₀ _ ha.ne').symm
    have hle := slope_le h.1 h.2.1 hm
    have hlt := sqrt_three_div_three_lt_one
    -- (1 + m)/(1 - m) は m < 1 で単調増加。
    rw [slope_PR_eq h hm (hle.trans_lt hlt) hm', ← slope_PR_value]
    exact div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)

/-- 三角関数の合成：sin α - cos α = √2 sin(α - π/4)。 -/
theorem sin_sub_cos (α : ℝ) : sin α - cos α = √2 * sin (α - π / 4) := by
  rw [sin_sub, cos_pi_div_four, sin_pi_div_four]
  linear_combination -(sin α - cos α) / 2 * sq_sqrt (zero_le_two (α := ℝ))

/-- C₁ 上の点 P(-2 + cos α, sin α) について y - x = 2 + √2 sin(α - π/4) ≤ 2 + √2 で，等号が成り立つ
のは P(-2 - √2/2, √2/2) のとき（α = 3π/4）だけ。 -/
theorem sub_le_of_mem_C₁ {P : Plane} (hP : P ∈ C₁) :
    P 1 - P 0 ≤ 2 + √2 ∧ (P 1 - P 0 = 2 + √2 → P = !₂[-2 - √2 / 2, √2 / 2]) := by
  obtain ⟨α, -, h0, h1⟩ := NyushiMath.exists_cos_sin_Ico hP 0
  have e : P 1 - P 0 = 2 + √2 * sin (α - π / 4) := by
    linear_combination h1 - h0 + sin_sub_cos α
  have h2 : 0 < √2 := by positivity
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [e]
    nlinarith [sin_le_one (α - π / 4)]
  · have hs : sin (α - π / 4) = 1 := mul_left_cancel₀ h2.ne' (by linarith)
    -- α = 3π/4 + 2kπ
    obtain ⟨k, hk⟩ := sin_eq_one_iff.1 hs
    have hα : α = 3 * π / 4 + k * (2 * π) := by linear_combination -hk
    rw [hα, cos_add_int_mul_two_pi, NyushiMath.cos_three_pi_div_four] at h0
    rw [hα, sin_add_int_mul_two_pi, NyushiMath.sin_three_pi_div_four] at h1
    exact NyushiMath.eq_vec_iff_fin_two.2 ⟨by linarith, h1⟩

/-- C₂ 上の点 Q で x 座標が 3 のものは Q(3, 0) だけ。 -/
theorem eq_of_mem_C₂ {Q : Plane} (hQ : Q ∈ C₂) (h : Q 0 = 3) : Q = !₂[3, 0] := by
  have hQ' : (Q 0 - 2) ^ 2 + Q 1 ^ 2 = 1 := hQ
  rw [h] at hQ'
  exact NyushiMath.eq_vec_iff_fin_two.2 ⟨h, pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩

/-- P(-2 - √2/2, √2/2)，Q(3, 0) は C₁，C₂ 上にある。 -/
theorem max_points_mem :
    (!₂[-2 - √2 / 2, √2 / 2] : Plane) ∈ C₁ ∧ (!₂[3, 0] : Plane) ∈ C₂ := by
  constructor
  · simp only [C₁, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 2 : ℝ) * sq_sqrt (zero_le_two (α := ℝ))
  · simp only [C₂, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- P(-2 - √2/2, √2/2)，Q(3, 0) のとき，S の y 座標が 5 + √2 となる R，S がある。 -/
theorem exists_setting_max :
    ∃ R S, Setting !₂[-2 - √2 / 2, √2 / 2] !₂[3, 0] R S ∧ S 1 = 5 + √2 := by
  refine ⟨_, _, setting_of_mem max_points_mem.1 max_points_mem.2, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- (iv) 点 S の y 座標の最大値は 5 + √2 で，そのとき P(-2 - √2/2, √2/2)，Q(3, 0)。 -/
theorem part4 :
    IsGreatest yValues (5 + √2) ∧
      ∀ P Q, IsMaximizer P Q ↔ P = !₂[-2 - √2 / 2, √2 / 2] ∧ Q = !₂[3, 0] := by
  have hmax : IsGreatest yValues (5 + √2) := by
    obtain ⟨R, S, h, hS⟩ := exists_setting_max
    refine ⟨⟨_, _, R, S, h, hS⟩, ?_⟩
    rintro y ⟨P, Q, R, S, h, rfl⟩
    linarith [(eq_of_setting h).2.1, (sub_le_of_mem_C₁ h.1).1, (mem_Icc_of_mem_C₂ h.2.1).1.2]
  refine ⟨hmax, fun P Q ↦ ⟨?_, ?_⟩⟩
  -- 最大のとき，y₁ - x₁ ≤ 2 + √2 と x₂ ≤ 3 の両方で等号が成り立つ。
  · rintro ⟨R, S, h, hS⟩
    have e := hS.unique hmax
    have e1 := (eq_of_setting h).2.1
    obtain ⟨hP, hP'⟩ := sub_le_of_mem_C₁ h.1
    have hQ := (mem_Icc_of_mem_C₂ h.2.1).1.2
    exact ⟨hP' (by linarith), eq_of_mem_C₂ h.2.1 (by linarith)⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨R, S, h, hS⟩ := exists_setting_max
    exact ⟨R, S, h, hS ▸ hmax⟩

namespace Alt.TrigComposition

/-- 三角関数の合成による評価：|sin θ - m cos θ| ≤ √(m² + 1)。 -/
theorem abs_sin_sub_mul_cos_le (m θ : ℝ) : |sin θ - m * cos θ| ≤ √(m ^ 2 + 1) := by
  have h := Set.mem_range_self (f := fun θ ↦ 1 * sin θ + -m * cos θ) θ
  rw [NyushiMath.range_mul_sin_add_mul_cos, Set.mem_Icc, ← abs_le] at h
  rwa [show 1 * sin θ + -m * cos θ = sin θ - m * cos θ by ring,
    show 1 ^ 2 + (-m) ^ 2 = m ^ 2 + 1 by ring] at h

/-- (ii) 別解（三角関数の合成）：直線 PQ の傾き m の最大値は √3/3。P(-2 + cos α, sin α)，
Q(2 + cos β, sin β) とおくと 4m = (sin β - m cos β) - (sin α - m cos α) ≤ 2√(m² + 1)。 -/
theorem part2 :
    IsGreatest {m | ∃ P ∈ C₁, ∃ Q ∈ C₂, HasSlope line[ℝ, P, Q] m} (√3 / 3) := by
  refine ⟨⟨_, tangent_points_mem.1, _, tangent_points_mem.2, hasSlope_of_sub_eq_mul ?_ ?_⟩, ?_⟩
  · simp only [Matrix.cons_val_zero]
    norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rintro m ⟨P, hP, Q, hQ, h⟩
    obtain ⟨α, -, hP0, hP1⟩ := NyushiMath.exists_cos_sin_Ico hP 0
    obtain ⟨β, -, hQ0, hQ1⟩ := NyushiMath.exists_cos_sin_Ico hQ 0
    have e : 4 * m = (sin β - m * cos β) - (sin α - m * cos α) := by
      linear_combination -sub_eq_mul_of_hasSlope h + hQ1 - hP1 - m * hQ0 + m * hP0
    have h3 : 2 * m ≤ √(m ^ 2 + 1) := by
      linarith [(abs_le.1 (abs_sin_sub_mul_cos_le m α)).1,
        (abs_le.1 (abs_sin_sub_mul_cos_le m β)).2]
    exact le_of_two_mul_le_sqrt h3

end Alt.TrigComposition

namespace Alt.TangentLine

/-- C₁ 上の点 P について，直線 y = x + k が C₁ と共有点をもつ条件から k = y - x ≤ 2 + √2 で，等号が
成り立つのは接点 P(-2 - √2/2, √2/2) のときだけ。 -/
theorem sub_le_of_mem_C₁ {P : Plane} (hP : P ∈ C₁) :
    P 1 - P 0 ≤ 2 + √2 ∧ (P 1 - P 0 = 2 + √2 → P = !₂[-2 - √2 / 2, √2 / 2]) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have hP' : (P 0 + 2) ^ 2 + P 1 ^ 2 = 1 := hP
  constructor
  · have h := abs_le_sqrt_of_mem (m := 1) (n := P 1 - P 0) (x₀ := -2) (X := P)
      (by rw [sub_neg_eq_add]; exact hP) (by ring)
    rw [show (1 ^ 2 + 1 : ℝ) = 2 by norm_num] at h
    linarith [(abs_le.1 h).2]
  -- k = 2 + √2 のとき，y を消去した2次方程式は重解 x = -2 - √2/2 をもつ。
  · intro h
    have h0 : P 0 + 2 + √2 / 2 = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.1 ?_
      linear_combination hP' / 2 - (P 1 + P 0 + 2 + √2) / 2 * h - h2 / 4
    exact NyushiMath.eq_vec_iff_fin_two.2 ⟨by linarith, by linarith⟩

/-- (iv) 別解（直線 y = x + k と円の共有点）：点 S の y 座標の最大値は 5 + √2 で，そのとき
P(-2 - √2/2, √2/2)，Q(3, 0)。S の y 座標は (y₁ - x₁) + x₂ で，y₁ - x₁ = k が最大となるのは
直線 y = x + k が C₁ に上側で接するとき。 -/
theorem part4 :
    IsGreatest yValues (5 + √2) ∧
      ∀ P Q, IsMaximizer P Q ↔ P = !₂[-2 - √2 / 2, √2 / 2] ∧ Q = !₂[3, 0] := by
  have hmax : IsGreatest yValues (5 + √2) := by
    obtain ⟨R, S, h, hS⟩ := exists_setting_max
    refine ⟨⟨_, _, R, S, h, hS⟩, ?_⟩
    rintro y ⟨P, Q, R, S, h, rfl⟩
    linarith [(eq_of_setting h).2.1, (sub_le_of_mem_C₁ h.1).1, (mem_Icc_of_mem_C₂ h.2.1).1.2]
  refine ⟨hmax, fun P Q ↦ ⟨?_, ?_⟩⟩
  -- 最大のとき，y₁ - x₁ ≤ 2 + √2 と x₂ ≤ 3 の両方で等号が成り立つ。
  · rintro ⟨R, S, h, hS⟩
    have e := hS.unique hmax
    have e1 := (eq_of_setting h).2.1
    obtain ⟨hP, hP'⟩ := sub_le_of_mem_C₁ h.1
    have hQ := (mem_Icc_of_mem_C₂ h.2.1).1.2
    exact ⟨hP' (by linarith), eq_of_mem_C₂ h.2.1 (by linarith)⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨R, S, h, hS⟩ := exists_setting_max
    exact ⟨R, S, h, hS ▸ hmax⟩

end Alt.TangentLine

end NyushiMath.UEC.Y2026.InfoEng.Problem03
