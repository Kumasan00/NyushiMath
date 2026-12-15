module

public import Mathlib
import NyushiMath.Lib.Distance

/-!
# 円と直線・2円の位置関係

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 円と直線の位置関係：中心と直線の距離 d と半径 r について，d < r なら2点で交わり，
  d = r なら接し（共有点1個），d > r なら共有点をもたない。
- 2円の位置関係：半径 r₁, r₂ の2円の中心間の距離 d について，|r₁ - r₂| < d < r₁ + r₂ なら
  2点で交わり，d = r₁ + r₂（外接）または d = |r₁ - r₂|（内接）なら共有点1個，それ以外は0個。
- 円が直線に接する条件：円と直線が接することと，中心と直線の距離が半径に等しいことは同値
  （球と平面も同じ）。接することは `EuclideanGeometry.Sphere.IsTangent` で書く。

円は `Metric.sphere`（接する条件では `EuclideanGeometry.Sphere`），共有点の個数は `Set.encard` で
書く。`ℝ × ℝ` の距離は max 距離なので，座標平面は `EuclideanSpace ℝ (Fin 2)` で書く。
-/

@[expose] public section

namespace NyushiMath

open RealInnerProductSpace

/-- 円と直線の共有点：a ≠ 0 または b ≠ 0 のとき，k = ax₀ + by₀ + c，N = a² + b² とおくと，
中心 P(x₀, y₀)，半径 r の円と直線 ax + by + c = 0 の共有点は，直線上の点
(x₀ - ka/N - bs, y₀ - kb/N + as) のうち N s² = r² - k²/N（r ≥ 0）となるものである
（垂線の足から直線に沿って s だけ進んだ点。中心からの距離の2乗は k²/N + N s²）。 -/
theorem sphere_inter_line_eq_image (P : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (c r : ℝ) :
    Metric.sphere P r ∩ {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0} =
      (fun s : ℝ ↦ !₂[P 0 - (a * P 0 + b * P 1 + c) * a / (a ^ 2 + b ^ 2) - b * s,
        P 1 - (a * P 0 + b * P 1 + c) * b / (a ^ 2 + b ^ 2) + a * s]) ''
        {s | 0 ≤ r ∧ (a ^ 2 + b ^ 2) * s ^ 2 =
          r ^ 2 - (a * P 0 + b * P 1 + c) ^ 2 / (a ^ 2 + b ^ 2)} := by
  have hN : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  have hN0 : a ^ 2 + b ^ 2 ≠ 0 := hN.ne'
  set k := a * P 0 + b * P 1 + c
  -- 中心からの距離の2乗。
  have hdist (X : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
      dist X P = r ↔ 0 ≤ r ∧ (X 0 - P 0) ^ 2 + (X 1 - P 1) ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    constructor
    · rintro rfl
      exact ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).symm⟩
    · rintro ⟨hr, h⟩
      rw [h, Real.sqrt_sq hr]
  ext X
  simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_ofPred_eq, Set.mem_image, hdist]
  constructor
  · rintro ⟨⟨hr, hX⟩, hl⟩
    have hk : k ^ 2 = (a * (X 0 - P 0) + b * (X 1 - P 1)) ^ 2 := by
      rw [show a * (X 0 - P 0) + b * (X 1 - P 1) = -k by linear_combination hl]
      ring
    -- s = (a(X₁ - y₀) - b(X₀ - x₀))/N。
    refine ⟨(a * (X 1 - P 1) - b * (X 0 - P 0)) / (a ^ 2 + b ^ 2), ⟨hr, ?_⟩, ?_⟩
    · rw [hk, ← hX]
      field_simp
      ring
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        field_simp
        linear_combination (-a) * hl
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp
        linear_combination (-b) * hl
  · rintro ⟨s, ⟨hr, hs⟩, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨⟨hr, ?_⟩, ?_⟩
    · have : r ^ 2 = (a ^ 2 + b ^ 2) * s ^ 2 + k ^ 2 / (a ^ 2 + b ^ 2) := by linarith
      rw [this]
      field_simp
      ring
    · field_simp
      ring

/-- `sphere_inter_line_eq_image` の媒介変数表示は単射。 -/
theorem injective_line_param (x₀ y₀ : ℝ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Function.Injective (fun s : ℝ ↦ (!₂[x₀ - b * s, y₀ + a * s] : EuclideanSpace ℝ (Fin 2))) := by
  intro s t h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  rcases hab with ha | hb
  · exact mul_left_cancel₀ ha (by linarith)
  · exact mul_left_cancel₀ hb (by linarith)

/-- 2次方程式 N s² = D（N > 0）の実数解の個数は，D > 0 なら2個，D = 0 なら1個，D < 0 なら0個。 -/
theorem encard_mul_sq_eq {N : ℝ} (hN : 0 < N) (D : ℝ) :
    {s : ℝ | N * s ^ 2 = D}.encard = if 0 < D then 2 else if D = 0 then 1 else 0 := by
  have hs : {s : ℝ | N * s ^ 2 = D} = {s | s ^ 2 = D / N} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    rw [eq_div_iff hN.ne', mul_comm]
  rw [hs]
  split_ifs with hD hD0
  · have hp : 0 < √(D / N) := Real.sqrt_pos.mpr (div_pos hD hN)
    rw [show {s : ℝ | s ^ 2 = D / N} = {√(D / N), -√(D / N)} by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt (div_pos hD hN).le]]
    exact Set.encard_pair (by linarith)
  · rw [show {s : ℝ | s ^ 2 = D / N} = {0} by
      ext s
      simp [hD0]]
    exact Set.encard_singleton 0
  · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro s hs
    have : D / N < 0 := div_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp hD) hD0) hN
    nlinarith [sq_nonneg s, show s ^ 2 = D / N from hs]

/-- 円と直線の位置関係：a ≠ 0 または b ≠ 0 のとき，中心 P(x₀, y₀)，半径 r の円と
直線 ax + by + c = 0 の共有点の個数は，中心と直線の距離 d = |ax₀ + by₀ + c|/√(a² + b²) について
d < r なら2個，d = r なら1個（接する），d > r なら0個。 -/
theorem encard_sphere_inter_line (P : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (c r : ℝ) :
    (Metric.sphere P r ∩ {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0}).encard =
      if |a * P 0 + b * P 1 + c| / √(a ^ 2 + b ^ 2) < r then 2
      else if |a * P 0 + b * P 1 + c| / √(a ^ 2 + b ^ 2) = r then 1 else 0 := by
  have hN : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  set k := a * P 0 + b * P 1 + c
  set d := |k| / √(a ^ 2 + b ^ 2)
  have hd0 : 0 ≤ d := by positivity
  have hd2 : d ^ 2 = k ^ 2 / (a ^ 2 + b ^ 2) := by
    rw [div_pow, sq_abs, Real.sq_sqrt hN.le]
  rw [sphere_inter_line_eq_image P hab c r]
  have hinj := injective_line_param
    (P 0 - k * a / (a ^ 2 + b ^ 2)) (P 1 - k * b / (a ^ 2 + b ^ 2)) hab
  rw [hinj.encard_image]
  split_ifs with h1 h2
  · -- d < r：r > 0 かつ r² - d² > 0。
    have hr : 0 ≤ r := hd0.trans h1.le
    have hpos : 0 < r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2) := by rw [← hd2]; nlinarith
    rw [show {s : ℝ | 0 ≤ r ∧ (a ^ 2 + b ^ 2) * s ^ 2 = r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2)} =
      {s | (a ^ 2 + b ^ 2) * s ^ 2 = r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2)} by simp [hr],
      encard_mul_sq_eq hN]
    simp [hpos]
  · -- d = r：r² - d² = 0。
    have hr : 0 ≤ r := h2 ▸ hd0
    have hz : r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2) = 0 := by rw [← hd2, h2]; ring
    rw [show {s : ℝ | 0 ≤ r ∧ (a ^ 2 + b ^ 2) * s ^ 2 = r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2)} =
      {s | (a ^ 2 + b ^ 2) * s ^ 2 = r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2)} by simp [hr],
      encard_mul_sq_eq hN]
    simp [hz]
  · -- d > r：r < 0 なら円は空，r ≥ 0 なら r² - d² < 0。
    have hlt : r < d := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro s ⟨hr, hs⟩
    rw [← hd2] at hs
    nlinarith [sq_nonneg s]

/-- `encard_sphere_inter_sphere` で使う同値：中心間の距離 D > 0，半径 r₁, r₂ > 0 のとき，
|D² + r₁² - r₂²|/(2D) < r₁ ⇔ |r₁ - r₂| < D < r₁ + r₂。 -/
theorem radicalAxis_dist_lt_iff {D r₁ r₂ : ℝ} (hD : 0 < D) (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    |D ^ 2 + r₁ ^ 2 - r₂ ^ 2| / (2 * D) < r₁ ↔ |r₁ - r₂| < D ∧ D < r₁ + r₂ := by
  rw [div_lt_iff₀ (by positivity), abs_lt, abs_sub_lt_iff]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith
  · rintro ⟨⟨hA, hB⟩, hC⟩
    constructor
    · nlinarith [mul_pos (by linarith : 0 < D + r₁ - r₂) (by linarith : 0 < D + r₁ + r₂)]
    · nlinarith [mul_pos (by linarith : 0 < r₁ + r₂ - D) (by linarith : 0 < D - r₁ + r₂)]

/-- `encard_sphere_inter_sphere` で使う同値：中心間の距離 D > 0，半径 r₁, r₂ > 0 のとき，
|D² + r₁² - r₂²|/(2D) = r₁ ⇔ D = r₁ + r₂ または D = |r₁ - r₂|。 -/
theorem radicalAxis_dist_eq_iff {D r₁ r₂ : ℝ} (hD : 0 < D) (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    |D ^ 2 + r₁ ^ 2 - r₂ ^ 2| / (2 * D) = r₁ ↔ D = r₁ + r₂ ∨ D = |r₁ - r₂| := by
  rw [div_eq_iff (by positivity), abs_eq (by positivity), eq_comm (a := D) (b := |r₁ - r₂|),
    abs_eq hD.le]
  constructor
  · rintro (h | h)
    · -- (D - r₁)² = r₂²
      have : (D - r₁ - r₂) * (D - r₁ + r₂) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · left; linarith
      · right; left; linarith
    · -- (D + r₁)² = r₂²
      have : (D + r₁ - r₂) * (D + r₁ + r₂) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · right; right; linarith
      · nlinarith
  · rintro (h | h | h)
    · left; rw [h]; ring
    · left; rw [← h]; ring
    · right; rw [show D = r₂ - r₁ by linarith]; ring

/-- 2円の位置関係：中心が異なる半径 r₁, r₂ > 0 の2円の共有点の個数は，中心間の距離 d について
|r₁ - r₂| < d < r₁ + r₂ なら2個，d = r₁ + r₂（外接）または d = |r₁ - r₂|（内接）なら1個，
それ以外は0個。 -/
theorem encard_sphere_inter_sphere {O₁ O₂ : EuclideanSpace ℝ (Fin 2)} (hO : O₁ ≠ O₂)
    {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    (Metric.sphere O₁ r₁ ∩ Metric.sphere O₂ r₂).encard =
      if |r₁ - r₂| < dist O₁ O₂ ∧ dist O₁ O₂ < r₁ + r₂ then 2
      else if dist O₁ O₂ = r₁ + r₂ ∨ dist O₁ O₂ = |r₁ - r₂| then 1 else 0 := by
  set D := dist O₁ O₂
  have hD : 0 < D := dist_pos.mpr hO
  have hdist (X O : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
      dist X O = r ↔ 0 ≤ r ∧ (X 0 - O 0) ^ 2 + (X 1 - O 1) ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    constructor
    · rintro rfl
      exact ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).symm⟩
    · rintro ⟨hr, h⟩
      rw [h, Real.sqrt_sq hr]
  have hD2 : D ^ 2 = (O₁ 0 - O₂ 0) ^ 2 + (O₁ 1 - O₂ 1) ^ 2 := ((hdist O₁ O₂ D).mp rfl).2.symm
  -- 2円の共有点は，円 O₁ と根軸（2円の方程式の差）の共有点。
  set a := 2 * (O₂ 0 - O₁ 0)
  set b := 2 * (O₂ 1 - O₁ 1)
  set c := O₁ 0 ^ 2 + O₁ 1 ^ 2 - O₂ 0 ^ 2 - O₂ 1 ^ 2 - r₁ ^ 2 + r₂ ^ 2
  have hset : Metric.sphere O₁ r₁ ∩ Metric.sphere O₂ r₂ =
      Metric.sphere O₁ r₁ ∩ {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0} := by
    ext X
    simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_ofPred_eq, hdist]
    constructor
    · rintro ⟨⟨hr₁, e₁⟩, ⟨hr₂, e₂⟩⟩
      exact ⟨⟨hr₁, e₁⟩, by simp only [a, b, c]; linear_combination e₁ - e₂⟩
    · rintro ⟨⟨hr₁, e₁⟩, e⟩
      exact ⟨⟨hr₁, e₁⟩, h₂.le, by simp only [a, b, c] at e; linear_combination e₁ - e⟩
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    apply hO
    ext i
    fin_cases i
    · simp only [a] at h; simp; linarith [h.1]
    · simp only [b] at h; simp; linarith [h.2]
  rw [hset, encard_sphere_inter_line O₁ hab c r₁]
  -- 中心 O₁ と根軸の距離は |D² + r₁² - r₂²|/(2D)。
  have hk : a * O₁ 0 + b * O₁ 1 + c = -(D ^ 2 + r₁ ^ 2 - r₂ ^ 2) := by
    rw [hD2]; simp only [a, b, c]; ring
  have hs : √(a ^ 2 + b ^ 2) = 2 * D := by
    rw [show a ^ 2 + b ^ 2 = (2 * D) ^ 2 by simp only [a, b]; rw [mul_pow 2 D, hD2]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hk, hs, abs_neg]
  exact if_congr (radicalAxis_dist_lt_iff hD h₁ h₂) rfl
    (if_congr (radicalAxis_dist_eq_iff hD h₁ h₂) rfl rfl)

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 球面と超平面が接する条件：a ≠ 0 のとき，球面 s と超平面 ℓ: ⟪a, x⟫ + c = 0 が接することと，
中心と ℓ の距離 |⟪a, 中心⟫ + c|/‖a‖ が半径に等しいことは同値。接点は中心から ℓ へ下ろした垂線の足。 -/
theorem isTangent_hyperplane_iff (s : EuclideanGeometry.Sphere E) {a : E} (ha : a ≠ 0) (c : ℝ)
    (ℓ : AffineSubspace ℝ E) (hℓ : (ℓ : Set E) = {x | ⟪a, x⟫ + c = 0}) :
    s.IsTangent ℓ ↔ |⟪a, s.center⟫ + c| / ‖a‖ = s.radius := by
  constructor
  · intro h
    rw [← infDist_hyperplane ha, ← hℓ]
    exact h.infDist_eq_radius
  · intro h
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    set t := (⟪a, s.center⟫ + c) / ‖a‖ ^ 2 with ht
    -- 接点は垂線の足 q = 中心 - t a。
    set q := s.center - t • a
    have hq : ⟪a, q⟫ + c = 0 := by
      simp only [q, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ht]
      field_simp
      ring
    have hqℓ : q ∈ ℓ := by
      rw [← SetLike.mem_coe, hℓ]
      exact hq
    refine ⟨q, ?_, hqℓ, fun x hx ↦ ?_⟩
    · rw [EuclideanGeometry.mem_sphere, dist_eq_norm, show q - s.center = -(t • a) by simp [q],
        norm_neg, norm_smul, Real.norm_eq_abs, ht, abs_div, abs_of_pos (pow_pos hna 2), ← h]
      field_simp
    · have hx' : ⟪a, x⟫ + c = 0 := by
        rw [← SetLike.mem_coe, hℓ] at hx
        exact hx
      rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub,
        show q - s.center = -(t • a) by simp [q], inner_neg_right, inner_smul_right,
        real_inner_comm, inner_sub_right]
      linear_combination (-t) * (hx' - hq)

/-- 円と直線が接する条件：a ≠ 0 または b ≠ 0 のとき，座標平面の円 s と直線 ℓ: ax + by + c = 0 が
接することと，中心 (x₀, y₀) と ℓ の距離 |ax₀ + by₀ + c|/√(a² + b²) が半径に等しいことは同値。
球面と超平面が接する条件（`isTangent_hyperplane_iff`）で座標平面の場合。 -/
theorem isTangent_line_iff (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hℓ : (ℓ : Set (EuclideanSpace ℝ (Fin 2))) = {X | a * X 0 + b * X 1 + c = 0}) :
    s.IsTangent ℓ ↔ |a * s.center 0 + b * s.center 1 + c| / √(a ^ 2 + b ^ 2) = s.radius := by
  have hv : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp at h0 h1
    tauto
  have hs : {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0} =
      {X | ⟪!₂[a, b], X⟫ + c = 0} := by
    ext X
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, mul_comm]
  rw [isTangent_hyperplane_iff s hv c ℓ (hℓ.trans hs), EuclideanSpace.norm_eq]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, mul_comm]

/-- 球と平面が接する条件：a, b, c のいずれかが 0 でないとき，座標空間の球面 s と
平面 ℓ: ax + by + cz + d = 0 が接することと，中心 (x₀, y₀, z₀) と ℓ の距離
|ax₀ + by₀ + cz₀ + d|/√(a² + b² + c²) が半径に等しいことは同値。
球面と超平面が接する条件（`isTangent_hyperplane_iff`）で座標空間の場合。 -/
theorem isTangent_plane_iff (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 3)))
    {a b c : ℝ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (d : ℝ)
    (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hℓ : (ℓ : Set (EuclideanSpace ℝ (Fin 3))) = {X | a * X 0 + b * X 1 + c * X 2 + d = 0}) :
    s.IsTangent ℓ ↔
      |a * s.center 0 + b * s.center 1 + c * s.center 2 + d| / √(a ^ 2 + b ^ 2 + c ^ 2) =
        s.radius := by
  have hv : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp at h0 h1 h2
    tauto
  have hs : {X : EuclideanSpace ℝ (Fin 3) | a * X 0 + b * X 1 + c * X 2 + d = 0} =
      {X | ⟪!₂[a, b, c], X⟫ + d = 0} := by
    ext X
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct, mul_comm]
  rw [isTangent_hyperplane_iff s hv d ℓ (hℓ.trans hs), EuclideanSpace.norm_eq]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct, mul_comm,
    add_assoc]

/-- 2点を通る直線の方程式：A ≠ B のとき，座標平面の2点 A(x₁, y₁)，B(x₂, y₂) を通る直線は
(y₂ - y₁)(x - x₁) - (x₂ - x₁)(y - y₁) = 0。 -/
theorem coe_affineSpan_pair_eq {A B : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) :
    (line[ℝ, A, B] : Set (EuclideanSpace ℝ (Fin 2))) =
      {X | (B 1 - A 1) * (X 0 - A 0) - (B 0 - A 0) * (X 1 - A 1) = 0} := by
  have hAB' : B 0 - A 0 ≠ 0 ∨ B 1 - A 1 ≠ 0 := by
    by_contra! h
    refine hAB ?_
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp h.1).symm
    · exact (sub_eq_zero.mp h.2).symm
  ext X
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro h
    rcases hAB' with h0 | h1
    · refine ⟨(X 0 - A 0) / (B 0 - A 0), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring
      · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
        linear_combination h
    · refine ⟨(X 1 - A 1) / (B 1 - A 1), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
        linear_combination (-1 : ℝ) * h
      · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring

/-- 円と2点を通る直線が接する条件：A ≠ B のとき，座標平面の円 s と2点 A(x₁, y₁)，B(x₂, y₂) を
通る直線が接することと，中心 (x₀, y₀) と直線 AB の距離
|(y₂ - y₁)(x₀ - x₁) - (x₂ - x₁)(y₀ - y₁)|/√((x₂ - x₁)² + (y₂ - y₁)²) が半径に等しいことは同値。
円と直線が接する条件（`isTangent_line_iff`）で，直線を2点で与えた場合。 -/
theorem isTangent_affineSpan_pair_iff (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    {A B : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) :
    s.IsTangent line[ℝ, A, B] ↔
      |(B 1 - A 1) * (s.center 0 - A 0) - (B 0 - A 0) * (s.center 1 - A 1)| /
        √((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) = s.radius := by
  have hAB' : B 1 - A 1 ≠ 0 ∨ -(B 0 - A 0) ≠ 0 := by
    by_contra! h
    refine hAB ?_
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp (neg_eq_zero.mp h.2)).symm
    · exact (sub_eq_zero.mp h.1).symm
  have hℓ : (line[ℝ, A, B] : Set (EuclideanSpace ℝ (Fin 2))) =
      {X | (B 1 - A 1) * X 0 + -(B 0 - A 0) * X 1 +
        ((B 0 - A 0) * A 1 - (B 1 - A 1) * A 0) = 0} := by
    rw [coe_affineSpan_pair_eq hAB]
    ext X
    simp only [Set.mem_ofPred_eq]
    ring_nf
  rw [isTangent_line_iff s hAB' _ _ hℓ, neg_sq, add_comm ((B 1 - A 1) ^ 2)]
  ring_nf

end Tangent

end NyushiMath
