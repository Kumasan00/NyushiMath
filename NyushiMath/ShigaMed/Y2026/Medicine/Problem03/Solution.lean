module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.MeanInequality

/-!
# 滋賀医科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2026.Medicine.Problem03

/-- xy 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C：xy = k²（x > 0）。 -/
def C (k : ℝ) : Set Plane := {X | X 0 * X 1 = k ^ 2 ∧ 0 < X 0}

/-- C 上の点で，点 (a, a) との距離が最小となるような点全体。 -/
def nearest (a k : ℝ) : Set Plane := {X ∈ C k | ∀ Y ∈ C k, dist X !₂[a, a] ≤ dist Y !₂[a, a]}

/-- 点 P の条件：C 上の点で，点 (a, a) との距離が最小となるような点のうち，x 座標が最大のもの。 -/
def IsP (a k : ℝ) (P : Plane) : Prop := P ∈ nearest a k ∧ ∀ X ∈ nearest a k, X 0 ≤ P 0

/-- C 上の点 (x, y) と点 (a, a) の距離の2乗は，X = x + y とおくと (X - a)² + a² - 2k²。 -/
theorem dist_sq_of_mem {a k : ℝ} {X : Plane} (hX : X ∈ C k) :
    dist X !₂[a, a] ^ 2 = (X 0 + X 1 - a) ^ 2 + a ^ 2 - 2 * k ^ 2 := by
  rw [NyushiMath.dist_sq_eq_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-2 : ℝ) * hX.1

/-- C 上の2点の (a, a) との距離の大小は，(X - a)²（X = x + y）の大小と同じ。 -/
theorem dist_le_dist_iff {a k : ℝ} {X Y : Plane} (hX : X ∈ C k) (hY : Y ∈ C k) :
    dist X !₂[a, a] ≤ dist Y !₂[a, a] ↔ (X 0 + X 1 - a) ^ 2 ≤ (Y 0 + Y 1 - a) ^ 2 := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_of_mem hX, dist_sq_of_mem hY]
  constructor <;> intro h <;> linarith

/-- C 上の点の y 座標は正。 -/
theorem snd_pos_of_mem {k : ℝ} (hk : 0 < k) {X : Plane} (hX : X ∈ C k) : 0 < X 1 :=
  pos_of_mul_pos_right (hX.1 ▸ pow_pos hk 2) hX.2.le

/-- 相加・相乗平均の関係より，C 上の点 (x, y) は x + y ≧ 2k を満たす。 -/
theorem two_mul_le_add_of_mem {k : ℝ} (hk : 0 < k) {X : Plane} (hX : X ∈ C k) :
    2 * k ≤ X 0 + X 1 :=
  two_mul_le_add_of_sq_le_mul hX.2.le (snd_pos_of_mem hk hX).le hX.1.ge

/-- 等号成立条件：C 上の点 (x, y) で x + y = 2k となるのは (k, k) だけ。 -/
theorem mem_and_add_eq_two_mul_iff {k : ℝ} (hk : 0 < k) {X : Plane} :
    X ∈ C k ∧ X 0 + X 1 = 2 * k ↔ X = !₂[k, k] := by
  constructor
  · rintro ⟨hX, h⟩
    have hxy : X 0 = X 1 := by
      rw [← NyushiMath.add_eq_two_mul_sqrt_mul_iff hX.2.le (snd_pos_of_mem hk hX).le, hX.1,
        Real.sqrt_sq hk.le, h]
    exact NyushiMath.eq_vec_iff_fin_two.2 ⟨by linarith, by linarith⟩
  · rintro rfl
    exact ⟨⟨by simp [sq], by simpa using hk⟩, by simp [two_mul]⟩

/-- a/2 ≦ k のとき，X ≧ 2k ≧ a より距離は X = 2k のとき最小で，最小となる点は (k, k) だけ。 -/
theorem mem_nearest_iff_of_half_le {a k : ℝ} (hk₀ : 0 < k) (hk : a / 2 ≤ k) {X : Plane} :
    X ∈ nearest a k ↔ X = !₂[k, k] := by
  obtain ⟨hQ, hQs⟩ := (mem_and_add_eq_two_mul_iff hk₀).2 (rfl : (!₂[k, k] : Plane) = _)
  constructor
  · rintro ⟨hX, hmin⟩
    refine (mem_and_add_eq_two_mul_iff hk₀).1 ⟨hX, ?_⟩
    have h := (dist_le_dist_iff hX hQ).1 (hmin _ hQ)
    have hge := two_mul_le_add_of_mem hk₀ hX
    rw [hQs, sq_le_sq₀ (by linarith) (by linarith)] at h
    linarith
  · rintro rfl
    refine ⟨hQ, fun Y hY ↦ (dist_le_dist_iff hQ hY).2 ?_⟩
    have hge := two_mul_le_add_of_mem hk₀ hY
    rw [hQs]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- (1) a/2 ≦ k < a のとき，P はただ1つ存在し，その座標は (k, k)。 -/
theorem part1 {a k : ℝ} (_ha : 0 < a) (hk : a / 2 ≤ k) (hka : k < a) (P : Plane) :
    IsP a k P ↔ P = !₂[k, k] := by
  have hk₀ : 0 < k := by linarith
  simp only [IsP, mem_nearest_iff_of_half_le hk₀ hk]
  constructor
  · exact fun h ↦ h.1
  · rintro rfl
    exact ⟨rfl, fun X hX ↦ hX ▸ le_rfl⟩

/-- 0 < k < a/2 のとき，根号の中 a² - 4k² は正。 -/
theorem discrim_pos {a k : ℝ} (hk : 0 < k) (hka : k < a / 2) : 0 < a ^ 2 - 4 * k ^ 2 := by
  nlinarith

/-- (2) の答えの点は C 上にあり，x + y = a を満たす。 -/
theorem answer_mem {a k : ℝ} (hk : 0 < k) (hka : k < a / 2) :
    (!₂[(a + √(a ^ 2 - 4 * k ^ 2)) / 2, (a - √(a ^ 2 - 4 * k ^ 2)) / 2] : Plane) ∈ C k := by
  have hs := Real.sq_sqrt (discrim_pos hk hka).le
  refine ⟨?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-1 / 4 : ℝ) * hs
  · simp only [Matrix.cons_val_zero]
    linarith [Real.sqrt_nonneg (a ^ 2 - 4 * k ^ 2)]

/-- 0 < k < a/2 のとき，X = a となる C 上の点があるので，距離が最小となるのは x + y = a のとき。 -/
theorem mem_nearest_iff_of_lt_half {a k : ℝ} (hk : 0 < k) (hka : k < a / 2) {X : Plane} :
    X ∈ nearest a k ↔ X ∈ C k ∧ X 0 + X 1 = a := by
  constructor
  · rintro ⟨hX, hmin⟩
    have hQ := answer_mem hk hka
    have h := (dist_le_dist_iff hX hQ).1 (hmin _ hQ)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← add_div, add_add_sub_cancel, add_self_div_two, sub_self, zero_pow two_ne_zero] at h
    exact ⟨hX, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h.antisymm (sq_nonneg _)))⟩
  · rintro ⟨hX, h⟩
    refine ⟨hX, fun Y hY ↦ (dist_le_dist_iff hX hY).2 ?_⟩
    rw [h, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- C 上の点が x + y = a を満たすとき，x は x² - ax + k² = 0 の解なので x ≦ (a + √(a² - 4k²))/2。 -/
theorem fst_le_of_add_eq {a k : ℝ} {X : Plane} (hX : X ∈ C k) (h : X 0 + X 1 = a) :
    X 0 ≤ (a + √(a ^ 2 - 4 * k ^ 2)) / 2 := by
  have : 2 * X 0 - a ≤ √(a ^ 2 - 4 * k ^ 2) := by
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    linear_combination (4 * X 0) * h - 4 * hX.1
  linarith

/-- (2) 0 < k < a/2 のとき，P はただ1つ存在し，その座標は
((a + √(a² - 4k²))/2, (a - √(a² - 4k²))/2)。 -/
theorem part2 {a k : ℝ} (_ha : 0 < a) (hk : 0 < k) (hka : k < a / 2) (P : Plane) :
    IsP a k P ↔ P = !₂[(a + √(a ^ 2 - 4 * k ^ 2)) / 2, (a - √(a ^ 2 - 4 * k ^ 2)) / 2] := by
  have hQ : (!₂[(a + √(a ^ 2 - 4 * k ^ 2)) / 2, (a - √(a ^ 2 - 4 * k ^ 2)) / 2] : Plane) ∈
      nearest a k :=
    (mem_nearest_iff_of_lt_half hk hka).2 ⟨answer_mem hk hka, by simp; ring⟩
  constructor
  · rintro ⟨hP, hmax⟩
    obtain ⟨hPC, hPs⟩ := (mem_nearest_iff_of_lt_half hk hka).1 hP
    have hx := (fst_le_of_add_eq hPC hPs).antisymm (by simpa using hmax _ hQ)
    exact NyushiMath.eq_vec_iff_fin_two.2 ⟨hx, by linarith⟩
  · rintro rfl
    refine ⟨hQ, fun X hX ↦ ?_⟩
    obtain ⟨hXC, hXs⟩ := (mem_nearest_iff_of_lt_half hk hka).1 hX
    simpa using fst_le_of_add_eq hXC hXs

/-- (3) の対象：k が 0 < k < a の範囲を動くときの P の軌跡。 -/
def locus (a : ℝ) : Set Plane := {P | ∃ k, 0 < k ∧ k < a ∧ IsP a k P}

/-- 0 < k < a/2 のとき，(2) の点は直線 x + y = a の a/2 < x < a の部分全体を動く。 -/
theorem exists_lt_half_iff {a : ℝ} (P : Plane) :
    (∃ k, 0 < k ∧ k < a / 2 ∧
      P = !₂[(a + √(a ^ 2 - 4 * k ^ 2)) / 2, (a - √(a ^ 2 - 4 * k ^ 2)) / 2]) ↔
      P 0 + P 1 = a ∧ a / 2 < P 0 ∧ P 0 < a := by
  constructor
  · rintro ⟨k, hk, hka, hP⟩
    obtain ⟨h0, h1⟩ := NyushiMath.eq_vec_iff_fin_two.1 hP
    have hpos := Real.sqrt_pos.2 (discrim_pos hk hka)
    have hlt : √(a ^ 2 - 4 * k ^ 2) < a := by
      rw [Real.sqrt_lt' (by linarith)]
      linarith [pow_pos hk 2]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hs, hl, hr⟩
    -- k² = xy となる k をとると，a² - 4k² = (x - y)²。
    have hxy : 0 < P 0 * P 1 := mul_pos (by linarith) (by linarith)
    have hk2 : √(P 0 * P 1) ^ 2 = P 0 * P 1 := Real.sq_sqrt hxy.le
    refine ⟨√(P 0 * P 1), Real.sqrt_pos.2 hxy, ?_, ?_⟩
    · rw [Real.sqrt_lt' (by linarith)]
      nlinarith [sq_pos_of_pos (show 0 < P 0 - P 1 by linarith)]
    · have hsq : a ^ 2 - 4 * √(P 0 * P 1) ^ 2 = (P 0 - P 1) ^ 2 := by
        rw [hk2, ← hs]
        ring
      rw [hsq, Real.sqrt_sq (by linarith)]
      exact NyushiMath.eq_vec_iff_fin_two.2 ⟨by linarith, by linarith⟩

/-- P の軌跡は，x + y = a（a/2 < x < a）と y = x（a/2 ≦ x < a）を合わせたもの。 -/
theorem mem_locus_iff {a : ℝ} (ha : 0 < a) (P : Plane) :
    P ∈ locus a ↔
      (P 0 + P 1 = a ∧ a / 2 < P 0 ∧ P 0 < a) ∨ (P 1 = P 0 ∧ a / 2 ≤ P 0 ∧ P 0 < a) := by
  rw [← exists_lt_half_iff]
  constructor
  · rintro ⟨k, hk, hka, hP⟩
    rcases lt_or_ge k (a / 2) with h | h
    · exact Or.inl ⟨k, hk, h, (part2 ha hk h P).1 hP⟩
    · obtain ⟨h0, h1⟩ := NyushiMath.eq_vec_iff_fin_two.1 ((part1 ha h hka P).1 hP)
      exact Or.inr ⟨h1.trans h0.symm, h0 ▸ h, h0 ▸ hka⟩
  · rintro (⟨k, hk, h, hP⟩ | ⟨h1, hl, hr⟩)
    · exact ⟨k, hk, by linarith, (part2 ha hk h P).2 hP⟩
    · exact ⟨P 0, by linarith, hr,
        (part1 ha hl hr P).2 (NyushiMath.eq_vec_iff_fin_two.2 ⟨rfl, h1⟩)⟩

/-- 点 (a/2, a/2) と点 (a, b) を結ぶ線分は，2点を通る直線の a/2 ≦ x ≦ a の部分。 -/
theorem mem_segment_iff {a b : ℝ} (ha : 0 < a) (P : Plane) :
    P ∈ segment ℝ (!₂[a / 2, a / 2] : Plane) !₂[a, b] ↔
      a * (P 1 - a / 2) = (2 * b - a) * (P 0 - a / 2) ∧ a / 2 ≤ P 0 ∧ P 0 ≤ a := by
  rw [segment_eq_image]
  simp only [Set.mem_image, NyushiMath.vec_smul_fin_two, NyushiMath.vec_add_fin_two]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h, hl, hr⟩
    refine ⟨(2 * P 0 - a) / a, ⟨div_nonneg (by linarith) ha.le, ?_⟩, ?_⟩
    · rw [div_le_one ha]
      linarith
    · refine (NyushiMath.eq_vec_iff_fin_two.2 ⟨?_, ?_⟩).symm
      · field_simp
        ring
      · field_simp
        linear_combination 2 * h

/-- (3) P の軌跡は，点 (a/2, a/2) と点 (a, 0) を結ぶ線分と，点 (a/2, a/2) と点 (a, a) を結ぶ線分を
合わせたものから，2点 (a, 0)，(a, a) を除いたもの（点 (a/2, a/2) は含む）。 -/
theorem part3 {a : ℝ} (ha : 0 < a) :
    locus a = (segment ℝ !₂[a / 2, a / 2] !₂[a, 0] ∪ segment ℝ !₂[a / 2, a / 2] !₂[a, a]) \
      {!₂[a, 0], !₂[a, a]} := by
  ext P
  rw [mem_locus_iff ha, Set.mem_sdiff, Set.mem_union, mem_segment_iff ha, mem_segment_iff ha,
    Set.mem_insert_iff, Set.mem_singleton_iff, NyushiMath.eq_vec_iff_fin_two,
    NyushiMath.eq_vec_iff_fin_two]
  constructor
  · rintro (⟨hs, hl, hr⟩ | ⟨h, hl, hr⟩)
    · exact ⟨Or.inl ⟨by linear_combination a * hs, hl.le, hr.le⟩, by
        rintro (⟨h0, -⟩ | ⟨h0, -⟩) <;> exact hr.ne h0⟩
    · exact ⟨Or.inr ⟨by linear_combination a * h, hl, hr.le⟩, by
        rintro (⟨h0, -⟩ | ⟨h0, -⟩) <;> exact hr.ne h0⟩
  · rintro ⟨⟨h, hl, hr⟩ | ⟨h, hl, hr⟩, hne⟩
    · have hs : P 0 + P 1 = a := mul_left_cancel₀ ha.ne' (by linear_combination h)
      have hr' : P 0 < a := hr.lt_of_ne fun h0 ↦ hne (Or.inl ⟨h0, by linarith⟩)
      -- 端点 (a/2, a/2) は線分 y = x のほうに含まれる。
      rcases hl.eq_or_lt with hl' | hl'
      · exact Or.inr ⟨by linarith, hl, hr'⟩
      · exact Or.inl ⟨hs, hl', hr'⟩
    · have hs : P 1 = P 0 := mul_left_cancel₀ ha.ne' (by linear_combination h)
      exact Or.inr ⟨hs, hl, hr.lt_of_ne fun h0 ↦ hne (Or.inr ⟨h0, by linarith⟩)⟩

namespace Alt.Derivative

open Set

/-- C 上の点 (q, k²/q) と点 (a, a) の距離の2乗 f(q)。 -/
noncomputable def f (a k q : ℝ) : ℝ := (q - a) ^ 2 + (k ^ 2 / q - a) ^ 2

/-- C 上の点 X と点 (a, a) の距離の2乗は，X の x 座標を q とすると f(q)。 -/
theorem dist_sq_eq_f {a k : ℝ} {X : Plane} (hX : X ∈ C k) :
    dist X !₂[a, a] ^ 2 = f a k (X 0) := by
  have h1 : X 1 = k ^ 2 / X 0 := by
    rw [eq_div_iff hX.2.ne', mul_comm]
    exact hX.1
  rw [NyushiMath.dist_sq_eq_fin_two, f, ← h1]
  simp

/-- 距離が最小となる点の条件を f で表す：X が C 上にあり，q > 0 で f(q) は X の x 座標のとき最小。 -/
theorem mem_nearest_iff {a k : ℝ} {X : Plane} :
    X ∈ nearest a k ↔ X ∈ C k ∧ ∀ q, 0 < q → f a k (X 0) ≤ f a k q := by
  refine and_congr_right fun hX ↦ ⟨fun h q hq ↦ ?_, fun h Y hY ↦ ?_⟩
  · have hY : (!₂[q, k ^ 2 / q] : Plane) ∈ C k :=
      ⟨by simpa using mul_div_cancel₀ (k ^ 2) hq.ne', by simpa using hq⟩
    have := pow_le_pow_left₀ dist_nonneg (h _ hY) 2
    rw [dist_sq_eq_f hX, dist_sq_eq_f hY] at this
    simpa using this
  · rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_f hX, dist_sq_eq_f hY]
    exact h _ hY.2

/-- q > 0 のとき f'(q) = (2/q³)(q + k)(q - k)(q² - aq + k²)。 -/
theorem hasDerivAt_f (a k : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (f a k) (2 / q ^ 3 * (q + k) * (q - k) * (q ^ 2 - a * q + k ^ 2)) q := by
  have h0 : HasDerivAt (fun x ↦ k ^ 2 / x) (-k ^ 2 / q ^ 2) q := by
    simpa using (hasDerivAt_const q (k ^ 2)).fun_div (hasDerivAt_id' q) hq.ne'
  have h1 := ((hasDerivAt_id' q).sub_const a).fun_pow 2
  refine (h1.fun_add ((h0.sub_const a).fun_pow 2)).congr_deriv ?_
  rw [Nat.add_one_sub_one, pow_one, pow_one]
  field_simp
  ring

/-- f は q > 0 で連続。 -/
theorem continuousOn_f (a k : ℝ) {D : Set ℝ} (hD : D ⊆ Ioi 0) : ContinuousOn (f a k) D :=
  fun _ hq ↦ (hasDerivAt_f a k (hD hq)).continuousAt.continuousWithinAt

/-- q > 0 の区間で (q - k)(q² - aq + k²) > 0 なら，f はそこで狭義単調増加（端点は除いてよい）。 -/
theorem strictMonoOn_f {a k : ℝ} (hk : 0 < k) {D : Set ℝ} (hD : D ⊆ Ioi 0) (hc : Convex ℝ D)
    (h : ∀ q ∈ interior D, 0 < (q - k) * (q ^ 2 - a * q + k ^ 2)) :
    StrictMonoOn (f a k) D := by
  refine strictMonoOn_of_deriv_pos hc (continuousOn_f a k hD) fun q hq ↦ ?_
  have hq0 : 0 < q := hD (interior_subset hq)
  rw [(hasDerivAt_f a k hq0).deriv, mul_assoc]
  exact mul_pos (by positivity) (h q hq)

/-- q > 0 の区間で (q - k)(q² - aq + k²) < 0 なら，f はそこで狭義単調減少（端点は除いてよい）。 -/
theorem strictAntiOn_f {a k : ℝ} (hk : 0 < k) {D : Set ℝ} (hD : D ⊆ Ioi 0) (hc : Convex ℝ D)
    (h : ∀ q ∈ interior D, (q - k) * (q ^ 2 - a * q + k ^ 2) < 0) :
    StrictAntiOn (f a k) D := by
  refine strictAntiOn_of_deriv_neg hc (continuousOn_f a k hD) fun q hq ↦ ?_
  have hq0 : 0 < q := hD (interior_subset hq)
  rw [(hasDerivAt_f a k hq0).deriv, mul_assoc]
  exact mul_neg_of_pos_of_neg (by positivity) (h q hq)

/-- x 座標が最大の最小点の決定：C 上の点 Q の x 座標 v で f が最小となり，q > v では f(q) > f(v)
なら，P = Q。 -/
theorem isP_iff_of_isMin {a k : ℝ} {Q : Plane} (hQ : Q ∈ C k)
    (hmin : ∀ q, 0 < q → f a k (Q 0) ≤ f a k q) (hlt : ∀ q, Q 0 < q → f a k (Q 0) < f a k q)
    (P : Plane) : IsP a k P ↔ P = Q := by
  have hQ' : Q ∈ nearest a k := mem_nearest_iff.2 ⟨hQ, hmin⟩
  have hle : ∀ X ∈ nearest a k, X 0 ≤ Q 0 := fun X hX ↦
    not_lt.1 fun h ↦ (hlt _ h).not_ge ((mem_nearest_iff.1 hX).2 _ hQ.2)
  constructor
  · rintro ⟨hP, hmax⟩
    have h0 : P 0 = Q 0 := (hle P hP).antisymm (hmax Q hQ')
    have h1 : P 1 = Q 1 := by
      refine mul_left_cancel₀ hQ.2.ne' ?_
      rw [hQ.1, ← h0, hP.1.1]
    ext i
    fin_cases i
    exacts [h0, h1]
  · rintro rfl
    exact ⟨hQ', hle⟩

/-- (1) 別解（微分）：a/2 ≦ k < a のとき，P はただ1つ存在し，その座標は (k, k)。 -/
theorem part1 {a k : ℝ} (_ha : 0 < a) (hk : a / 2 ≤ k) (hka : k < a) (P : Plane) :
    IsP a k P ↔ P = !₂[k, k] := by
  have hk₀ : 0 < k := by linarith
  -- q² - aq + k² = (q - k)² + (2k - a)q は，q > 0，q ≠ k で正。
  have hg : ∀ q, 0 < q → q ≠ k → 0 < q ^ 2 - a * q + k ^ 2 := fun q hq hqk ↦ by
    have h1 := sq_pos_of_ne_zero (sub_ne_zero.2 hqk)
    have h2 : 0 ≤ (2 * k - a) * q := mul_nonneg (by linarith) hq.le
    linarith
  have hanti : StrictAntiOn (f a k) (Ioi 0 ∩ Iic k) := by
    refine strictAntiOn_f hk₀ inter_subset_left ((convex_Ioi 0).inter (convex_Iic k)) ?_
    rw [Ioi_inter_Iic, interior_Ioc]
    exact fun q hq ↦ mul_neg_of_neg_of_pos (sub_neg.2 hq.2) (hg q hq.1 hq.2.ne)
  have hmono : StrictMonoOn (f a k) (Ioi 0 ∩ Ici k) := by
    refine strictMonoOn_f hk₀ inter_subset_left ((convex_Ioi 0).inter (convex_Ici k)) ?_
    rw [inter_eq_right.2 (Ici_subset_Ioi.2 hk₀), interior_Ici]
    exact fun q hq ↦ mul_pos (sub_pos.2 hq) (hg q (hk₀.trans hq) (ne_of_gt hq))
  have hlt : ∀ q, 0 < q → q ≠ k → f a k k < f a k q := fun q hq hqk ↦
    NyushiMath.lt_of_strictAntiOn_of_strictMonoOn hanti hmono hk₀ hq hqk
  refine isP_iff_of_isMin ((mem_and_add_eq_two_mul_iff hk₀).2 rfl).1 (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) P
  · rcases eq_or_ne q k with rfl | hqk
    · simp
    · simpa using (hlt q hq hqk).le
  · have hq' : k < q := by simpa using hq
    simpa using hlt q (hk₀.trans hq') hq'.ne'

/-- 0 < u < k < v，uv = k²，u + v = a のとき，f は q > 0 で q = u, v のとき最小で，q > v では
f(q) > f(v)（増減は u まで減少，k まで増加，v まで減少，その後増加で，f(u) = f(v)）。 -/
theorem f_min_of_lt_half {a k u v : ℝ} (hu : 0 < u) (huk : u < k) (hkv : k < v)
    (hmul : u * v = k ^ 2) (hadd : u + v = a) :
    (∀ q, 0 < q → f a k v ≤ f a k q) ∧ ∀ q, v < q → f a k v < f a k q := by
  have hk : 0 < k := hu.trans huk
  have hv : 0 < v := hk.trans hkv
  have hg : ∀ q, q ^ 2 - a * q + k ^ 2 = (q - u) * (q - v) := fun q ↦ by
    rw [← hmul, ← hadd]
    ring
  have h1 : StrictAntiOn (f a k) (Ioc 0 u) := by
    refine strictAntiOn_f hk (fun q hq ↦ hq.1) (convex_Ioc 0 u) fun q hq ↦ ?_
    rw [interior_Ioc] at hq
    rw [hg]
    exact mul_neg_of_neg_of_pos (by linarith [hq.2])
      (mul_pos_of_neg_of_neg (by linarith [hq.2]) (by linarith [hq.2]))
  have h2 : StrictMonoOn (f a k) (Icc u k) := by
    refine strictMonoOn_f hk (fun q hq ↦ hu.trans_le hq.1) (convex_Icc u k) fun q hq ↦ ?_
    rw [interior_Icc] at hq
    rw [hg]
    exact mul_pos_of_neg_of_neg (by linarith [hq.2])
      (mul_neg_of_pos_of_neg (by linarith [hq.1]) (by linarith [hq.2]))
  have h3 : StrictAntiOn (f a k) (Icc k v) := by
    refine strictAntiOn_f hk (fun q hq ↦ hk.trans_le hq.1) (convex_Icc k v) fun q hq ↦ ?_
    rw [interior_Icc] at hq
    rw [hg]
    exact mul_neg_of_pos_of_neg (by linarith [hq.1])
      (mul_neg_of_pos_of_neg (by linarith [hq.1]) (by linarith [hq.2]))
  have h4 : StrictMonoOn (f a k) (Ici v) := by
    refine strictMonoOn_f hk (fun q hq ↦ hv.trans_le hq) (convex_Ici v) fun q hq ↦ ?_
    rw [interior_Ici, mem_Ioi] at hq
    rw [hg]
    exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  -- k²/u = v，k²/v = u より f(u) = f(v)。
  have huv : f a k u = f a k v := by
    rw [f, f, show k ^ 2 / u = v by rw [← hmul, mul_div_cancel_left₀ _ hu.ne'],
      show k ^ 2 / v = u by rw [← hmul, mul_div_cancel_right₀ _ hv.ne']]
    ring
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ h4 self_mem_Ici hq.le hq⟩
  rcases le_total q u with h | h
  · exact huv ▸ h1.antitoneOn ⟨hq, h⟩ ⟨hu, le_rfl⟩ h
  rcases le_total q v with h' | h'
  · have := NyushiMath.min_le_of_monotoneOn_of_antitoneOn h2.monotoneOn h3.antitoneOn ⟨h, h'⟩
    rwa [huv, min_self] at this
  · exact h4.monotoneOn self_mem_Ici h' h'

/-- (2) 別解（微分）：0 < k < a/2 のとき，P はただ1つ存在し，その座標は
((a + √(a² - 4k²))/2, (a - √(a² - 4k²))/2)。 -/
theorem part2 {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (hka : k < a / 2) (P : Plane) :
    IsP a k P ↔ P = !₂[(a + √(a ^ 2 - 4 * k ^ 2)) / 2, (a - √(a ^ 2 - 4 * k ^ 2)) / 2] := by
  have hQ := answer_mem hk hka
  have hpos := Real.sqrt_pos.2 (discrim_pos hk hka)
  have hu := snd_pos_of_mem hk hQ
  have hmul := hQ.1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu hmul
  -- u < v，uv = k² より u < k < v。
  have huk : (a - √(a ^ 2 - 4 * k ^ 2)) / 2 < k := by nlinarith
  have hkv : k < (a + √(a ^ 2 - 4 * k ^ 2)) / 2 := by linarith
  obtain ⟨hmin, hlt⟩ := f_min_of_lt_half (a := a) hu huk hkv (by rw [mul_comm, hmul]) (by ring)
  exact isP_iff_of_isMin hQ (by simpa using hmin) (by simpa using hlt) P

end Alt.Derivative

end NyushiMath.ShigaMed.Y2026.Medicine.Problem03
