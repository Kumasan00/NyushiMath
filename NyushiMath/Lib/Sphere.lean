module

public import Mathlib

/-!
# 円・球の方程式

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 円の方程式：中心 (a, b)，半径 r の円は (x - a)² + (y - b)² = r²，円の周および内部は
  (x - a)² + (y - b)² ≤ r²。
- 球の方程式：中心 (a, b, c)，半径 r の球面は (x - a)² + (y - b)² + (z - c)² = r²，球面および
  その内部は (x - a)² + (y - b)² + (z - c)² ≤ r²。
- 円の内部・球の内部：(x - a)² + (y - b)² < r²，(x - a)² + (y - b)² + (z - c)² < r²。
- 円の中心と半径は図形から決まる：中心 c，半径 r の円（球面）と中心 c'，半径 r' の円（球面）が
  一致すれば c = c'，r = r'。
- 円の上半分・下半分：円 (x - a)² + (y - b)² = r² の y ≥ b の部分は y = b + √(r² - (x - a)²)，
  y ≤ b の部分は y = b - √(r² - (x - a)²) のグラフ。円の内部は |y - b| < √(r² - (x - a)²)。

円・球面は `Metric.sphere`，円の周および内部・球面およびその内部は `Metric.closedBall`，
円の内部・球の内部は `Metric.ball` で書く。
`ℝ × ℝ` の距離は max 距離なので，座標平面・座標空間は `EuclideanSpace ℝ (Fin 2)`・
`EuclideanSpace ℝ (Fin 3)` で書く。Mathlib には中心が原点の形（`EuclideanSpace.sphere_zero_eq`・
`EuclideanSpace.closedBall_zero_eq`）しかない。円の上半分・下半分は，座標の型によらないよう
実数 x，y の式で書く。
-/

@[expose] public section

namespace NyushiMath

/-- 円・球の方程式（一般形）：r ≥ 0 のとき，点 p が中心 c，半径 r の球面上にあることは，
座標の差の2乗の和が r² であることと同値。 -/
theorem mem_sphere_iff_sum {n : Type*} [Fintype n] {c p : EuclideanSpace ℝ n} {r : ℝ}
    (hr : 0 ≤ r) : p ∈ Metric.sphere c r ↔ ∑ i, (p i - c i) ^ 2 = r ^ 2 := by
  rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]

/-- 円の周および内部・球面およびその内部の方程式（一般形）：r ≥ 0 のとき，点 p が中心 c，
半径 r の閉球に属することは，座標の差の2乗の和が r² 以下であることと同値。 -/
theorem mem_closedBall_iff_sum {n : Type*} [Fintype n] {c p : EuclideanSpace ℝ n} {r : ℝ}
    (hr : 0 ≤ r) : p ∈ Metric.closedBall c r ↔ ∑ i, (p i - c i) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]

/-- 円の方程式：r ≥ 0 のとき，点 (x, y) が中心 (a, b)，半径 r の円上にあることは
(x - a)² + (y - b)² = r² と同値。`mem_sphere_iff_sum` で平面の場合。 -/
theorem mem_sphere_iff_fin_two {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = r ^ 2 := by
  rw [mem_sphere_iff_sum hr, Fin.sum_univ_two]

/-- 球の方程式：r ≥ 0 のとき，点 (x, y, z) が中心 (a, b, c)，半径 r の球面上にあることは
(x - a)² + (y - b)² + (z - c)² = r² と同値。`mem_sphere_iff_sum` で空間の場合。 -/
theorem mem_sphere_iff_fin_three {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 + (p 2 - c 2) ^ 2 = r ^ 2 := by
  rw [mem_sphere_iff_sum hr, Fin.sum_univ_three]

/-- 原点を中心とする円の方程式：r ≥ 0 のとき，点 (x, y) が原点を中心とする半径 r の円上に
あることは x² + y² = r² と同値。`mem_sphere_iff_fin_two` で中心が原点の場合。 -/
theorem mem_sphere_zero_iff_fin_two {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere 0 r ↔ p 0 ^ 2 + p 1 ^ 2 = r ^ 2 := by
  rw [mem_sphere_iff_fin_two hr]
  simp only [PiLp.zero_apply, sub_zero]

/-- 原点を中心とする球の方程式：r ≥ 0 のとき，点 (x, y, z) が原点を中心とする半径 r の球面上に
あることは x² + y² + z² = r² と同値。`mem_sphere_iff_fin_three` で中心が原点の場合。 -/
theorem mem_sphere_zero_iff_fin_three {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere 0 r ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = r ^ 2 := by
  rw [mem_sphere_iff_fin_three hr]
  simp only [PiLp.zero_apply, sub_zero]

/-- 円の周および内部：r ≥ 0 のとき，点 (x, y) が中心 (a, b)，半径 r の円の周および内部に
あることは (x - a)² + (y - b)² ≤ r² と同値。`mem_closedBall_iff_sum` で平面の場合。 -/
theorem mem_closedBall_iff_fin_two {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.closedBall c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall_iff_sum hr, Fin.sum_univ_two]

/-- 球面およびその内部：r ≥ 0 のとき，点 (x, y, z) が中心 (a, b, c)，半径 r の球面およびその
内部にあることは (x - a)² + (y - b)² + (z - c)² ≤ r² と同値。`mem_closedBall_iff_sum` で空間の
場合。 -/
theorem mem_closedBall_iff_fin_three {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.closedBall c r ↔
      (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 + (p 2 - c 2) ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall_iff_sum hr, Fin.sum_univ_three]

/-- 円の内部・球の内部の方程式（一般形）：r ≥ 0 のとき，点 p が中心 c，半径 r の開球に属する
ことは，座標の差の2乗の和が r² より小さいことと同値。 -/
theorem mem_ball_iff_sum {n : Type*} [Fintype n] {c p : EuclideanSpace ℝ n} {r : ℝ}
    (hr : 0 ≤ r) : p ∈ Metric.ball c r ↔ ∑ i, (p i - c i) ^ 2 < r ^ 2 := by
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]

/-- 円の内部：r ≥ 0 のとき，点 (x, y) が中心 (a, b)，半径 r の円の内部にあることは
(x - a)² + (y - b)² < r² と同値。`mem_ball_iff_sum` で平面の場合。 -/
theorem mem_ball_iff_fin_two {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.ball c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 < r ^ 2 := by
  rw [mem_ball_iff_sum hr, Fin.sum_univ_two]

/-- 球の内部：r ≥ 0 のとき，点 (x, y, z) が中心 (a, b, c)，半径 r の球の内部にあることは
(x - a)² + (y - b)² + (z - c)² < r² と同値。`mem_ball_iff_sum` で空間の場合。 -/
theorem mem_ball_iff_fin_three {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.ball c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 + (p 2 - c 2) ^ 2 < r ^ 2 := by
  rw [mem_ball_iff_sum hr, Fin.sum_univ_three]

/-! ### 円の中心と半径 -/

/-- 円（球面）の中心と半径は図形から決まる：0 でないベクトルのある内積空間で，r ≥ 0 のとき，
中心 c，半径 r の球面と中心 c'，半径 r' の球面が一致する ⟺ c = c' かつ r = r'。
（円の方程式から中心と半径を読みとるときに使う。） -/
theorem sphere_eq_sphere_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {c c' : E} {r r' : ℝ} (hr : 0 ≤ r) :
    Metric.sphere c r = Metric.sphere c' r' ↔ c = c' ∧ r = r' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  -- 半径：球面は空でないので r' ≥ 0 で，直径 2r = 2r' を比べる。
  have hr' : 0 ≤ r' := NormedSpace.sphere_nonempty.1 (h ▸ NormedSpace.sphere_nonempty.2 hr)
  have hrr : r = r' := by
    have := congrArg Metric.diam h
    rw [Metric.diam_sphere_eq c hr, Metric.diam_sphere_eq c' hr'] at this
    linarith
  subst hrr
  refine ⟨?_, rfl⟩
  -- 中心：c ≠ c' なら，c から c' と反対向きに r 進んだ点は c' からの距離が r + |cc'| > r。
  by_contra hcc
  have hw : 0 < ‖c - c'‖ := norm_pos_iff.2 (sub_ne_zero.2 hcc)
  have hp : c + (r / ‖c - c'‖) • (c - c') ∈ Metric.sphere c r := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hw.ne']
  rw [h, mem_sphere_iff_norm, show c + (r / ‖c - c'‖) • (c - c') - c' =
      (1 + r / ‖c - c'‖) • (c - c') by module, norm_smul, Real.norm_of_nonneg (by positivity),
    add_mul, one_mul, div_mul_cancel₀ _ hw.ne'] at hp
  linarith

/-! ### 円の上半分・下半分 -/

/-- 円の上半分：円 (x - a)² + (y - b)² = r² の y ≥ b の部分は，(x - a)² ≤ r² の範囲の
グラフ y = b + √(r² - (x - a)²)。 -/
theorem circle_upper_iff {a b r x y : ℝ} :
    (x - a) ^ 2 + (y - b) ^ 2 = r ^ 2 ∧ b ≤ y ↔
      (x - a) ^ 2 ≤ r ^ 2 ∧ y = b + √(r ^ 2 - (x - a) ^ 2) := by
  constructor
  · rintro ⟨h, hy⟩
    refine ⟨by nlinarith, ?_⟩
    rw [show r ^ 2 - (x - a) ^ 2 = (y - b) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
    ring
  · rintro ⟨hx, rfl⟩
    refine ⟨?_, by linarith [Real.sqrt_nonneg (r ^ 2 - (x - a) ^ 2)]⟩
    rw [add_sub_cancel_left, Real.sq_sqrt (by linarith)]
    ring

/-- 円の下半分：円 (x - a)² + (y - b)² = r² の y ≤ b の部分は，(x - a)² ≤ r² の範囲の
グラフ y = b - √(r² - (x - a)²)。`circle_upper_iff` で上下を入れ替えたもの。 -/
theorem circle_lower_iff {a b r x y : ℝ} :
    (x - a) ^ 2 + (y - b) ^ 2 = r ^ 2 ∧ y ≤ b ↔
      (x - a) ^ 2 ≤ r ^ 2 ∧ y = b - √(r ^ 2 - (x - a) ^ 2) := by
  -- y を 2b - y に替えると上半分になる。
  have h := circle_upper_iff (a := a) (b := b) (r := r) (x := x) (y := 2 * b - y)
  rw [show 2 * b - y - b = -(y - b) by ring, neg_sq] at h
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨hx, hy⟩ := h.1 ⟨h₁, by linarith⟩
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨h₁, h₂⟩ := h.2 ⟨hx, by linarith⟩
    exact ⟨h₁, by linarith⟩

/-- 円の方程式とグラフ：点 (x, y) が円 (x - a)² + (y - b)² = r² 上にある ⟺ (x - a)² ≤ r² で，
y = b + √(r² - (x - a)²)（上半分）または y = b - √(r² - (x - a)²)（下半分）。
`circle_upper_iff`・`circle_lower_iff` をまとめたもの。 -/
theorem circle_iff {a b r x y : ℝ} :
    (x - a) ^ 2 + (y - b) ^ 2 = r ^ 2 ↔
      (x - a) ^ 2 ≤ r ^ 2 ∧
        (y = b + √(r ^ 2 - (x - a) ^ 2) ∨ y = b - √(r ^ 2 - (x - a) ^ 2)) := by
  constructor
  · intro h
    rcases le_total b y with hy | hy
    · obtain ⟨hx, h'⟩ := circle_upper_iff.1 ⟨h, hy⟩
      exact ⟨hx, Or.inl h'⟩
    · obtain ⟨hx, h'⟩ := circle_lower_iff.1 ⟨h, hy⟩
      exact ⟨hx, Or.inr h'⟩
  · rintro ⟨hx, h | h⟩
    · exact (circle_upper_iff.2 ⟨hx, h⟩).1
    · exact (circle_lower_iff.2 ⟨hx, h⟩).1

/-- 円の内部：点 (x, y) が円 (x - a)² + (y - b)² = r² の内部にある ⟺ (x - a)² < r² で，
y が下半分と上半分の間 |y - b| < √(r² - (x - a)²) にある。 -/
theorem disk_iff {a b r x y : ℝ} :
    (x - a) ^ 2 + (y - b) ^ 2 < r ^ 2 ↔
      (x - a) ^ 2 < r ^ 2 ∧ |y - b| < √(r ^ 2 - (x - a) ^ 2) := by
  constructor
  · intro h
    refine ⟨by nlinarith, ?_⟩
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    linarith
  · rintro ⟨hx, h⟩
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs] at h
    linarith

/-- 円の周および内部：点 (x, y) が円 (x - a)² + (y - b)² = r² の周および内部にある ⟺
(x - a)² ≤ r² で，y が下半分と上半分の間 |y - b| ≤ √(r² - (x - a)²) にある。 -/
theorem closedDisk_iff {a b r x y : ℝ} :
    (x - a) ^ 2 + (y - b) ^ 2 ≤ r ^ 2 ↔
      (x - a) ^ 2 ≤ r ^ 2 ∧ |y - b| ≤ √(r ^ 2 - (x - a) ^ 2) := by
  constructor
  · intro h
    refine ⟨by nlinarith, ?_⟩
    rw [Real.le_sqrt (abs_nonneg _) (by nlinarith), sq_abs]
    linarith
  · rintro ⟨hx, h⟩
    rw [Real.le_sqrt (abs_nonneg _) (by linarith), sq_abs] at h
    linarith

end NyushiMath
