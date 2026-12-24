module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# 和歌山県立医科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2026/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2026.Medicine.Problem02

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 放物線 C：y = (x - 3)²。 -/
def C : Set Plane := {X | X 1 = (X 0 - 3) ^ 2}

/-- 直線 ℓ：y = -x 上の点 P(t, -t)。 -/
noncomputable def P (t : ℝ) : Plane := !₂[t, -t]

/-- 点 Q の条件：C 上の点で，P(t, -t) からの距離が最小となるもの。 -/
def IsQ (t : ℝ) (Q : Plane) : Prop := Q ∈ C ∧ ∀ X ∈ C, dist (P t) Q ≤ dist (P t) X

/-- C 上の点 X(s, (s - 3)²) について，PX² = (s - t)² + ((s - 3)² + t)²。 -/
theorem dist_sq_of_mem_C (t : ℝ) {X : Plane} (hX : X ∈ C) :
    dist (P t) X ^ 2 = (X 0 - t) ^ 2 + ((X 0 - 3) ^ 2 + t) ^ 2 := by
  have h : X 1 = (X 0 - 3) ^ 2 := hX
  rw [NyushiMath.dist_sq_eq_fin_two, h]
  simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Q が P(t, -t) からの距離を最小にするとき，Q の x 座標 s は (s - t)² + ((s - 3)² + t)² を
最小にする。 -/
theorem IsQ.sq_le {t : ℝ} {Q : Plane} (h : IsQ t Q) (x : ℝ) :
    (Q 0 - t) ^ 2 + ((Q 0 - 3) ^ 2 + t) ^ 2 ≤ (x - t) ^ 2 + ((x - 3) ^ 2 + t) ^ 2 := by
  have hX : (!₂[x, (x - 3) ^ 2] : Plane) ∈ C := by simp [C]
  have := pow_le_pow_left₀ dist_nonneg (h.2 _ hX) 2
  rw [dist_sq_of_mem_C t h.1, dist_sq_of_mem_C t hX] at this
  simpa using this

/-- P からの距離が最小となる点 Q(s, (s - 3)²) では，直線 PQ は Q における C の法線である
（接線の方向ベクトル (1, 2(s - 3)) と PQ が垂直）。 -/
theorem IsQ.normal {t : ℝ} {Q : Plane} (h : IsQ t Q) :
    (Q 0 - t) + 2 * (Q 0 - 3) * ((Q 0 - 3) ^ 2 + t) = 0 := by
  have hd : HasDerivAt (fun x : ℝ ↦ (x - t) ^ 2 + ((x - 3) ^ 2 + t) ^ 2)
      (2 * ((Q 0 - t) + 2 * (Q 0 - 3) * ((Q 0 - 3) ^ 2 + t))) (Q 0) := by
    have h₁ := ((hasDerivAt_id (Q 0)).sub_const t).pow 2
    have h₂ := ((((hasDerivAt_id (Q 0)).sub_const 3).pow 2).add_const t).pow 2
    refine (h₁.add h₂).congr_deriv ?_
    simp only [id, Pi.pow_apply]
    ring
  have hmin : IsLocalMin (fun x : ℝ ↦ (x - t) ^ 2 + ((x - 3) ^ 2 + t) ^ 2) (Q 0) :=
    Filter.Eventually.of_forall h.sq_le
  linarith [hmin.hasDerivAt_eq_zero hd]

/-- C は閉集合なので，P(t, -t) からの距離が最小となる C 上の点が存在する。 -/
theorem exists_isQ (t : ℝ) : ∃ Q, IsQ t Q := by
  have hC : IsClosed C := isClosed_eq (by fun_prop) (by fun_prop)
  have hne : C.Nonempty := ⟨!₂[3, 0], by simp [C]⟩
  obtain ⟨Q, hQ, h⟩ := hC.exists_infDist_eq_dist hne (P t)
  exact ⟨Q, hQ, fun X hX ↦ h ▸ Metric.infDist_le_dist_of_mem hX⟩

/-- P からの距離が最小となる C 上の点の x 座標は1つに限る。2つの値 u + 3，v + 3 (u ≠ v) が
あれば，最小値が等しいことと法線の条件から v = -u，t = 3 となり，t = 3 では u = 0 しかない。 -/
theorem eq_of_isQ_of_isQ {t : ℝ} {Q R : Plane} (hQ : IsQ t Q) (hR : IsQ t R) : Q 0 = R 0 := by
  by_contra hne
  have hval := le_antisymm (hQ.sq_le (R 0)) (hR.sq_le (Q 0))
  have hu := hQ.normal
  have hv := hR.normal
  obtain ⟨u, hu'⟩ : ∃ u, Q 0 = u + 3 := ⟨Q 0 - 3, by ring⟩
  obtain ⟨v, hv'⟩ : ∃ v, R 0 = v + 3 := ⟨R 0 - 3, by ring⟩
  rw [hu', hv'] at hval hne
  rw [hu'] at hu
  rw [hv'] at hv
  have huv : u - v ≠ 0 := fun h ↦ hne (by linarith)
  have h₁ : (u + v) * (u ^ 2 + v ^ 2) + (2 * t + 1) * (u + v) + 2 * (3 - t) = 0 :=
    mul_left_cancel₀ huv (by linear_combination hval)
  have h₂ : (u + v) * (u - v) ^ 2 = 0 := by linear_combination hu + hv - h₁
  have h₃ : v = -u := by
    linarith [(mul_eq_zero.1 h₂).resolve_right (pow_ne_zero 2 huv)]
  subst h₃
  have ht : t = 3 := by linarith
  subst ht
  have h₄ : u * (2 * u ^ 2 + 7) = 0 := by linear_combination hu
  have h₅ : u = 0 := (mul_eq_zero.1 h₄).resolve_right (by positivity)
  exact huv (by linarith)

/-- どの t に対しても，点 Q がただ1つ存在する。 -/
theorem existsUnique_isQ (t : ℝ) : ∃! Q, IsQ t Q := by
  obtain ⟨Q, hQ⟩ := exists_isQ t
  refine ⟨Q, hQ, fun R hR ↦ ?_⟩
  have h := eq_of_isQ_of_isQ hR hQ
  ext i
  fin_cases i
  · exact h
  · change R 1 = Q 1
    rw [show R 1 = _ from hR.1, show Q 1 = _ from hQ.1, h]

/-- 点 Q の条件を満たす点が A に限られるなら，Q は存在するので，Q は A である。 -/
theorem setOf_isQ_eq {t : ℝ} {A : Plane} (h : ∀ Q, IsQ t Q → Q = A) : {Q | IsQ t Q} = {A} := by
  obtain ⟨Q, hQ⟩ := exists_isQ t
  exact Set.eq_singleton_iff_unique_mem.2 ⟨h Q hQ ▸ hQ, h⟩

/-- (1) t = 3 のとき，Q の座標は (3, 0)，線分 PQ の長さは 3 である。 -/
theorem part1 : {Q | IsQ 3 Q} = {!₂[3, 0]} ∧ dist (P 3) !₂[3, 0] = 3 := by
  refine ⟨setOf_isQ_eq fun Q hQ ↦ ?_, ?_⟩
  · have h : (Q 0 - 3) * (2 * (Q 0 - 3) ^ 2 + 7) = 0 := by linear_combination hQ.normal
    have h₀ : Q 0 = 3 := by
      linarith [(mul_eq_zero.1 h).resolve_right (by positivity)]
    exact NyushiMath.eq_vec_iff_fin_two.2 ⟨h₀, by rw [show Q 1 = _ from hQ.1, h₀]; norm_num⟩
  · rw [P, NyushiMath.vec_dist_fin_two, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num

/-- (2) t = -3 のとき，Q の座標は (1, 4)，線分 PQ の長さは √17 である。 -/
theorem part2 : {Q | IsQ (-3) Q} = {!₂[1, 4]} ∧ dist (P (-3)) !₂[1, 4] = √17 := by
  refine ⟨setOf_isQ_eq fun Q hQ ↦ ?_, ?_⟩
  · have h : (Q 0 - 1) * (2 * (Q 0 - 4) ^ 2 + 1) = 0 := by linear_combination hQ.normal
    have h₀ : Q 0 = 1 := by
      linarith [(mul_eq_zero.1 h).resolve_right (by positivity)]
    exact NyushiMath.eq_vec_iff_fin_two.2 ⟨h₀, by rw [show Q 1 = _ from hQ.1, h₀]; norm_num⟩
  · rw [P, NyushiMath.vec_dist_fin_two]
    norm_num

/-- (3) の対象：t を動かすとき，線分 PQ の長さが最小となる P，Q の組 (P, Q) 全体。 -/
def minimizers : Set (Plane × Plane) :=
  {(P₀, Q₀) | ∃ t, P₀ = P t ∧ IsQ t Q₀ ∧ ∀ s Q, IsQ s Q → dist (P t) Q₀ ≤ dist (P s) Q}

/-- ℓ 上の点 P(t, -t) と点 X(x, y) について，2PX² = (x + y)² + (x - y - 2t)²。第1項は X と
ℓ：x + y = 0 の距離 |x + y|/√2，第2項は P と X から ℓ に下ろした垂線の足とのずれを表す。 -/
theorem two_mul_dist_sq (t : ℝ) (X : Plane) :
    2 * dist (P t) X ^ 2 = (X 0 + X 1) ^ 2 + (X 0 - X 1 - 2 * t) ^ 2 := by
  rw [NyushiMath.dist_sq_eq_fin_two]
  simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- C 上の点 X(x, y) について，x + y = (x - 5/2)² + 11/4。 -/
theorem add_eq_of_mem_C {X : Plane} (hX : X ∈ C) : X 0 + X 1 = (X 0 - 5 / 2) ^ 2 + 11 / 4 := by
  rw [show X 1 = _ from hX]
  ring

/-- ℓ 上の点と C 上の点の距離は 11√2/8 以上である。 -/
theorem le_dist_of_mem_C (t : ℝ) {X : Plane} (hX : X ∈ C) : 11 * √2 / 8 ≤ dist (P t) X := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  have h₁ : 11 / 4 ≤ X 0 + X 1 := by linarith [add_eq_of_mem_C hX, sq_nonneg (X 0 - 5 / 2)]
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  have h₃ : (11 * √2 / 8) ^ 2 = 121 / 32 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith [two_mul_dist_sq t X, sq_nonneg (X 0 - X 1 - 2 * t)]

/-- ℓ 上の点 P(t, -t) と C 上の点 X の距離が 11√2/8 以下になるのは，X の x 座標が 5/2 で，P が
X から ℓ に下ろした垂線の足 (9/8, -9/8) のときに限る。 -/
theorem eq_of_dist_le {t : ℝ} {X : Plane} (hX : X ∈ C) (h : dist (P t) X ≤ 11 * √2 / 8) :
    X 0 = 5 / 2 ∧ t = 9 / 8 := by
  have h₁ := pow_le_pow_left₀ dist_nonneg h 2
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h₁
  have h₂ := two_mul_dist_sq t X
  have h₃ := add_eq_of_mem_C hX
  have h₄ : (X 0 - 5 / 2) ^ 2 = 0 := by
    rw [h₃] at h₂
    nlinarith [sq_nonneg (X 0 - 5 / 2), sq_nonneg (X 0 - X 1 - 2 * t),
      sq_nonneg ((X 0 - 5 / 2) ^ 2)]
  have h₅ : X 0 = 5 / 2 := by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h₄]
  have h₆ : X 1 = 1 / 4 := by linarith
  rw [h₅, h₆] at h₂
  have h₇ : (9 / 4 - 2 * t) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact ⟨h₅, by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h₇]⟩

/-- 点 (9/8, -9/8) と点 (5/2, 1/4) の距離は 11√2/8 である。 -/
theorem dist_answer : dist (!₂[9 / 8, -9 / 8] : Plane) !₂[5 / 2, 1 / 4] = 11 * √2 / 8 := by
  rw [NyushiMath.vec_dist_fin_two, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  linear_combination (-121 / 64) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- (3) 線分 PQ の長さが最小となるのは P(9/8, -9/8)，Q(5/2, 1/4) のときで，そのときの線分 PQ の長さは
11√2/8 である。 -/
theorem part3 :
    minimizers = {(!₂[9 / 8, -9 / 8], !₂[5 / 2, 1 / 4])} ∧
      dist (!₂[9 / 8, -9 / 8] : Plane) !₂[5 / 2, 1 / 4] = 11 * √2 / 8 := by
  refine ⟨?_, dist_answer⟩
  have hQ₀ : (!₂[5 / 2, 1 / 4] : Plane) ∈ C := by simp [C]; norm_num
  have hP₀ : (!₂[9 / 8, -9 / 8] : Plane) = P (9 / 8) := by rw [P, neg_div]
  have hd : dist (P (9 / 8)) !₂[5 / 2, 1 / 4] = 11 * √2 / 8 := by rw [← hP₀, dist_answer]
  ext ⟨P₀, Q₀⟩
  simp only [minimizers, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨t, rfl, hQ, hmin⟩
    obtain ⟨R, hR⟩ := exists_isQ (9 / 8)
    have hle : dist (P t) Q₀ ≤ 11 * √2 / 8 :=
      ((hmin _ R hR).trans (hR.2 _ hQ₀)).trans hd.le
    obtain ⟨h₀, ht⟩ := eq_of_dist_le hQ.1 hle
    refine ⟨by rw [ht, hP₀], NyushiMath.eq_vec_iff_fin_two.2 ⟨h₀, ?_⟩⟩
    rw [show Q₀ 1 = _ from hQ.1, h₀]
    norm_num
  · rintro ⟨rfl, rfl⟩
    exact ⟨9 / 8, hP₀, ⟨hQ₀, fun X hX ↦ hd.le.trans (le_dist_of_mem_C _ hX)⟩,
      fun s Q hQ ↦ hd.le.trans (le_dist_of_mem_C _ hQ.1)⟩

/-! ### 別解 -/

namespace Alt.SquaredDist

/-- C 上の点 A が，C 上のほかのどの点よりも P(t, -t) に近い（PA² < PX²）なら，Q は A である。 -/
theorem setOf_isQ_eq_of_lt {t : ℝ} {A : Plane} (hA : A ∈ C)
    (h : ∀ X ∈ C, X ≠ A → dist (P t) A ^ 2 < dist (P t) X ^ 2) : {Q | IsQ t Q} = {A} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hA, fun X hX ↦ ?_⟩, fun Q hQ ↦ ?_⟩
  · rcases eq_or_ne X A with rfl | hne
    · exact le_rfl
    · exact (lt_of_pow_lt_pow_left₀ 2 dist_nonneg (h X hX hne)).le
  · by_contra hne
    exact absurd (hQ.2 A hA) (not_le.2 (lt_of_pow_lt_pow_left₀ 2 dist_nonneg (h Q hQ.1 hne)))

/-- C 上の2点は，x 座標が等しければ一致する。 -/
theorem eq_of_mem_C {X A : Plane} (hX : X ∈ C) (hA : A ∈ C) (h : X 0 = A 0) : X = A := by
  ext i
  fin_cases i
  · exact h
  · change X 1 = A 1
    rw [show X 1 = _ from hX, show A 1 = _ from hA, h]

/-- (1) 別解（距離の2乗の平方完成）：t = 3 のとき，Q の座標は (3, 0)，線分 PQ の長さは 3 である。
C 上の点 S(s, (s - 3)²) について PS² - 9 = (s - 3)²((s - 3)² + 7)。 -/
theorem part1 : {Q | IsQ 3 Q} = {!₂[3, 0]} ∧ dist (P 3) !₂[3, 0] = 3 := by
  have hA : (!₂[3, 0] : Plane) ∈ C := by simp [C]
  have hd : dist (P 3) !₂[3, 0] ^ 2 = 3 ^ 2 := by
    rw [dist_sq_of_mem_C 3 hA]
    norm_num
  refine ⟨setOf_isQ_eq_of_lt hA fun X hX hne ↦ ?_,
    (pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero).1 hd⟩
  have h₀ : X 0 - 3 ≠ 0 := fun h ↦ hne (eq_of_mem_C hX hA (by simpa using sub_eq_zero.1 h))
  have hpos : 0 < (X 0 - 3) ^ 2 * ((X 0 - 3) ^ 2 + 7) := by positivity
  rw [hd, dist_sq_of_mem_C 3 hX]
  linarith only [hpos]

/-- (2) 別解（距離の2乗の平方完成）：t = -3 のとき，Q の座標は (1, 4)，線分 PQ の長さは √17 である。
C 上の点 S(s, (s - 3)²) について PS² - 17 = (s - 1)²((s - 5)² + 3)。 -/
theorem part2 : {Q | IsQ (-3) Q} = {!₂[1, 4]} ∧ dist (P (-3)) !₂[1, 4] = √17 := by
  have hA : (!₂[1, 4] : Plane) ∈ C := by simp [C]; norm_num
  have hd : dist (P (-3)) !₂[1, 4] ^ 2 = 17 := by
    rw [dist_sq_of_mem_C (-3) hA]
    norm_num
  refine ⟨setOf_isQ_eq_of_lt hA fun X hX hne ↦ ?_, by rw [← hd, Real.sqrt_sq dist_nonneg]⟩
  have h₀ : X 0 - 1 ≠ 0 := fun h ↦ hne (eq_of_mem_C hX hA (by simpa using sub_eq_zero.1 h))
  have hpos : 0 < (X 0 - 1) ^ 2 * ((X 0 - 5) ^ 2 + 3) := by positivity
  rw [hd, dist_sq_of_mem_C (-3) hX]
  linarith only [hpos]

end Alt.SquaredDist

namespace Alt.ParallelTangent

/-- ℓ 上の点と C 上の点の距離には最小値がある。C 上の点 (3, 0) と ℓ 上の点 (0, 0) の距離は 3 で，
距離が 3 以下になるのは，C 上の点の x 座標 s と t が 0 ≦ s ≦ 5，-3 ≦ t ≦ 8 を満たすときに限るので，
この範囲での最小値を考えればよい。 -/
theorem exists_forall_sq_le : ∃ s t : ℝ, ∀ x u : ℝ,
    (s - t) ^ 2 + ((s - 3) ^ 2 + t) ^ 2 ≤ (x - u) ^ 2 + ((x - 3) ^ 2 + u) ^ 2 := by
  have h₀ : ((3, 0) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ) 5 ×ˢ Set.Icc (-3 : ℝ) 8 := by
    constructor <;> constructor <;> norm_num
  obtain ⟨⟨s, t⟩, _, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨_, h₀⟩
    (f := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 + ((p.1 - 3) ^ 2 + p.2) ^ 2) (by fun_prop)
  rw [isMinOn_iff] at hmin
  refine ⟨s, t, fun x u ↦ ?_⟩
  rcases le_or_gt ((x - u) ^ 2 + ((x - 3) ^ 2 + u) ^ 2) 9 with h | h
  · obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_le_of_sq_le_sq (a := x - u) (b := 3)
      (by linarith [sq_nonneg ((x - 3) ^ 2 + u)]) (by norm_num))
    obtain ⟨h₃, h₄⟩ := abs_le.1 (abs_le_of_sq_le_sq (a := (x - 3) ^ 2 + u) (b := 3)
      (by linarith [sq_nonneg (x - u)]) (by norm_num))
    have hx₀ : 0 ≤ x := by nlinarith
    have hx₅ : x ≤ 5 := by nlinarith
    exact hmin (x, u) ⟨⟨hx₀, hx₅⟩, by linarith, by linarith⟩
  · have := hmin _ h₀
    norm_num at this
    linarith

/-- 線分 PQ の長さを最小にする P，Q が存在する。 -/
theorem minimizers_nonempty : minimizers.Nonempty := by
  obtain ⟨s, t, h⟩ := exists_forall_sq_le
  have hQ : (!₂[s, (s - 3) ^ 2] : Plane) ∈ C := by simp [C]
  have hle (u : ℝ) {X : Plane} (hX : X ∈ C) :
      dist (P t) !₂[s, (s - 3) ^ 2] ≤ dist (P u) X := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [dist_sq_of_mem_C t hQ, dist_sq_of_mem_C u hX]
    simpa using h (X 0) u
  exact ⟨(P t, !₂[s, (s - 3) ^ 2]), t, rfl, ⟨hQ, fun X hX ↦ hle t hX⟩, fun u Q hQ' ↦ hle u hQ'.1⟩

/-- 線分 PQ の長さが最小となるとき，P は Q から ℓ に下ろした垂線の足である
（PQ と ℓ の方向ベクトル (1, -1) が垂直）。 -/
theorem perp_of_forall_le {t : ℝ} {Q : Plane} (h : ∀ u, dist (P t) Q ≤ dist (P u) Q) :
    Q 0 - t = Q 1 + t := by
  have h₁ := pow_le_pow_left₀ dist_nonneg (h ((Q 0 - Q 1) / 2)) 2
  have h₂ := two_mul_dist_sq t Q
  have h₃ := two_mul_dist_sq ((Q 0 - Q 1) / 2) Q
  have h₄ : (Q 0 - Q 1 - 2 * t) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h₄]

/-- 線分 PQ の長さが最小となるとき，直線 PQ は C の法線で ℓ にも垂直なので，Q における C の接線は
ℓ と平行で，その傾きは 2(s - 3) = -1 である（s は Q の x 座標）。C と ℓ は共有点をもたないので
P ≠ Q である。 -/
theorem slope_eq {t : ℝ} {Q : Plane} (hQ : IsQ t Q) (h : Q 0 - t = Q 1 + t) :
    2 * (Q 0 - 3) = -1 := by
  have hC : Q 1 = (Q 0 - 3) ^ 2 := hQ.1
  have hne : Q 0 - t ≠ 0 := fun h₀ ↦ by
    nlinarith [add_eq_of_mem_C hQ.1, sq_nonneg (Q 0 - 5 / 2)]
  have h₁ : (Q 0 - t) * (1 + 2 * (Q 0 - 3)) = 0 := by
    have := hQ.normal
    rw [← hC, ← h] at this
    linear_combination this
  linarith [(mul_eq_zero.1 h₁).resolve_left hne]

/-- (3) 別解（ℓ に平行な接線）：線分 PQ の長さが最小となるのは P(9/8, -9/8)，Q(5/2, 1/4) のときで，
そのときの線分 PQ の長さは 11√2/8 である。 -/
theorem part3 :
    minimizers = {(!₂[9 / 8, -9 / 8], !₂[5 / 2, 1 / 4])} ∧
      dist (!₂[9 / 8, -9 / 8] : Plane) !₂[5 / 2, 1 / 4] = 11 * √2 / 8 := by
  refine ⟨minimizers_nonempty.subset_singleton_iff.1 ?_, dist_answer⟩
  rintro ⟨_, Q⟩ ⟨t, rfl, hQ, hmin⟩
  have hperp : Q 0 - t = Q 1 + t := perp_of_forall_le fun u ↦ by
    obtain ⟨R, hR⟩ := exists_isQ u
    exact (hmin u R hR).trans (hR.2 Q hQ.1)
  have h₀ : Q 0 = 5 / 2 := by linarith [slope_eq hQ hperp]
  have h₁ : Q 1 = 1 / 4 := by
    linarith [add_eq_of_mem_C hQ.1, show (Q 0 - 5 / 2) ^ 2 = 0 by simp [h₀]]
  have ht : t = 9 / 8 := by linarith
  exact Prod.ext (by simp only [P, ht, neg_div]) (NyushiMath.eq_vec_iff_fin_two.2 ⟨h₀, h₁⟩)

end Alt.ParallelTangent

end NyushiMath.WakayamaMed.Y2026.Medicine.Problem02
