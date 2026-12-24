module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.MeanInequality
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 慶應義塾大学 2026年度入試 理工学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/SciEng/Problem01/README.md)

(5) では，座標平面を座標空間の平面 z = 0 とみて，回転体を座標空間の点集合で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.SciEng.Problem01

open MeasureTheory Real Set

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 円 C：原点 O を中心とする半径 1 の円。 -/
noncomputable def C : Set Plane := Metric.sphere O 1

/-- 直線 l：点 A(3, 0) を通り傾きが t の直線。 -/
def l (t : ℝ) : Set Plane := {p | p 1 - 0 = t * (p 0 - 3)}

/-- 原点 O は零ベクトル。 -/
theorem O_eq_zero : O = 0 := by
  ext i
  fin_cases i <;> simp [O]

/-- 円 C の方程式は x² + y² = 1。 -/
theorem mem_C {p : Plane} : p ∈ C ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  rw [C, O_eq_zero, NyushiMath.mem_sphere_zero_iff_fin_two zero_le_one, one_pow]

/-- 直線 l の方程式は y = t(x - 3)。 -/
theorem mem_l {t : ℝ} {p : Plane} : p ∈ l t ↔ p 1 = t * (p 0 - 3) := by
  rw [l, mem_ofPred_eq, sub_zero]

/-- 直線 l の方程式は tx - y - 3t = 0。 -/
theorem l_eq (t : ℝ) : l t = {p : Plane | t * p 0 + -1 * p 1 + -(3 * t) = 0} := by
  ext p
  rw [mem_l, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- 直線 l 上の異なる2点 P，Q について，l は直線 PQ。 -/
theorem l_eq_line {t : ℝ} {P Q : Plane} (hPQ : P ≠ Q) (hP : P ∈ l t) (hQ : Q ∈ l t) :
    (line[ℝ, P, Q] : Set Plane) = l t := by
  rw [l_eq] at hP hQ ⊢
  exact NyushiMath.line_eq_setOf_fin_two (Or.inr (by norm_num)) hPQ hP hQ

/-! ### (1) -/

/-- 円 C と直線 l の共有点が T だけであることと，T が C 上と l 上にあり，半径 OT が l に垂直で
あること（l の方向ベクトル (1, t) との内積が 0）は同値。 -/
theorem inter_eq_singleton_iff {t : ℝ} {T : Plane} :
    C ∩ l t = {T} ↔ T ∈ C ∧ T ∈ l t ∧ T 0 + t * T 1 = 0 := by
  have hne : (!₂[3, 0] : Plane) ≠ !₂[0, -3 * t] := fun h ↦ by
    have := (NyushiMath.vec_eq_iff_fin_two.1 h).1
    norm_num at this
  have hline := l_eq_line (t := t) hne (mem_l.2 (by simp)) (mem_l.2 (by simp; ring))
  have h := NyushiMath.inter_affineSpan_pair_eq_singleton_iff (X := (!₂[3, 0] : Plane))
    (Y := !₂[0, -3 * t]) (Q := T) ⟨O, 1⟩
  rw [hline, ← SetLike.mem_coe (p := line[ℝ, _, _]), hline, inter_comm] at h
  refine h.trans (and_congr_right' (and_congr_right' ?_))
  rw [O_eq_zero, sub_zero, NyushiMath.inner_eq_fin_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> intro h <;> linarith

/-- 接点 T の x 座標は 1/3：OT ⊥ AT より x(x - 3) + y² = 0 で，x² + y² = 1 だから 3x = 1
（△OAT ∽ △OTH による 3 : 1 = 1 : x と同じ式）。 -/
theorem x_eq_of_inter_eq_singleton {t : ℝ} {T : Plane} (h : C ∩ l t = {T}) : T 0 = 1 / 3 := by
  obtain ⟨hC, hl, hperp⟩ := inter_eq_singleton_iff.1 h
  rw [mem_C] at hC
  rw [mem_l] at hl
  have : T 0 * (T 0 - 3) + T 1 ^ 2 = 0 := by
    linear_combination (T 0 - 3) * hperp + T 1 * hl
  linarith

/-- (1) (ア) 1/3：円 C と直線 l がただ1つの共有点をもつとき，その点の x 座標は 1/3 である
（そのような t と共有点 P の全体を考えると，P の x 座標の値は 1/3 だけ）。 -/
theorem part1 : {x | ∃ t P, C ∩ l t = {P} ∧ P 0 = x} = {1 / 3} := by
  ext x
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨t, T, h, rfl⟩
    exact x_eq_of_inter_eq_singleton h
  · -- t = √2/4 のとき，C と l は点 (1/3, -2√2/3) で接する。
    rintro rfl
    have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    refine ⟨√2 / 4, !₂[1 / 3, -(2 * √2 / 3)], inter_eq_singleton_iff.2 ⟨?_, ?_, ?_⟩, by simp⟩
    · rw [mem_C]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination 4 / 9 * h2
    · rw [mem_l]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination -1 / 6 * h2

/-! ### (2) -/

/-- 点と直線の距離の公式：中心 O と l の距離は d = 3|t|/√(t² + 1)。 -/
theorem infDist_O_l (t : ℝ) : Metric.infDist O (l t) = 3 * |t| / √(t ^ 2 + 1) := by
  rw [l_eq, NyushiMath.infDist_line O (Or.inr (by norm_num))]
  simp [O, abs_mul]

/-- 円 C と直線 l が異なる2点で交わる条件は d < 1。 -/
theorem encard_inter_eq_two_iff (t : ℝ) :
    (C ∩ l t).encard = 2 ↔ 3 * |t| / √(t ^ 2 + 1) < 1 := by
  rw [← infDist_O_l, l_eq, NyushiMath.infDist_line O (Or.inr (by norm_num)), C,
    NyushiMath.encard_sphere_inter_line O (Or.inr (by norm_num))]
  split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · exact iff_of_false (by norm_num) h1
  · exact iff_of_false (by norm_num) h1

/-- d < 1 ⟺ 9t² < t² + 1 ⟺ 8t² < 1。 -/
theorem dist_lt_one_iff (t : ℝ) : 3 * |t| / √(t ^ 2 + 1) < 1 ↔ 8 * t ^ 2 < 1 := by
  have h : 0 < t ^ 2 + 1 := by positivity
  rw [div_lt_one (sqrt_pos.2 h), lt_sqrt (by positivity), mul_pow, sq_abs]
  constructor <;> intro h <;> linarith

/-- 8t² < 1 ⟺ -√2/4 < t < √2/4。 -/
theorem eight_mul_sq_lt_one_iff (t : ℝ) : 8 * t ^ 2 < 1 ↔ -(√2 / 4) < t ∧ t < √2 / 4 := by
  have h2 : (√2 / 4) ^ 2 = 1 / 8 := by rw [div_pow, sq_sqrt zero_le_two]; norm_num
  rw [← abs_lt, ← sq_lt_sq₀ (abs_nonneg t) (by positivity), sq_abs, h2]
  constructor <;> intro h <;> linarith

/-- (2) (イ) -√2/4，(ウ) √2/4：円 C と直線 l が異なる2点で交わるような t の値の範囲は
-√2/4 < t < √2/4 である。 -/
theorem part2 (t : ℝ) : (C ∩ l t).encard = 2 ↔ -(√2 / 4) < t ∧ t < √2 / 4 := by
  rw [encard_inter_eq_two_iff, dist_lt_one_iff, eight_mul_sq_lt_one_iff]

/-! ### (3) -/

/-- t の動く範囲 (イ) < t < (ウ)（(2) の (イ)(ウ) の値を代入）。 -/
noncomputable def range : Set ℝ := Ioo (-(√2 / 4)) (√2 / 4)

/-- P，Q は円 C と直線 l の2つの交点。 -/
def IsIntersections (t : ℝ) (P Q : Plane) : Prop := P ≠ Q ∧ C ∩ l t = {P, Q}

/-- (イ) < t < (ウ) のとき，円 C と直線 l の2つの交点 P，Q が存在する。 -/
theorem exists_isIntersections {t : ℝ} (ht : t ∈ range) : ∃ P Q, IsIntersections t P Q :=
  encard_eq_two.1 ((part2 t).2 ht)

/-- 2つの交点 P，Q は C 上にも l 上にもある。 -/
theorem IsIntersections.mem {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    (P ∈ C ∧ P ∈ l t) ∧ Q ∈ C ∧ Q ∈ l t :=
  ⟨h.2.symm.subset (mem_insert P {Q}), h.2.symm.subset (mem_insert_of_mem P rfl)⟩

/-- 2つの交点 P，Q の x 座標は異なる（l は y 軸に平行でない）。 -/
theorem IsIntersections.x_ne {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) : P 0 ≠ Q 0 := by
  obtain ⟨⟨-, hP⟩, -, hQ⟩ := h.mem
  rw [mem_l] at hP hQ
  intro hx
  refine h.1 ?_
  ext i
  fin_cases i
  · exact hx
  · simp only [Fin.mk_one, hP, hQ, hx]

/-- 中点の座標は，それぞれの座標の平均。 -/
theorem midpoint_apply (P Q : Plane) (i : Fin 2) : midpoint ℝ P Q i = (P i + Q i) / 2 := by
  rw [midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, invOf_eq_inv]
  ring

/-- 中点 M は l 上にある。 -/
theorem midpoint_mem_l {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    midpoint ℝ P Q ∈ l t := by
  obtain ⟨⟨-, hP⟩, -, hQ⟩ := h.mem
  rw [mem_l] at hP hQ ⊢
  rw [midpoint_apply, midpoint_apply, hP, hQ]
  ring

/-- OP = OQ だから，二等辺三角形 OPQ の底辺の中点 M について OM ⊥ l（l の方向ベクトル (1, t) との
内積が 0）。 -/
theorem midpoint_perp {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    midpoint ℝ P Q 0 + t * midpoint ℝ P Q 1 = 0 := by
  obtain ⟨⟨hPC, hP⟩, hQC, hQ⟩ := h.mem
  rw [mem_C] at hPC hQC
  rw [mem_l] at hP hQ
  rw [midpoint_apply, midpoint_apply]
  refine mul_left_cancel₀ (sub_ne_zero.2 h.x_ne) ?_
  linear_combination (hPC - hQC) / 2 - (P 1 + Q 1) / 2 * (hP - hQ)

/-- OM は中心 O と直線 l の距離に等しい。 -/
theorem dist_O_midpoint {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    dist O (midpoint ℝ P Q) = Metric.infDist O (l t) := by
  have hM := midpoint_mem_l h
  have hperp := midpoint_perp h
  refine (NyushiMath.infDist_eq_dist_of_inner_eq_zero hM fun Y hY ↦ ?_).symm
  rw [mem_l] at hM hY
  rw [O_eq_zero, NyushiMath.inner_eq_fin_two]
  simp only [PiLp.sub_apply, PiLp.zero_apply]
  linear_combination -(Y 0 - midpoint ℝ P Q 0) * hperp - midpoint ℝ P Q 1 * (hY - hM)

/-- (3) (エ) 3|t|/√(t² + 1)：2つの交点 P，Q を結ぶ線分の中点を M とすると，線分 OM の長さは
3|t|/√(t² + 1) である。 -/
theorem part3 {t : ℝ} (_ht : t ∈ range) {P Q M : Plane} (hPQ : IsIntersections t P Q)
    (hM : M = midpoint ℝ P Q) : dist O M = 3 * |t| / √(t ^ 2 + 1) := by
  rw [hM, dist_O_midpoint hPQ, infDist_O_l]

/-! ### (4) -/

/-- (4) の対象：t が (イ) < t < (ウ) を満たすように動くときの，2つの交点 P，Q を結ぶ線分の中点 M の
軌跡。 -/
def locus : Set Plane := {M | ∃ t ∈ range, ∃ P Q, IsIntersections t P Q ∧ M = midpoint ℝ P Q}

/-- ∠OMA = 90°（t = 0 のときは M = O）より，M は線分 OA を直径とする円 x² + y² - 3x = 0 上に
ある。 -/
theorem mem_circle_of_perp {t : ℝ} {M : Plane} (hM : M ∈ l t) (hperp : M 0 + t * M 1 = 0) :
    M 0 ^ 2 + M 1 ^ 2 - 3 * M 0 = 0 := by
  rw [mem_l] at hM
  linear_combination (M 0 - 3) * hperp + M 1 * hM

/-- 円 x² + y² - 3x = 0 上の点 M が円 C の内部にある（OM < 1）ことと，x < 1/3 は同値。 -/
theorem dist_lt_one_iff_of_mem_circle {M : Plane} (hM : M 0 ^ 2 + M 1 ^ 2 - 3 * M 0 = 0) :
    dist O M < 1 ↔ M 0 < 1 / 3 := by
  rw [← sq_lt_sq₀ dist_nonneg zero_le_one, NyushiMath.dist_sq_eq_fin_two, O_eq_zero]
  simp only [PiLp.zero_apply, zero_sub, neg_sq]
  constructor <;> intro h <;> linarith

/-- O から l へ引いた垂線と l の交点はただ1つ：l 上の点 M，N がともに OM ⊥ l，ON ⊥ l を満たすなら
M = N。 -/
theorem eq_of_perp {t : ℝ} {M N : Plane} (hM : M ∈ l t) (hN : N ∈ l t)
    (hM' : M 0 + t * M 1 = 0) (hN' : N 0 + t * N 1 = 0) : M = N := by
  rw [mem_l] at hM hN
  have h : (1 + t ^ 2) * (M 0 - N 0) = 0 := by
    linear_combination hM' - hN' - t * (hM - hN)
  have hx : M 0 = N 0 := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by positivity))
  ext i
  fin_cases i
  · exact hx
  · simp only [Fin.mk_one, hM, hN, hx]

/-- (4) (オ) x² + y² - 3x：点 M の軌跡は，方程式 x² + y² - 3x = 0 の表す図形の 0 ≤ x < 1/3 の
部分である。 -/
theorem part4 : locus = {M | M 0 ^ 2 + M 1 ^ 2 - 3 * M 0 = 0 ∧ 0 ≤ M 0 ∧ M 0 < 1 / 3} := by
  ext M
  constructor
  · rintro ⟨t, ht, P, Q, h, rfl⟩
    have hcirc := mem_circle_of_perp (midpoint_mem_l h) (midpoint_perp h)
    refine ⟨hcirc, by nlinarith, (dist_lt_one_iff_of_mem_circle hcirc).1 ?_⟩
    rw [part3 ht h rfl]
    exact (encard_inter_eq_two_iff t).1 ((part2 t).2 ht)
  · -- 逆に，M を通る l の傾きは t = y/(x - 3) で，OM ⊥ AM，OM < 1 より l は C と2点で交わる。
    rintro ⟨hcirc, -, hx⟩
    have hne : M 0 - 3 ≠ 0 := by linarith
    have hM : M ∈ l (M 1 / (M 0 - 3)) := mem_l.2 (div_mul_cancel₀ _ hne).symm
    have hperp : M 0 + M 1 / (M 0 - 3) * M 1 = 0 := by
      field_simp
      linear_combination hcirc
    set t := M 1 / (M 0 - 3)
    have hd : Metric.infDist O (l t) ≤ dist O M := Metric.infDist_le_dist_of_mem hM
    have ht : t ∈ range := by
      refine (part2 t).1 ((encard_inter_eq_two_iff t).2 ?_)
      rw [← infDist_O_l]
      exact hd.trans_lt ((dist_lt_one_iff_of_mem_circle hcirc).2 hx)
    obtain ⟨P, Q, h⟩ := exists_isIntersections ht
    exact ⟨t, ht, P, Q, h, eq_of_perp hM (midpoint_mem_l h) hperp (midpoint_perp h)⟩

/-! ### (5) -/

/-- 円 C と直線 l の2つの交点と原点 O を頂点とする三角形ができる t の全体：(イ) < t < (ウ) で，
3点が同一直線上にない（t = 0 のときは3点が x 軸上に並び，三角形ができない）。 -/
noncomputable def triangleRange : Set ℝ := {t ∈ range | ¬ Collinear ℝ (insert O (C ∩ l t))}

/-- 円 C と直線 l の2つの交点と原点 O を頂点とする三角形（辺と内部）。 -/
noncomputable def triangle (t : ℝ) : Set Plane := convexHull ℝ (insert O (C ∩ l t))

/-- 座標平面の点 (x, y) を座標空間の点 (x, y, 0) とみなす。 -/
noncomputable def embed (p : Plane) : Space := !₂[p 0, p 1, 0]

/-- H は点 X から直線 l へ引いた垂線と l の交点（X が l 上にあるときは X 自身）：H は l 上にあり，
XH は l に垂直。 -/
def IsFoot (t : ℝ) (X H : Plane) : Prop := H ∈ l t ∧ ∀ Y ∈ l t, inner ℝ (X - H) (Y - H) = 0

/-- 三角形を直線 l のまわりに1回転してできる立体：三角形の各点 X を，X から l へ引いた垂線と l の
交点 H を中心として，l に垂直な平面上で角 θ だけ回転した点の全体。 -/
def solid (t : ℝ) : Set Space :=
  {q | ∃ X ∈ triangle t, ∃ H, IsFoot t X H ∧ ∃ θ : ℝ,
    q = embed H + cos θ • (embed X - embed H) + (sin θ * dist X H) • !₂[0, 0, 1]}

/-- 立体の体積 V。 -/
noncomputable def V (t : ℝ) : ℝ := (volume (solid t)).toReal

/-- 3点 O，P，Q が同一直線上にあるのは t = 0 のときだけ。 -/
theorem collinear_iff {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    Collinear ℝ (insert O (C ∩ l t)) ↔ t = 0 := by
  obtain ⟨⟨-, hP⟩, -, hQ⟩ := h.mem
  rw [mem_l] at hP hQ
  rw [h.2, O_eq_zero, NyushiMath.collinear_origin_iff_cross_eq_zero_fin_two, hP, hQ,
    show P 0 * (t * (Q 0 - 3)) - t * (P 0 - 3) * Q 0 = 3 * (Q 0 - P 0) * t by ring,
    mul_eq_zero, or_iff_right (mul_ne_zero three_ne_zero (sub_ne_zero.2 h.x_ne.symm))]

/-- 三角形ができるのは，(イ) < t < (ウ) かつ t ≠ 0 のとき。 -/
theorem mem_triangleRange {t : ℝ} : t ∈ triangleRange ↔ t ∈ range ∧ t ≠ 0 := by
  refine and_congr_right fun ht ↦ not_congr ?_
  obtain ⟨P, Q, h⟩ := exists_isIntersections ht
  exact collinear_iff h

/-- H が X から l へ引いた垂線と l の交点であることは，H が l 上にあり，XH が l の方向ベクトル (1, t)
に垂直なことと同値。 -/
theorem isFoot_iff {t : ℝ} {X H : Plane} :
    IsFoot t X H ↔ H ∈ l t ∧ (X 0 - H 0) + t * (X 1 - H 1) = 0 := by
  refine and_congr_right fun hH ↦ ?_
  rw [mem_l] at hH
  simp only [NyushiMath.inner_eq_fin_two, PiLp.sub_apply, mem_l]
  constructor
  · intro h
    have := h !₂[H 0 + 1, H 1 + t] (by simp only [Matrix.cons_val]; rw [hH]; ring)
    simp only [Matrix.cons_val, add_sub_cancel_left] at this
    linarith
  · intro h Y hY
    linear_combination (Y 0 - H 0) * h + (X 1 - H 1) * (hY - hH)

/-- PQ→ は l の方向ベクトル (1, t) の 0 でない実数倍だから，座標空間でベクトル w が PQ→ に垂直な
ことは，(1, t, 0) に垂直なことと同値。 -/
theorem inner_embed_sub_eq_zero_iff {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) (w : Space) :
    inner ℝ w (embed Q - embed P) = 0 ↔ w 0 + t * w 1 = 0 := by
  obtain ⟨⟨-, hP⟩, -, hQ⟩ := h.mem
  rw [mem_l] at hP hQ
  have : inner ℝ w (embed Q - embed P) = (Q 0 - P 0) * (w 0 + t * w 1) := by
    rw [NyushiMath.inner_eq_fin_three]
    simp only [embed, PiLp.sub_apply, Matrix.cons_val]
    linear_combination w 1 * (hQ - hP)
  rw [this, mul_eq_zero, or_iff_right (sub_ne_zero.2 h.x_ne.symm)]

/-- 座標平面を座標空間に入れる写像は線形写像。 -/
theorem isLinearMap_embed : IsLinearMap ℝ embed where
  map_add X Y := by ext i; fin_cases i <;> simp [embed]
  map_smul c X := by ext i; fin_cases i <;> simp [embed]

/-- 座標平面を座標空間に入れても距離は変わらない。 -/
theorem dist_embed (X Y : Plane) : dist (embed X) (embed Y) = dist X Y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, NyushiMath.dist_sq_eq_fin_three,
    NyushiMath.dist_sq_eq_fin_two]
  simp [embed]

/-- 座標空間でみた直線 PQ は，座標平面の直線 l。 -/
theorem line_embed {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    (line[ℝ, embed P, embed Q] : Set Space) = embed '' l t := by
  rw [← l_eq_line h.1 h.mem.1.2 h.mem.2.2]
  have := AffineSubspace.map_span (isLinearMap_embed.mk' embed).toAffineMap {P, Q}
  rw [image_pair] at this
  exact (congrArg SetLike.coe this).symm

/-- 座標空間でみた三角形は，3頂点 O，P，Q を座標空間の点とみた三角形。 -/
theorem triangle_embed {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    convexHull ℝ {embed O, embed P, embed Q} = embed '' triangle t := by
  rw [triangle, h.2, isLinearMap_embed.image_convexHull, image_insert_eq, image_pair]

/-- l に垂直な平面上の回転：(1, t, 0) に垂直で大きさが等しい2つのベクトル (a, b, c)，(x, y, 0) に
ついて，(a, b, c) は (x, y, 0) を角 θ だけ回転したもの cos θ (x, y, 0) + r sin θ (0, 0, 1)
（r は大きさ）と書ける。 -/
theorem exists_rotation {t a b c x y r : ℝ} (h1 : a + t * b = 0) (h2 : x + t * y = 0)
    (h3 : x ^ 2 + y ^ 2 = r ^ 2) (h4 : a ^ 2 + b ^ 2 + c ^ 2 = r ^ 2) :
    ∃ θ, a = cos θ * x ∧ b = cos θ * y ∧ c = sin θ * r := by
  obtain rfl : a = -(t * b) := by linarith
  obtain rfl : x = -(t * y) := by linarith
  rcases eq_or_ne y 0 with rfl | hy
  · -- 大きさが 0 なら，どちらも零ベクトル。
    have hr : r ^ 2 = 0 := by rw [← h3]; ring
    rw [hr] at h4
    have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (t * b), sq_nonneg b, sq_nonneg c])
    have hc : c = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (t * b), sq_nonneg b, sq_nonneg c])
    refine ⟨0, ?_, ?_, ?_⟩ <;> simp [hb, hc, pow_eq_zero_iff two_ne_zero |>.1 hr]
  · have hr : r ≠ 0 := by
      rintro rfl
      have : 0 < y ^ 2 := by positivity
      nlinarith [sq_nonneg (t * y)]
    -- (a, b) = k(x, y) とおくと (kr)² + c² = r²。
    obtain ⟨k, rfl⟩ : ∃ k, b = k * y := ⟨b / y, (div_mul_cancel₀ b hy).symm⟩
    obtain ⟨θ, hk, hc⟩ := NyushiMath.exists_polar (x := k * r) (y := c) (t := r)
      (by linear_combination h4 - k ^ 2 * h3)
    have hk' : k = cos θ := mul_right_cancel₀ hr (by rw [hk, mul_comm])
    exact ⟨θ, by rw [hk']; ring, by rw [hk'], by rw [hc, mul_comm]⟩

/-- 立体は，三角形 OPQ を1辺 PQ を含む直線のまわりに1回転してできる立体：三角形の点 X から直線 PQ に
引いた垂線と PQ の交点 H を中心とし，X を通る，PQ に垂直な円周上の点 R の全体。 -/
theorem solid_eq {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    solid t = {R | ∃ X ∈ convexHull ℝ {embed O, embed P, embed Q},
      ∃ H ∈ line[ℝ, embed P, embed Q], inner ℝ (X - H) (embed Q - embed P) = 0 ∧
        inner ℝ (R - H) (embed Q - embed P) = 0 ∧ dist R H = dist X H} := by
  ext R
  simp only [inner_embed_sub_eq_zero_iff h, ← SetLike.mem_coe (p := line[ℝ, _, _]),
    line_embed h, triangle_embed h, solid, mem_ofPred_eq, exists_mem_image, isFoot_iff,
    PiLp.sub_apply, dist_embed]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ exists_congr fun H ↦ ?_
  rw [and_assoc]
  refine and_congr_right fun _ ↦ ?_
  have hX : embed X 0 - embed H 0 + t * (embed X 1 - embed H 1) = X 0 - H 0 + t * (X 1 - H 1) := by
    simp [embed]
  rw [hX]
  refine and_congr_right fun hXH ↦ ?_
  have hd := NyushiMath.dist_sq_eq_fin_two X H
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, NyushiMath.dist_sq_eq_fin_three]
  constructor
  · rintro ⟨θ, rfl⟩
    simp only [embed, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val]
    constructor
    · linear_combination cos θ * hXH
    · linear_combination -cos θ ^ 2 * hd + dist X H ^ 2 * sin_sq_add_cos_sq θ
  · rintro ⟨h1, h2⟩
    obtain ⟨θ, ha, hb, hc⟩ := exists_rotation h1 hXH hd.symm h2
    refine ⟨θ, ?_⟩
    ext i
    fin_cases i <;>
      simp only [embed, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ha hb hc ⊢ <;>
      linarith

/-- 直角三角形 OMP の三平方の定理：弦の長さは PQ = 2√(1 - OM²)。 -/
theorem dist_eq_two_mul_sqrt {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    dist P Q = 2 * √(1 - dist O (midpoint ℝ P Q) ^ 2) := by
  obtain ⟨⟨hPC, -⟩, hQC, -⟩ := h.mem
  rw [mem_C] at hPC hQC
  have : 1 - dist O (midpoint ℝ P Q) ^ 2 = (dist P Q / 2) ^ 2 := by
    rw [div_pow, NyushiMath.dist_sq_eq_fin_two, NyushiMath.dist_sq_eq_fin_two, midpoint_apply,
      midpoint_apply, O_eq_zero]
    simp only [PiLp.zero_apply]
    linear_combination -(hPC + hQC) / 2
  rw [this, sqrt_sq (by positivity)]
  ring

/-- 立体は，底面の半径 d = OM，高さ √(1 - d²) の円錐を2つ合わせたものだから，
V = 2·(1/3)πd²√(1 - d²)。 -/
theorem V_eq_cone {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    V t = 2 * (1 / 3 * π * dist O (midpoint ℝ P Q) ^ 2 *
      √(1 - dist O (midpoint ℝ P Q) ^ 2)) := by
  have hne : embed P ≠ embed Q := by
    rw [← dist_pos, dist_embed]
    exact dist_pos.2 h.1
  -- M は座標空間でも O から直線 PQ に下ろした垂線の足。
  have hfoot : Metric.infDist (embed O) (line[ℝ, embed P, embed Q] : Set Space) =
      dist O (midpoint ℝ P Q) := by
    have hM : embed (midpoint ℝ P Q) ∈ line[ℝ, embed P, embed Q] := by
      rw [← SetLike.mem_coe, line_embed h]
      exact mem_image_of_mem _ (midpoint_mem_l h)
    rw [NyushiMath.infDist_line_eq_dist hM, dist_embed]
    rw [inner_embed_sub_eq_zero_iff h, O_eq_zero]
    simp only [embed, PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val]
    linear_combination -midpoint_perp h
  rw [V, solid_eq h, NyushiMath.volume_triangle_revolution hne, hfoot, dist_embed,
    ENNReal.toReal_ofReal (by positivity), dist_eq_two_mul_sqrt h]
  ring

/-- u = d² = 9t²/(t² + 1) とおくと，V = (2/3)π√(u²(1 - u))。 -/
theorem V_eq {t u : ℝ} (ht : t ∈ range) (hu : u = 9 * t ^ 2 / (t ^ 2 + 1)) :
    V t = 2 / 3 * π * √(u ^ 2 * (1 - u)) := by
  obtain ⟨P, Q, h⟩ := exists_isIntersections ht
  have hd : dist O (midpoint ℝ P Q) ^ 2 = u := by
    rw [part3 ht h rfl, div_pow, mul_pow, sq_abs, sq_sqrt (by positivity), hu]
    norm_num
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  rw [V_eq_cone h, hd, sqrt_mul (sq_nonneg u), sqrt_sq hu0]
  ring

/-- (イ) < t < (ウ) のとき 0 ≤ u < 1。 -/
theorem u_mem_Ico {t : ℝ} (ht : t ∈ range) : 9 * t ^ 2 / (t ^ 2 + 1) ∈ Ico 0 1 := by
  have := (eight_mul_sq_lt_one_iff t).2 ht
  refine ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- f(u) = u²(1 - u) の導関数は f'(u) = 2u - 3u² = u(2 - 3u)。 -/
theorem deriv_f (u : ℝ) : deriv (fun u : ℝ ↦ u ^ 2 * (1 - u)) u = u * (2 - 3 * u) := by
  have h : HasDerivAt (fun u : ℝ ↦ u ^ 2 * (1 - u))
      (2 * u ^ (2 - 1) * 1 * (1 - u) + u ^ 2 * (0 - 1)) u :=
    ((hasDerivAt_id' u).pow 2).mul ((hasDerivAt_const u 1).sub (hasDerivAt_id' u))
  rw [h.deriv]
  ring

/-- 増減表：f(u) = u²(1 - u) は 0 ≤ u ≤ 2/3 で増加，2/3 ≤ u ≤ 1 で減少するから，0 ≤ u ≤ 1 で
u = 2/3 のときだけ最大値 f(2/3) = 4/27 をとる。 -/
theorem f_lt {u : ℝ} (hu : u ∈ Icc 0 1) (hne : u ≠ 2 / 3) : u ^ 2 * (1 - u) < 4 / 27 := by
  have h1 : StrictMonoOn (fun u : ℝ ↦ u ^ 2 * (1 - u)) (Icc 0 (2 / 3)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [deriv_f]
    exact mul_pos hx.1 (by linarith [hx.2])
  have h2 : StrictAntiOn (fun u : ℝ ↦ u ^ 2 * (1 - u)) (Icc (2 / 3) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [deriv_f]
    exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.1])
  have := NyushiMath.lt_of_strictMonoOn_Icc_of_strictAntiOn_Icc h1 h2 (by norm_num) hu hne
  norm_num at this ⊢
  exact this

/-- u = 9t²/(t² + 1) = 2/3 ⟺ t² = 2/25 ⟺ t = ±√2/5。 -/
theorem u_eq_iff (t : ℝ) : 9 * t ^ 2 / (t ^ 2 + 1) = 2 / 3 ↔ t = √2 / 5 ∨ t = -(√2 / 5) := by
  have h2 : (√2 / 5) ^ 2 = 2 / 25 := by rw [div_pow, sq_sqrt zero_le_two]; norm_num
  rw [← sq_eq_sq_iff_eq_or_eq_neg, h2, div_eq_div_iff (by positivity) three_ne_zero]
  constructor <;> intro h <;> linarith

/-- t = ±√2/5 は (イ) < t < (ウ)，t ≠ 0 を満たす。 -/
theorem mem_triangleRange_of_eq {t : ℝ} (ht : t = √2 / 5 ∨ t = -(√2 / 5)) :
    t ∈ triangleRange := by
  have h2 : t ^ 2 = 2 / 25 := by
    rw [sq_eq_sq_iff_eq_or_eq_neg.2 ht, div_pow, sq_sqrt zero_le_two]
    norm_num
  refine mem_triangleRange.2 ⟨(eight_mul_sq_lt_one_iff t).1 (by rw [h2]; norm_num), ?_⟩
  rintro rfl
  norm_num at h2

/-- (5) の対象：V が最大となる t の値の全体。 -/
def maximizers : Set ℝ := {t ∈ triangleRange | IsMaxOn V triangleRange t}

/-- f(u) = u²(1 - u) が 0 ≤ u ≤ 1 で u = 2/3 のときだけ最大値 4/27 をとるなら，V が最大となるのは
u = 9t²/(t² + 1) = 2/3 のとき，すなわち t = ±√2/5 のとき。 -/
theorem maximizers_eq_of_f_lt
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 2 / 3 → u ^ 2 * (1 - u) < 4 / 27) :
    maximizers = {√2 / 5, -(√2 / 5)} := by
  -- u = 2/3 となる t では V = (2/3)π√(4/27)。
  have hV {t : ℝ} (ht : t = √2 / 5 ∨ t = -(√2 / 5)) : V t = 2 / 3 * π * √(4 / 27) := by
    rw [V_eq (mem_triangleRange.1 (mem_triangleRange_of_eq ht)).1 ((u_eq_iff t).2 ht).symm]
    norm_num
  -- u ≠ 2/3 となる t では V はそれより小さい。
  have hlt {t : ℝ} (ht : t ∈ range) (hne : ¬(t = √2 / 5 ∨ t = -(√2 / 5))) :
      V t < 2 / 3 * π * √(4 / 27) := by
    rw [V_eq ht rfl]
    have hu := u_mem_Ico ht
    exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) (by linarith [hu.2]))
      (hf _ (Ico_subset_Icc_self hu) (mt (u_eq_iff t).1 hne))) (by positivity)
  ext t
  rw [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨ht, hmax⟩
    by_contra hne
    have h := hmax (mem_triangleRange_of_eq (Or.inl rfl))
    rw [mem_ofPred_eq, hV (Or.inl rfl)] at h
    exact (hlt (mem_triangleRange.1 ht).1 hne).not_ge h
  · intro ht
    refine ⟨mem_triangleRange_of_eq ht, fun s hs ↦ ?_⟩
    rw [mem_ofPred_eq, hV ht]
    by_cases hs' : s = √2 / 5 ∨ s = -(√2 / 5)
    · exact (hV hs').le
    · exact (hlt (mem_triangleRange.1 hs).1 hs').le

/-- (5) (カ) ±√2/5：V が最大となる t の値は √2/5 と -√2/5 である。 -/
theorem part5 : maximizers = {√2 / 5, -(√2 / 5)} :=
  maximizers_eq_of_f_lt fun _ hu hne ↦ f_lt hu hne

namespace Alt.Quadratic

/-- 円と直線の方程式から y を消去すると，共有点の x 座標は2次方程式
(t² + 1)x² - 6t²x + 9t² - 1 = 0 の解。 -/
theorem mem_inter_iff_quadratic {t : ℝ} {p : Plane} :
    p ∈ C ∩ l t ↔ p 1 = t * (p 0 - 3) ∧
      (t ^ 2 + 1) * p 0 ^ 2 + 2 * (-(3 * t ^ 2)) * p 0 + (9 * t ^ 2 - 1) = 0 := by
  rw [mem_inter_iff, mem_C, mem_l, and_comm]
  refine and_congr_right fun h ↦ ?_
  rw [h]
  constructor <;> intro h' <;> linear_combination h'

/-- 共有点の個数は，2次方程式の実数解の個数に等しい（x を決めると y = t(x - 3) が決まる）。 -/
theorem encard_inter_eq (t : ℝ) : (C ∩ l t).encard =
    {x : ℝ | (t ^ 2 + 1) * x ^ 2 + 2 * (-(3 * t ^ 2)) * x + (9 * t ^ 2 - 1) = 0}.encard := by
  have hinj : Function.Injective fun x : ℝ ↦ (!₂[x, t * (x - 3)] : Plane) :=
    fun x y h ↦ (NyushiMath.vec_eq_iff_fin_two.1 h).1
  rw [← hinj.encard_image]
  congr 1
  ext p
  rw [mem_inter_iff_quadratic]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨p 0, h2, (NyushiMath.eq_vec_iff_fin_two.2 ⟨rfl, h1⟩).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simp, by simpa using hx⟩

/-- 2次方程式の判別式は D/4 = 1 - 8t² で，共有点の個数は D/4 > 0 なら2個，D/4 = 0 なら1個，
D/4 < 0 なら0個。 -/
theorem encard_inter_eq_ite (t : ℝ) : (C ∩ l t).encard =
    if 0 < 1 - 8 * t ^ 2 then 2 else if 1 - 8 * t ^ 2 = 0 then 1 else 0 := by
  rw [encard_inter_eq, NyushiMath.encard_quadratic_eq_zero_two_mul (by positivity),
    show (-(3 * t ^ 2)) ^ 2 - (t ^ 2 + 1) * (9 * t ^ 2 - 1) = 1 - 8 * t ^ 2 by ring]

/-- 共有点がただ1つなら D = 0 より 8t² = 1 で，方程式は (3x - 1)² = 0 となり，重解は x = 1/3。 -/
theorem x_eq_of_inter_eq_singleton {t : ℝ} {P : Plane} (h : C ∩ l t = {P}) : P 0 = 1 / 3 := by
  have hcard := encard_inter_eq_ite t
  rw [h, encard_singleton] at hcard
  have hD : 1 - 8 * t ^ 2 = 0 := by
    split_ifs at hcard with h1 h2
    · norm_num at hcard
    · exact h2
    · norm_num at hcard
  have hx := (mem_inter_iff_quadratic.1 (h.symm.subset (mem_singleton P))).2
  have : (3 * P 0 - 1) ^ 2 = 0 := by
    linear_combination 8 * hx + (P 0 ^ 2 - 6 * P 0 + 9) * hD
  linarith [pow_eq_zero_iff two_ne_zero |>.1 this]

/-- (1) 別解（2次方程式の重解）：円と直線の方程式から y を消去した x の2次方程式が重解をもつときの
解は x = 1/3。 -/
theorem part1 : {x | ∃ t P, C ∩ l t = {P} ∧ P 0 = x} = {1 / 3} := by
  ext x
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨t, P, h, rfl⟩
    exact x_eq_of_inter_eq_singleton h
  · -- t = √2/4 のとき D = 0。
    rintro rfl
    have hD : 1 - 8 * (√2 / 4) ^ 2 = 0 := by rw [div_pow, sq_sqrt zero_le_two]; norm_num
    obtain ⟨P, hP⟩ := encard_eq_one.1
      (show (C ∩ l (√2 / 4)).encard = 1 by rw [encard_inter_eq_ite, hD]; simp)
    exact ⟨√2 / 4, P, hP, x_eq_of_inter_eq_singleton hP⟩

/-- (2) 別解（判別式）：円と直線の方程式から y を消去した x の2次方程式の判別式について，
D/4 = 1 - 8t² > 0。 -/
theorem part2 (t : ℝ) : (C ∩ l t).encard = 2 ↔ -(√2 / 4) < t ∧ t < √2 / 4 := by
  rw [← eight_mul_sq_lt_one_iff, ← sub_pos, encard_inter_eq_ite]
  split_ifs <;> simp_all

/-- 解と係数の関係より，中点 M の x 座標は2つの交点の x 座標の平均 3t²/(t² + 1) で，
y 座標は t(x - 3) = -3t/(t² + 1)。 -/
theorem midpoint_eq {t : ℝ} {P Q : Plane} (h : IsIntersections t P Q) :
    midpoint ℝ P Q = !₂[3 * t ^ 2 / (t ^ 2 + 1), -(3 * t) / (t ^ 2 + 1)] := by
  obtain ⟨hP, hQ⟩ := h.mem
  obtain ⟨hP1, hP2⟩ := mem_inter_iff_quadratic.1 hP
  obtain ⟨hQ1, hQ2⟩ := mem_inter_iff_quadratic.1 hQ
  have hsum : (t ^ 2 + 1) * (P 0 + Q 0) = 6 * t ^ 2 := by
    refine mul_left_cancel₀ (sub_ne_zero.2 h.x_ne) ?_
    linear_combination hP2 - hQ2
  have hpos : t ^ 2 + 1 ≠ 0 := by positivity
  rw [NyushiMath.eq_vec_iff_fin_two, midpoint_apply, midpoint_apply, hP1, hQ1]
  constructor
  · rw [eq_div_iff hpos]
    linear_combination hsum / 2
  · rw [eq_div_iff hpos]
    linear_combination t / 2 * hsum

/-- (3) 別解（解と係数の関係）：M(3t²/(t² + 1), -3t/(t² + 1)) より OM² = 9t²/(t² + 1)。 -/
theorem part3 {t : ℝ} (_ht : t ∈ range) {P Q M : Plane} (hPQ : IsIntersections t P Q)
    (hM : M = midpoint ℝ P Q) : dist O M = 3 * |t| / √(t ^ 2 + 1) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), hM, midpoint_eq hPQ, O_eq_zero,
    NyushiMath.dist_sq_eq_fin_two, div_pow, mul_pow, sq_abs, sq_sqrt (by positivity)]
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

/-- (4) 別解（媒介変数の消去）：M(3t²/(t² + 1), -3t/(t² + 1)) から t = y/(x - 3) を消去する。
8t² < 1 は 0 ≤ x < 1/3 に対応する。 -/
theorem part4 : locus = {M | M 0 ^ 2 + M 1 ^ 2 - 3 * M 0 = 0 ∧ 0 ≤ M 0 ∧ M 0 < 1 / 3} := by
  ext M
  constructor
  · rintro ⟨t, ht, P, Q, h, rfl⟩
    have h8 := (eight_mul_sq_lt_one_iff t).2 ht
    rw [midpoint_eq h]
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨?_, by positivity, ?_⟩
    · field_simp
      ring
    · rw [div_lt_div_iff₀ (by positivity) three_pos]
      linarith
  · -- 逆に t = y/(x - 3) とおくと，y² = x(3 - x) より t² = x/(3 - x) < 1/8。
    rintro ⟨hcirc, -, hx⟩
    have hpos : 0 < 3 - M 0 := by linarith
    have hne : M 0 - 3 ≠ 0 := by linarith
    obtain ⟨t, ht⟩ : ∃ t, M 1 = t * (M 0 - 3) := ⟨_, (div_mul_cancel₀ (M 1) hne).symm⟩
    have ht2 : t ^ 2 * (3 - M 0) = M 0 := by
      refine mul_right_cancel₀ hpos.ne' ?_
      rw [ht] at hcirc
      linear_combination hcirc
    have ht' : t ∈ range := (eight_mul_sq_lt_one_iff t).1 (by nlinarith)
    obtain ⟨P, Q, h⟩ := exists_isIntersections ht'
    have hx' : M 0 = 3 * t ^ 2 / (t ^ 2 + 1) := by
      rw [eq_div_iff (by positivity)]
      linear_combination -ht2
    refine ⟨t, ht', P, Q, h, ?_⟩
    rw [midpoint_eq h, NyushiMath.eq_vec_iff_fin_two]
    refine ⟨hx', ?_⟩
    rw [ht, hx']
    field_simp
    ring

end Alt.Quadratic

namespace Alt.AMGM

/-- 相加平均と相乗平均の関係：0 ≤ u ≤ 1 のとき，3数 u/2，u/2，1 - u の和は 1 で一定だから
u²(1 - u) = 4·(u/2)·(u/2)·(1 - u) ≤ 4·(1/3)³ = 4/27。等号は u/2 = 1 - u，すなわち u = 2/3 の
ときだけ。 -/
theorem f_lt {u : ℝ} (hu : u ∈ Icc 0 1) (hne : u ≠ 2 / 3) : u ^ 2 * (1 - u) < 4 / 27 := by
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ (![u / 2, u / 2, 1 - u] : Fin 3 → ℝ) i := by
    intro i _
    fin_cases i
    · exact div_nonneg hu.1 zero_le_two
    · exact div_nonneg hu.1 zero_le_two
    · exact sub_nonneg.2 hu.2
  have h := (NyushiMath.prod_lt_sum_div_card_pow_iff Finset.univ_nonempty h0).2
    ⟨0, Finset.mem_univ _, 2, Finset.mem_univ _, fun h ↦ hne (by
      simp only [Matrix.cons_val] at h
      linarith)⟩
  rw [Fin.prod_univ_three, Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin] at h
  simp only [Matrix.cons_val] at h
  rw [show u / 2 + u / 2 + (1 - u) = 1 by ring] at h
  norm_num at h
  linarith

/-- (5) 別解（相加平均と相乗平均の関係）：V = (2/3)π√(u²(1 - u))（u = OM²）の最大を，微分せずに
u²(1 - u) = 4·(u/2)·(u/2)·(1 - u) ≤ 4/27（等号は u = 2/3）で求める。 -/
theorem part5 : maximizers = {√2 / 5, -(√2 / 5)} :=
  maximizers_eq_of_f_lt fun _ hu hne ↦ f_lt hu hne

end Alt.AMGM

end NyushiMath.Keio.Y2026.SciEng.Problem01
