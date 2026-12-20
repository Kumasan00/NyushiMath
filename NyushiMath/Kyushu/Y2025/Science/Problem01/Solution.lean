module

public import Mathlib
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Vector

/-!
# 九州大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Science.Problem01

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := 0

/-- 点 A(1, 1, -5)，B(-1, -1, 7)，C(1, -1, 3)。 -/
def A : Space := !₂[1, 1, -5]
@[inherit_doc A] def B : Space := !₂[-1, -1, 7]
@[inherit_doc A] def C : Space := !₂[1, -1, 3]

/-- 平面 α：3 点 A，B，C を通る平面。 -/
noncomputable def α : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 点 P を通り α に垂直な直線：P を通り，方向が α の方向の直交補空間であるもの。 -/
noncomputable def perpLine (P : Space) : AffineSubspace ℝ Space :=
  AffineSubspace.mk' P α.directionᗮ

/-- xy 平面：z 座標が 0 の点全体。 -/
def xyPlane : Set Space := {X | X 2 = 0}

/-- 点 Q は，点 P を通り α に垂直な直線と xy 平面との交点。 -/
def IsQ (P Q : Space) : Prop := Q ∈ perpLine P ∧ Q ∈ xyPlane

/-- (2) の対象：点 P(a, b, t) について，t がすべての実数値をとって変化するときの OQ の値全体。 -/
def oqValues (a b : ℝ) : Set ℝ := {d | ∃ t Q, IsQ !₂[a, b, t] Q ∧ dist O Q = d}

/-- A，B，C は同一直線上になく，α は平面である：AB→ = (-2, -2, 12)，AC→ = (0, -2, 8) の外積は
0 でない。 -/
theorem affineIndependent_ABC : AffineIndependent ℝ ![A, B, C] := by
  -- AB→ × AC→ = (8, 16, 4) ≠ 0
  rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_three]
  intro h
  have := congrFun h 0
  simp [cross_apply, A, B, C] at this
  norm_num at this

/-- α の法線ベクトルは (2, 4, 1)：v が α に垂直であることは，v が (2, 4, 1) の実数倍であることと
同値。 -/
theorem mem_orthogonal_direction_iff (v : Space) :
    v ∈ α.directionᗮ ↔ ∃ s : ℝ, v = s • !₂[2, 4, 1] := by
  rw [α, NyushiMath.mem_orthogonal_direction_affineSpan_iff]
  have hAB : inner ℝ (B -ᵥ A) v = -2 * v 0 - 2 * v 1 + 12 * v 2 := by
    simp [A, B, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
    ring
  have hAC : inner ℝ (C -ᵥ A) v = -2 * v 1 + 8 * v 2 := by
    simp [A, C, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
    ring
  rw [hAB, hAC]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨v 2, ?_⟩
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨s, rfl⟩
    simp
    constructor <;> ring

/-- 点 P を通り α に垂直な直線上の点は，実数 s を用いて P + s(2, 4, 1) と表される点である。 -/
theorem mem_perpLine_iff (P Q : Space) :
    Q ∈ perpLine P ↔ ∃ s : ℝ, Q = P + s • !₂[2, 4, 1] := by
  rw [perpLine, AffineSubspace.mem_mk', mem_orthogonal_direction_iff]
  refine exists_congr fun s ↦ ?_
  rw [vsub_eq_sub, sub_eq_iff_eq_add']

/-- (1) 点 P(a, b, t) に対し，Q の座標は (a - 2t, b - 4t, 0)。 -/
theorem part1 (a b t : ℝ) (Q : Space) :
    IsQ !₂[a, b, t] Q ↔ Q = !₂[a - 2 * t, b - 4 * t, 0] := by
  rw [IsQ, mem_perpLine_iff, xyPlane, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨s, rfl⟩, hz⟩
    -- z 座標 t + s = 0 より s = -t
    have hs : s = -t := by
      simp at hz
      linarith
    subst hs
    ext i
    fin_cases i <;> simp <;> ring
  · rintro rfl
    refine ⟨⟨-t, ?_⟩, by simp⟩
    ext i
    fin_cases i <;> simp <;> ring

/-- OQ = √((a - 2t)² + (b - 4t)²)。 -/
theorem dist_O_Q (a b t : ℝ) :
    dist O !₂[a - 2 * t, b - 4 * t, 0] = √((a - 2 * t) ^ 2 + (b - 4 * t) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [O, Fin.sum_univ_three]

/-- 平方完成：(a - 2t)² + (b - 4t)² = 20(t - (a + 2b)/10)² + (2a - b)²/5。 -/
theorem sq_add_sq_eq (a b t : ℝ) :
    (a - 2 * t) ^ 2 + (b - 4 * t) ^ 2 = 20 * (t - (a + 2 * b) / 10) ^ 2 + (2 * a - b) ^ 2 / 5 := by
  ring

/-- OQ の最小値は √((2a - b)²/5)（t = (a + 2b)/10 のとき）。 -/
theorem isLeast_oqValues (a b : ℝ) : IsLeast (oqValues a b) √((2 * a - b) ^ 2 / 5) := by
  constructor
  · refine ⟨(a + 2 * b) / 10, _, (part1 a b _ _).2 rfl, ?_⟩
    rw [dist_O_Q, sq_add_sq_eq]
    congr 1
    ring
  · rintro d ⟨t, Q, hQ, rfl⟩
    rw [(part1 a b t Q).1 hQ, dist_O_Q, sq_add_sq_eq]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (t - (a + 2 * b) / 10)]

/-- t が変化するときの OQ には最小値がある。 -/
theorem exists_isLeast_oqValues (a b : ℝ) : ∃ m, IsLeast (oqValues a b) m := by
  exact ⟨_, isLeast_oqValues a b⟩

/-- (2) t がすべての実数値をとって変化するときの OQ の最小値が 1 以下となる条件は
-√5 ≤ 2a - b ≤ √5。 -/
theorem part2 (a b : ℝ) :
    (∃ m, IsLeast (oqValues a b) m ∧ m ≤ 1) ↔ -√5 ≤ 2 * a - b ∧ 2 * a - b ≤ √5 := by
  have hmin := isLeast_oqValues a b
  -- 最小値 √((2a - b)²/5) ≤ 1 ⟺ (2a - b)² ≤ 5 ⟺ |2a - b| ≤ √5
  have key : √((2 * a - b) ^ 2 / 5) ≤ 1 ↔ -√5 ≤ 2 * a - b ∧ 2 * a - b ≤ √5 := by
    rw [Real.sqrt_le_one, div_le_one (by norm_num), ← abs_le,
      Real.le_sqrt (abs_nonneg _) (by norm_num), sq_abs]
  rw [← key]
  constructor
  · rintro ⟨m, hm, hm1⟩
    rwa [hm.unique hmin] at hm1
  · intro h
    exact ⟨_, hmin, h⟩

namespace Alt.PointLineDistance

/-- 点 Q(a - 2t, b - 4t, 0) は，xy 平面上の直線 2x - y - (2a - b) = 0 上にある。 -/
theorem mem_line (a b t : ℝ) :
    (!₂[a - 2 * t, b - 4 * t] : EuclideanSpace ℝ (Fin 2)) ∈
      {X : EuclideanSpace ℝ (Fin 2) | 2 * X 0 + -1 * X 1 + -(2 * a - b) = 0} := by
  simp only [Set.mem_ofPred_eq]
  simp
  ring

/-- xy 平面上の点 Q(x, y, 0) について，OQ は座標平面での原点と (x, y) の距離に等しい。 -/
theorem dist_O_eq (x y : ℝ) :
    dist O (!₂[x, y, 0] : Space) = dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[x, y] := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp [O, Fin.sum_univ_three, Fin.sum_univ_two]

/-- 点と直線の距離の公式より，原点と直線 2x - y - (2a - b) = 0 の距離は |2a - b|/√5。 -/
theorem infDist_line_eq (a b : ℝ) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
        {X : EuclideanSpace ℝ (Fin 2) | 2 * X 0 + -1 * X 1 + -(2 * a - b) = 0} =
      |2 * a - b| / √5 := by
  rw [NyushiMath.infDist_line _ (Or.inl two_ne_zero)]
  norm_num [abs_sub_comm]

/-- OQ の最小値は |2a - b|/√5：Q は直線 2x - y = 2a - b 上を動くので OQ はこの距離以上で，
t = (a + 2b)/10 のとき（Q が O から直線に下ろした垂線の足のとき）等号が成り立つ。 -/
theorem isLeast_oqValues (a b : ℝ) : IsLeast (oqValues a b) (|2 * a - b| / √5) := by
  constructor
  · refine ⟨(a + 2 * b) / 10, _, (part1 a b _ _).2 rfl, ?_⟩
    have h : (a - 2 * ((a + 2 * b) / 10)) ^ 2 + (b - 4 * ((a + 2 * b) / 10)) ^ 2 =
        (|2 * a - b| / √5) ^ 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
      ring
    rw [dist_O_Q, h, Real.sqrt_sq (by positivity)]
  · rintro d ⟨t, Q, hQ, rfl⟩
    rw [(part1 a b t Q).1 hQ, dist_O_eq, ← infDist_line_eq]
    exact Metric.infDist_le_dist_of_mem (mem_line a b t)

/-- (2) 別解（点と直線の距離）：t がすべての実数値をとって変化するときの OQ の最小値が 1 以下と
なる条件は -√5 ≤ 2a - b ≤ √5。 -/
theorem part2 (a b : ℝ) :
    (∃ m, IsLeast (oqValues a b) m ∧ m ≤ 1) ↔ -√5 ≤ 2 * a - b ∧ 2 * a - b ≤ √5 := by
  have hmin := isLeast_oqValues a b
  have key : |2 * a - b| / √5 ≤ 1 ↔ -√5 ≤ 2 * a - b ∧ 2 * a - b ≤ √5 := by
    rw [div_le_one (by positivity), abs_le]
  rw [← key]
  constructor
  · rintro ⟨m, hm, hm1⟩
    rwa [hm.unique hmin] at hm1
  · intro h
    exact ⟨_, hmin, h⟩

end Alt.PointLineDistance

end NyushiMath.Kyushu.Y2025.Science.Problem01
