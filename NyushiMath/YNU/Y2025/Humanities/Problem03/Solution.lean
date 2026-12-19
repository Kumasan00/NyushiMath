module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Humanities.Problem03

open Affine MeasureTheory

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C の式：f(x) = x² - x - 2。 -/
def f (x : ℝ) : ℝ := x ^ 2 - x - 2

/-- C 上の点 (t, f(t))。 -/
noncomputable def pt (t : ℝ) : Plane := !₂[t, f t]

/-- 点 R(r, s)。 -/
noncomputable def R (r s : ℝ) : Plane := !₂[r, s]

/-- 点 (t, f(t)) を通る C の接線：その点を通り，方向ベクトルが (1, f'(t)) の直線。 -/
noncomputable def tangent (t : ℝ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' (pt t) (ℝ ∙ !₂[1, deriv f t])

/-- 条件 (i)(ii)：p < q で，ℓ₁ = PR は Q での接線と平行，ℓ₂ = QR は P での接線と平行。 -/
def IsPQ (p q r s : ℝ) : Prop :=
  p < q ∧ line[ℝ, pt p, R r s] ∥ tangent q ∧ line[ℝ, pt q, R r s] ∥ tangent p

/-- 条件 (iii)：ℓ₁（直線 PR）と ℓ₂（直線 QR）は直交する。 -/
def IsPerp (p q r s : ℝ) : Prop :=
  line[ℝ, pt p, R r s].direction ⟂ line[ℝ, pt q, R r s].direction

/-- (3)–(5) の設定：R は C 上になく，P，Q，R は (i)(ii)(iii) を満たし，O，P，Q は一直線上にない。 -/
def Setting (p q r s : ℝ) : Prop :=
  s ≠ f r ∧ IsPQ p q r s ∧ IsPerp p q r s ∧ ¬ Collinear ℝ {(0 : Plane), pt p, pt q}

/-- (3) の対象：(3)–(5) の設定を満たす P，Q，R があるような r 全体。 -/
def rRange : Set ℝ := {r | ∃ p q s, Setting p q r s}

/-- △OPQ の面積 T。 -/
noncomputable def T (p q : ℝ) : ℝ := (volume (convexHull ℝ {(0 : Plane), pt p, pt q})).toReal

/-- (5) の T² を r の関数とみたもの：(1/8)(2r² - 2r + 1)(2r + 3)²（(4) の答えを代入）。 -/
noncomputable def g (r : ℝ) : ℝ := 1 / 8 * (2 * r ^ 2 - 2 * r + 1) * (2 * r + 3) ^ 2

/-- (2)–(5) の設定を満たす p，q，r，s が存在する（たとえば r = 0，s = -1/2，p = -1/√2，
q = 1/√2）。 -/
theorem exists_setting : ∃ p q r s, Setting p q r s := by
  sorry

/-- (1) R が C 上にないとき，(i)(ii) を満たす P，Q があるための条件は s > r² - r - 2 で，
そのとき p = r - √((s - r² + r + 2)/3)，q = r + √((s - r² + r + 2)/3)。 -/
theorem part1 (r s : ℝ) (hR : s ≠ f r) :
    ((∃ p q, IsPQ p q r s) ↔ r ^ 2 - r - 2 < s) ∧
      ∀ p q, IsPQ p q r s →
        p = r - √((s - r ^ 2 + r + 2) / 3) ∧ q = r + √((s - r ^ 2 + r + 2) / 3) := by
  sorry

/-- (2) (i)(ii)(iii) を満たすとき，s = 4r² - 4r - 1/2。 -/
theorem part2 {p q r s : ℝ} (hR : s ≠ f r) (h : IsPQ p q r s) (hperp : IsPerp p q r s) :
    s = 4 * r ^ 2 - 4 * r - 1 / 2 := by
  sorry

/-- (3) r の取りうる値の範囲は r < -3/2 または r > -3/2。 -/
theorem part3 : rRange = {r | r < -3 / 2 ∨ -3 / 2 < r} := by
  sorry

/-- (4) T² = (1/8)(2r² - 2r + 1)(2r + 3)²。 -/
theorem part4 {p q r s : ℝ} (h : Setting p q r s) :
    T p q ^ 2 = 1 / 8 * (2 * r ^ 2 - 2 * r + 1) * (2 * r + 3) ^ 2 := by
  sorry

/-- (5) 定義域を (3) の範囲とするとき，T² が極大となる r は r = -1/(2√2) だけ。 -/
theorem part5 : {r ∈ rRange | IsLocalMaxOn g rRange r} = {-1 / (2 * √2)} := by
  sorry

end NyushiMath.YNU.Y2025.Humanities.Problem03
