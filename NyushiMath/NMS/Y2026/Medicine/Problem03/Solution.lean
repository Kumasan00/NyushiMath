module

public import Mathlib

/-!
# 日本医科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.Medicine.Problem03

open Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O。 -/
def O : Plane := !₂[0, 0]

/-- 曲線 C₁: y = 1/x（x > 0）の式の右辺の関数。 -/
noncomputable def f (x : ℝ) : ℝ := 1 / x

/-- C₁ 上の点 P(t, 1/t)（t > 0）における C₁ の接線 L：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の
直線。 -/
noncomputable def L (t : ℝ) : Set Plane := {X | X 1 = deriv f t * (X 0 - t) + f t}

/-- H は O から L に下ろした垂線 OH の足：H は L 上にあり，OH ⊥ L（L 上のどの点 Y についても
OH→ · HY→ = 0）。 -/
def IsH (t : ℝ) (H : Plane) : Prop := H ∈ L t ∧ ∀ Y ∈ L t, inner ℝ (H - O) (Y - H) = 0

/-- 点 P(t, 1/t) が C₁ 上を動く（t が t > 0 の範囲を動く）ときの H の軌跡 C₂。 -/
def C₂ : Set Plane := {H | ∃ t, 0 < t ∧ IsH t H}

/-- 点 (1 - r/√2, 1 - r/√2) を中心とする半径 r の円 C(r)。 -/
noncomputable def C (r : ℝ) : Set Plane := Metric.sphere !₂[1 - r / √2, 1 - r / √2] r

/-- C₂ と C(r) の共有点の個数 N(r)。 -/
noncomputable def N (r : ℝ) : ℕ∞ := (C₂ ∩ C r).encard

/-- t > 0 のとき，O から L に下ろした垂線の足 H はただ1つ存在する。 -/
theorem existsUnique_isH {t : ℝ} (ht : 0 < t) : ∃! H, IsH t H := by
  sorry

/-- 問1 L の方程式は y = -(1/t²)x + 2/t。 -/
theorem part1 (t : ℝ) (ht : 0 < t) : L t = {X | X 1 = -(1 / t ^ 2) * X 0 + 2 / t} := by
  sorry

/-- 問2 H(x(t), y(t)) の座標は x(t) = 2t/(t⁴ + 1)，y(t) = 2t³/(t⁴ + 1)。 -/
theorem part2 (t : ℝ) (ht : 0 < t) (H : Plane) :
    IsH t H ↔ H = !₂[2 * t / (t ^ 4 + 1), 2 * t ^ 3 / (t ^ 4 + 1)] := by
  sorry

/-- 問3 0 < r < √2/2 のとき，C₂ と C(r) の共有点の個数 N(r) は，0 < r ≦ √2/3 ならば 1，
√2/3 < r < √2/2 ならば 3。 -/
theorem part3 (r : ℝ) (hr : 0 < r) (hr' : r < √2 / 2) :
    (r ≤ √2 / 3 → N r = 1) ∧ (√2 / 3 < r → N r = 3) := by
  sorry

end NyushiMath.NMS.Y2026.Medicine.Problem03
