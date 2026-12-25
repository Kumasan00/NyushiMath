module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/Medicine/Problem03/README.md)

複素数平面上の点を，それを表す複素数（`ℂ` の元）と同一視する。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.Medicine.Problem03

open Complex

/-- 点 A(1)。 -/
def A : ℂ := 1

/-- 点 B(2 + i)。 -/
def B : ℂ := 2 + I

/-- 点 C(1 + bi)。 -/
def C (b : ℝ) : ℂ := 1 + b * I

/-- 点 D(-2 - i)。 -/
def D : ℂ := -2 - I

/-- 線分 AB の垂直二等分線 ℓ₁（A，B から等距離にある点の全体）。 -/
def ℓ₁ : Set ℂ := {z | dist z A = dist z B}

/-- 線分 BD の垂直二等分線 ℓ₂（B，D から等距離にある点の全体）。 -/
def ℓ₂ : Set ℂ := {z | dist z B = dist z D}

/-- 点 E(α) の条件：線分 AC と線分 BD の交点である。 -/
def IsE (b : ℝ) (α : ℂ) : Prop := α ∈ segment ℝ A (C b) ∩ segment ℝ B D

/-- 点 F(β) の条件：ℓ₁ と ℓ₂ の交点である。 -/
def IsF (β : ℂ) : Prop := β ∈ ℓ₁ ∩ ℓ₂

/-- S は2点 P，Q を焦点とする楕円である：S は P，Q からの距離の和が一定値 k（k は焦点間の距離 PQ より
大きい）である点の全体。 -/
def IsEllipse (P Q : ℂ) (S : Set ℂ) : Prop :=
  ∃ k : ℝ, dist P Q < k ∧ S = {z | dist z P + dist z Q = k}

/-- b > 5 のとき，線分 AC と線分 BD の交点 E がただ1つ存在する。 -/
theorem existsUnique_isE {b : ℝ} (hb : 5 < b) : ∃! α, IsE b α := by
  sorry

/-- ℓ₁ と ℓ₂ の交点 F がただ1つ存在する。 -/
theorem existsUnique_isF : ∃! β, IsF β := by
  sorry

/-- (1) 点 E を表す複素数は α = 1 + (1/2)i，点 F を表す複素数は β = -2 + 4i。 -/
theorem part1 {b : ℝ} (hb : 5 < b) {α β : ℂ} (hE : IsE b α) (hF : IsF β) :
    α = 1 + 1 / 2 * I ∧ β = -2 + 4 * I := by
  sorry

/-- (2) b > 5 を満たすどの b についても，2点 A，B を焦点とする楕円で，点 C と点 D の両方を通るものは
存在しない。 -/
theorem part2 {b : ℝ} (hb : 5 < b) : ¬∃ S, IsEllipse A B S ∧ C b ∈ S ∧ D ∈ S := by
  sorry

end NyushiMath.OMPU.Y2026.Medicine.Problem03
