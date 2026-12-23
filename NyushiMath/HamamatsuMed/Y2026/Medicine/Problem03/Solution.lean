module

public import Mathlib

/-!
# 浜松医科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2026.Medicine.Problem03

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 条件：a，b，c は互いに異なる正の定数，OA = a，OB = b で，3点 O，A，B はこの順に一直線上に並ぶ。
（点 C の条件 OC = c は，C を動かすので別に書く。） -/
def Setting (a b c : ℝ) (O A B : Space) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ dist O A = a ∧ dist O B = b ∧ Sbtw ℝ O A B

/-- (1) の条件：OC = c を満たす点 C のとり方に関係なく，比 AC/BC は一定の値 r である。 -/
def IsConstRatio (c : ℝ) (O A B : Space) (r : ℝ) : Prop :=
  ∀ C, dist O C = c → dist A C / dist B C = r

/-- (2) の条件：D は線分 OB を 3 : 1 に内分する点で，OD = c，OB : OD = OD : OA。 -/
def IsD (c : ℝ) (O A B D : Space) : Prop :=
  D = AffineMap.lineMap O B (3 / 4 : ℝ) ∧ dist O D = c ∧
    dist O B / dist O D = dist O D / dist O A

/-- 0 < a < b で，c が a，b と異なる正の数なら，条件を満たす点 O，A，B が存在する。 -/
theorem exists_setting {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hbc : b ≠ c)
    (hca : c ≠ a) : ∃ O A B, Setting a b c O A B := by
  sorry

/-- (2) の条件を満たす a，b，c と点 O，A，B，C，D が存在する。 -/
theorem exists_isD :
    ∃ a b c O A B C D, Setting a b c O A B ∧ dist O C = c ∧ IsD c O A B D := by
  sorry

/-- (1) 比 AC/BC が点 C のとり方に関係なく一定となる条件は c² = ab であり，このとき r = √(a/b)。 -/
theorem part1 {a b c : ℝ} {O A B : Space} (h : Setting a b c O A B) :
    ((∃ r, IsConstRatio c O A B r) ↔ c ^ 2 = a * b) ∧
      ∀ r, IsConstRatio c O A B r → r = √(a / b) := by
  sorry

/-- (2) AC/BC = 3/4。 -/
theorem part2 {a b c : ℝ} {O A B C D : Space} (h : Setting a b c O A B) (hC : dist O C = c)
    (hD : IsD c O A B D) : dist A C / dist B C = 3 / 4 := by
  sorry

end NyushiMath.HamamatsuMed.Y2026.Medicine.Problem03
