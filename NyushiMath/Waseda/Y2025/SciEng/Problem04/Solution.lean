module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 基幹・創造・先進理工学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SciEng/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SciEng.Problem04

open MeasureTheory Metric

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 中心 A，半径 a の球面と中心 B，半径 b の球面が外接する：共有点がただ1つで，互いに他方の外側に
ある（2つの球面の内部が共有点をもたない）。 -/
def ExternallyTangent (A : Space) (a : ℝ) (B : Space) (b : ℝ) : Prop :=
  (sphere A a ∩ sphere B b).encard = 1 ∧ Disjoint (ball A a) (ball B b)

/-- 原点 O を中心とする半径 r の球面 S と，P₁，P₂，P₃ を中心とする半径 1，2，3 の球面 S₁，S₂，S₃ の
うち，どの2つも互いに外接する。 -/
def PairwiseTangent (r : ℝ) (P₁ P₂ P₃ : Space) : Prop :=
  ExternallyTangent 0 r P₁ 1 ∧ ExternallyTangent 0 r P₂ 2 ∧ ExternallyTangent 0 r P₃ 3 ∧
    ExternallyTangent P₁ 1 P₂ 2 ∧ ExternallyTangent P₂ 2 P₃ 3 ∧ ExternallyTangent P₃ 3 P₁ 1

/-- T₁，T₂，T₃ は，球面 S が球面 S₁，S₂，S₃ と接する点（S と S₁，S₂，S₃ それぞれとのただ1つの
共有点）。 -/
def IsContact (r : ℝ) (P₁ P₂ P₃ T₁ T₂ T₃ : Space) : Prop :=
  sphere 0 r ∩ sphere P₁ 1 = {T₁} ∧ sphere 0 r ∩ sphere P₂ 2 = {T₂} ∧
    sphere 0 r ∩ sphere P₃ 3 = {T₃}

/-- 点 Q は OQ→ = (1/4)(OP₁→ + OP₂→ + OP₃→) により定まる（O は原点）。 -/
def IsQ (P₁ P₂ P₃ Q : Space) : Prop := Q = (1 / 4 : ℝ) • (P₁ + P₂ + P₃)

/-- 問題の設定：半径 r は正で，4つの球面 S，S₁，S₂，S₃ はどの2つも互いに外接し，O，P₁，P₂，P₃ は
同一平面上になく，S が S₁，S₂，S₃ と接する3点 T₁，T₂，T₃ と点 Q は同一平面上にある。 -/
def Setting (r : ℝ) (P₁ P₂ P₃ T₁ T₂ T₃ Q : Space) : Prop :=
  0 < r ∧ PairwiseTangent r P₁ P₂ P₃ ∧ ¬ Coplanar ℝ ({0, P₁, P₂, P₃} : Set Space) ∧
    IsContact r P₁ P₂ P₃ T₁ T₂ T₃ ∧ IsQ P₁ P₂ P₃ Q ∧ Coplanar ℝ ({T₁, T₂, T₃, Q} : Set Space)

/-- 四面体 OP₁P₂P₃（4点 O，P₁，P₂，P₃ の凸包）の体積。 -/
noncomputable def tetraVolume (P₁ P₂ P₃ : Space) : ℝ :=
  (volume (convexHull ℝ ({0, P₁, P₂, P₃} : Set Space))).toReal

/-- 問題の設定を満たすものが存在する：r = 6，P₁(1, 2, 2√11)，P₂(4, 2, 2√11)，P₃(1, 6, 2√11)，
T₁ = (6/7)P₁，T₂ = (3/4)P₂，T₃ = (2/3)P₃，Q(3/2, 5/2, 3√11/2)。 -/
theorem exists_setting : ∃ r P₁ P₂ P₃ T₁ T₂ T₃ Q, Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q := by
  sorry

/-- (1) r = 6 である。 -/
theorem part1 {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space} (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    r = 6 := by
  sorry

/-- (2) 四面体 OP₁P₂P₃ の体積は 4√11 である。 -/
theorem part2 {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space} (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    tetraVolume P₁ P₂ P₃ = 4 * √11 := by
  sorry

end NyushiMath.Waseda.Y2025.SciEng.Problem04
