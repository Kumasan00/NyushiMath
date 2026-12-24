module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Medicine/Problem04/README.md)

正方形 S，立方体 T に共通の「頂点」「辺」は，次元 n を変数にしてまとめて定める（n = 2 が S，
n = 3 が T）。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Medicine.Problem04

open EuclideanGeometry Real Set

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- V は正方形 S：0 ≤ x ≤ 1，0 ≤ y ≤ 1（n = 2）・立方体 T：0 ≤ x ≤ 1，0 ≤ y ≤ 1，0 ≤ z ≤ 1
（n = 3）の頂点：座標がすべて 0 か 1。 -/
def IsVertex {n : ℕ} (V : EuclideanSpace ℝ (Fin n)) : Prop := ∀ j, V j = 0 ∨ V j = 1

/-- 線分 AB は正方形 S（n = 2）・立方体 T（n = 3）の辺：A，B は頂点で，座標がちょうど1つだけ異なる。 -/
def IsEdge {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsVertex A ∧ IsVertex B ∧ ∃! j, A j ≠ B j

/-- 点 X は正方形 S（n = 2）・立方体 T（n = 3）の辺上（両端を含む）にある。 -/
def OnEdge {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ A B, IsEdge A B ∧ X ∈ segment ℝ A B

/-! ### (1) の設定 -/

/-- (1) の5点 P₀(0, 0)，P₁(p₁, 1)，P₂(1, q₂)，P₃(p, 0)，P₄(p₄, q₄)。 -/
def P (p₁ q₂ p p₄ q₄ : ℝ) : Fin 5 → Plane :=
  ![!₂[0, 0], !₂[p₁, 1], !₂[1, q₂], !₂[p, 0], !₂[p₄, q₄]]

/-- (1) の条件（X = P_{i-1}，Y = P_i，Z = P_{i+1}）：Y は S の頂点でなく，Y を通る S の辺を線分 AB と
表すとき（A，B の付け方は適当に選ぶ），∠XYA = ∠ZYB，0° < ∠XYA < 90°。 -/
def Reflects₂ (X Y Z : Plane) : Prop :=
  ¬ IsVertex Y ∧ ∃ A B, IsEdge A B ∧ Y ∈ segment ℝ A B ∧
    ∠ X Y A = ∠ Z Y B ∧ 0 < ∠ X Y A ∧ ∠ X Y A < π / 2

/-- (1) の設定：P₀，…，P₄ は S の辺上の異なる5点で，i = 1, 2, 3 に対して条件を満たす。 -/
def Setting₂ (p₁ q₂ p p₄ q₄ : ℝ) : Prop :=
  let P := P p₁ q₂ p p₄ q₄
  Function.Injective P ∧ (∀ i, OnEdge (P i)) ∧
    Reflects₂ (P 0) (P 1) (P 2) ∧ Reflects₂ (P 1) (P 2) (P 3) ∧ Reflects₂ (P 2) (P 3) (P 4)

/-! ### (2) の設定 -/

/-- 立方体 T：0 ≤ x ≤ 1，0 ≤ y ≤ 1，0 ≤ z ≤ 1。 -/
def T : Set Space := {X | X 0 ∈ Icc 0 1 ∧ X 1 ∈ Icc 0 1 ∧ X 2 ∈ Icc 0 1}

/-- F は立方体 T の面：T のうち，1つの座標が 0 の部分か，1 の部分。 -/
def IsFace (F : Set Space) : Prop :=
  ∃ j, F = {X ∈ T | X j = 0} ∨ F = {X ∈ T | X j = 1}

/-- (2) の5点 Q₀(0, 0, 0)，Q₁(a₁, b₁, 1)，Q₂(a₂, 1, c₂)，Q₃(a, b, 0)，Q₄(a₄, b₄, c₄)。 -/
def Q (a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ) : Fin 5 → Space :=
  ![!₂[0, 0, 0], !₂[a₁, b₁, 1], !₂[a₂, 1, c₂], !₂[a, b, 0], !₂[a₄, b₄, c₄]]

/-- 2平面 α，β は直交する：なす角が 90° である。すなわち，交線 OD 上の点 O を通り交線に垂直な直線を，
α 上に OA，β 上に OB と引くと，∠AOB = 90°。 -/
def PlanesPerp (α β : AffineSubspace ℝ Space) : Prop :=
  ∃ O D A B, O ∈ α ∧ O ∈ β ∧ D ∈ α ∧ D ∈ β ∧ A ∈ α ∧ B ∈ β ∧ D ≠ O ∧ A ≠ O ∧ B ≠ O ∧
    ∠ A O D = π / 2 ∧ ∠ B O D = π / 2 ∧ ∠ A O B = π / 2

/-- (2) の条件（X = Q_{i-1}，Y = Q_i，Z = Q_{i+1}）：Y は T の頂点でなく，T の辺上にもない。
3点 X，Y，Z は平面を定め（同一直線上にない），Y を含む T の面 F はその平面と直交する。F とその平面が
共有する線分を CD と表すとき（C，D の付け方は適当に選ぶ），∠XYC = ∠ZYD，0° < ∠XYC < 90°。 -/
def Reflects₃ (X Y Z : Space) : Prop :=
  ¬ IsVertex Y ∧ ¬ OnEdge Y ∧ AffineIndependent ℝ ![X, Y, Z] ∧
    ∃ F, IsFace F ∧ Y ∈ F ∧ PlanesPerp (affineSpan ℝ F) (affineSpan ℝ {X, Y, Z}) ∧
      ∃ C D, C ≠ D ∧ F ∩ affineSpan ℝ {X, Y, Z} = segment ℝ C D ∧
        ∠ X Y C = ∠ Z Y D ∧ 0 < ∠ X Y C ∧ ∠ X Y C < π / 2

/-- (2) の設定：Q₀，…，Q₄ は T の面上の異なる5点で，i = 1, 2, 3 に対して条件を満たす。 -/
def Setting₃ (a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ) : Prop :=
  let Q := Q a₁ b₁ a₂ c₂ a b a₄ b₄ c₄
  Function.Injective Q ∧ (∀ i, ∃ F, IsFace F ∧ Q i ∈ F) ∧
    Reflects₃ (Q 0) (Q 1) (Q 2) ∧ Reflects₃ (Q 1) (Q 2) (Q 3) ∧ Reflects₃ (Q 2) (Q 3) (Q 4)

/-! ### 設定を満たす配置の存在 -/

/-- 0 < p < 1 ならば，(1) の設定を満たす5点が存在する。 -/
theorem exists_setting₂ {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ p₁ q₂ p₄ q₄, Setting₂ p₁ q₂ p p₄ q₄ := by
  sorry

/-- 0 < a < 1，0 < b < 1 ならば，(2) の設定を満たす5点が存在する。 -/
theorem exists_setting₃ {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    ∃ a₁ b₁ a₂ c₂ a₄ b₄ c₄, Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ := by
  sorry

/-! ### 主定理 -/

/-- (1) (あ) p₁ = (2 - p)/2，(い) q₂ = 2(1 - p)/(2 - p)。(う)(え) 0 < p ≤ 2/3 のとき
(p₄, q₄) = (0, 2p/(2 - p))，(う)(お) 2/3 ≤ p < 1 のとき (p₄, q₄) = ((3p - 2)/2, 1)。 -/
theorem part1 {p₁ q₂ p p₄ q₄ : ℝ} (h : Setting₂ p₁ q₂ p p₄ q₄) :
    p₁ = (2 - p) / 2 ∧ q₂ = 2 * (1 - p) / (2 - p) ∧
      (p ∈ Ioc 0 (2 / 3) → (p₄, q₄) = (0, 2 * p / (2 - p))) ∧
      (p ∈ Ico (2 / 3) 1 → (p₄, q₄) = ((3 * p - 2) / 2, 1)) := by
  sorry

/-- (2)(i) (か) 2点 (0, 0, 0)，(a₁, b₁, 0) を通る直線と平面 y = 1 の交点は (a₁/b₁, 1, 0) で，
a₂ = a₁/b₁。 -/
theorem part2_1 {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    (line[ℝ, (!₂[0, 0, 0] : Space), !₂[a₁, b₁, 0]] : Set Space) ∩ {X | X 1 = 1} =
        {!₂[a₁ / b₁, 1, 0]} ∧
      a₂ = a₁ / b₁ := by
  sorry

/-- (2)(ii) (き) a₁ = a/2，(く) b₁ = (2 - b)/2，(け) a₂ = a/(2 - b)，(こ) c₂ = 2(1 - b)/(2 - b)。
(さ)(し) a₄ = 1，b₄ = 0 となる必要十分条件は 2/3 ≤ a < 1 かつ b = 2(1 - a) で，このとき
(す) c₄ = 2(1 - a)/a。(せ)(そ) 0 < a ≤ 2/3 かつ 2/3 ≤ b < 1 のとき
(a₄, b₄, c₄) = (3a/2, (3b - 2)/2, 1)。 -/
theorem part2_2 {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    a₁ = a / 2 ∧ b₁ = (2 - b) / 2 ∧ a₂ = a / (2 - b) ∧ c₂ = 2 * (1 - b) / (2 - b) ∧
      (a₄ = 1 ∧ b₄ = 0 ↔ a ∈ Ico (2 / 3) 1 ∧ b = 2 * (1 - a)) ∧
      (a ∈ Ico (2 / 3) 1 ∧ b = 2 * (1 - a) → c₄ = 2 * (1 - a) / a) ∧
      (a ∈ Ioc 0 (2 / 3) ∧ b ∈ Ico (2 / 3) 1 →
        (a₄, b₄, c₄) = (3 * a / 2, (3 * b - 2) / 2, 1)) := by
  sorry

end NyushiMath.Keio.Y2025.Medicine.Problem04
