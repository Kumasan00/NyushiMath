module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 医学科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/MedDent/Problem01/README.md)

多面体は座標空間の部分集合（立体）として扱い，その面・辺・頂点は凸集合の言葉
（2次元・1次元の露出面，端点）で定める。各面には目が1つずつ対応するので，
サイコロを n 回投げた結果は，i 回目に出た目に対応する面 F_i を並べた `Fin n → Faces I` で表す。
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.MedDent.Problem01

open Real Pointwise

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- へこみのない多面体：有限個の点の凸包で，内部が空でない（立体である）もの。 -/
def IsConvexPolyhedron (I : Set Space) : Prop :=
  (∃ S : Finset Space, I = convexHull ℝ ↑S) ∧ (interior I).Nonempty

/-- 多面体 I の面：I の露出面のうち2次元のもの。 -/
def Faces (I : Set Space) : Set (Set Space) :=
  {F | IsExposed ℝ I F ∧ Module.finrank ℝ (affineSpan ℝ F).direction = 2}

/-- 多面体 I の辺：I の露出面のうち1次元のもの。 -/
def Edges (I : Set Space) : Set (Set Space) :=
  {e | IsExposed ℝ I e ∧ Module.finrank ℝ (affineSpan ℝ e).direction = 1}

/-- 多面体 I の頂点：I の端点。 -/
def Vertices (I : Set Space) : Set Space := Set.extremePoints ℝ I

/-- 正二十面体：20 個の合同な正三角形の面を持ち，各頂点に 5 つの面が集まるへこみのない多面体。 -/
def IsRegularIcosahedron (I : Set Space) : Prop :=
  IsConvexPolyhedron I ∧ (Faces I).ncard = 20 ∧
    (∃ s : ℝ, ∀ F ∈ Faces I, ∃ a b c : Space,
      F = convexHull ℝ {a, b, c} ∧ dist a b = s ∧ dist b c = s ∧ dist c a = s) ∧
    ∀ v ∈ Vertices I, {F ∈ Faces I | v ∈ F}.ncard = 5

/-- d(A, B)：I の表面上を，A の内部（相対内部）の点から B の内部の点へ，I の頂点を通らずに
移動するとき，横切る（通る点を含む）I の辺の本数の最小値。d(A, A) = 0 とする。 -/
noncomputable def d (I A B : Set Space) : ℕ :=
  if A = B then 0 else
    sInf {k | ∃ a ∈ intrinsicInterior ℝ A, ∃ b ∈ intrinsicInterior ℝ B, ∃ γ : Path a b,
      (∀ t, γ t ∈ frontier I \ Vertices I) ∧ {e ∈ Edges I | ∃ t, γ t ∈ e}.ncard = k}

/-- サイコロ I を n 回投げて，結果（i 回目に出た目に対応する面 F_i の列）が事象 E に入る確率。
すべての目が等しい確率で出るので，面の列はどれも同様に確からしい。 -/
noncomputable def prob (I : Set Space) (n : ℕ) (E : (Fin n → Faces I) → Prop) : ℚ :=
  Nat.card {F : Fin n → Faces I // E F} / Nat.card (Fin n → Faces I)

/-- M：d(F_i, F_j)（1 ≤ i < j ≤ n）の最大値。 -/
noncomputable def M (I : Set Space) {n : ℕ} (F : Fin n → Faces I) : ℕ :=
  sSup {d I (F i) (F j) | (i : Fin n) (j : Fin n) (_ : i < j)}

/-- m：d(F_i, F_j)（1 ≤ i < j ≤ n）の最小値。 -/
noncomputable def m (I : Set Space) {n : ℕ} (F : Fin n → Faces I) : ℕ :=
  sInf {d I (F i) (F j) | (i : Fin n) (j : Fin n) (_ : i < j)}

/-- (2) の P_k：n = 2 のとき d(F₁, F₂) = k となる確率。 -/
noncomputable def P (I : Set Space) (k : ℕ) : ℚ := prob I 2 fun F ↦ d I (F 0) (F 1) = k

/-- I'：I の頂点または辺上の点を通り z 軸に平行な直線と xy 平面の交点全体。 -/
def shadow (I : Set Space) : Set Space :=
  {p | p 2 = 0 ∧ ∃ q, (q ∈ Vertices I ∨ ∃ e ∈ Edges I, q ∈ e) ∧
    ∃ t : ℝ, p = q + t • !₂[0, 0, 1]}

/-- 正二十面体は存在する（以下の主定理の仮定が空でないことの確認）。 -/
theorem exists_isRegularIcosahedron : ∃ I, IsRegularIcosahedron I := by
  sorry

/-- (1) I の1つの面が xy 平面と平行なとき，I' は，外周が正六角形 H₀H₁…H₅ で，その内部に
向きが互いに逆の2つの正三角形 S₀S₂S₄，S₁S₃S₅ が六芒星の形に重なり，各 S_k が外周の隣り合う
3頂点 H_{k-1}, H_k, H_{k+1} と線分で結ばれた図形と相似である。ここで S_k，H_k は xy 平面上の
原点中心・半径 1，(1 + √5)/2 の円周上で偏角 kπ/3 の点（偏角は 2π 周期なので H_{k+5} = H_{k-1}）。 -/
theorem part1 (I : Set Space) (hI : IsRegularIcosahedron I)
    (hF : ∃ F ∈ Faces I, ∃ c : ℝ, ∀ p ∈ F, p 2 = c) :
    let S : ℕ → Space := fun k ↦ !₂[cos (k * π / 3), sin (k * π / 3), 0]
    let H : ℕ → Space := fun k ↦ ((1 + √5) / 2) • S k
    ∃ r > (0 : ℝ), ∃ g : Space ≃ᵢ Space, shadow I = g '' (r • ⋃ k ∈ Finset.range 6,
      (segment ℝ (H k) (H (k + 1)) ∪ segment ℝ (S k) (S (k + 2)) ∪
        segment ℝ (S k) (H (k + 5)) ∪ segment ℝ (S k) (H k) ∪ segment ℝ (S k) (H (k + 1)))) := by
  sorry

/-- (2) P₀ = 1/20，P₁ = 3/20，P₂ = 3/10，P₃ = 3/10，P₄ = 3/20，P₅ = 1/20 で，k ≥ 6 では P_k = 0。 -/
theorem part2 (I : Set Space) (hI : IsRegularIcosahedron I) :
    P I 0 = 1 / 20 ∧ P I 1 = 3 / 20 ∧ P I 2 = 3 / 10 ∧ P I 3 = 3 / 10 ∧ P I 4 = 3 / 20 ∧
      P I 5 = 1 / 20 ∧ ∀ k, 6 ≤ k → P I k = 0 := by
  sorry

/-- (3) n = 3 のとき，M ≥ 3 となる確率は 33/40。 -/
theorem part3 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 3 (fun F ↦ 3 ≤ M I F) = 33 / 40 := by
  sorry

/-- (4) m ≥ 3 となる確率は，n = 3 のとき 3/40，n = 4 のとき 3/2000，n ≥ 5 のとき 0。 -/
theorem part4 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 3 (fun F ↦ 3 ≤ m I F) = 3 / 40 ∧ prob I 4 (fun F ↦ 3 ≤ m I F) = 3 / 2000 ∧
      ∀ n, 5 ≤ n → prob I n (fun F ↦ 3 ≤ m I F) = 0 := by
  sorry

/-- (5) 1 ≤ m ≤ M ≤ 4 となる確率は，n = 10 のとき 9!/10⁹，n ≥ 11 のとき 0。 -/
theorem part5 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 10 (fun F ↦ 1 ≤ m I F ∧ m I F ≤ M I F ∧ M I F ≤ 4) = Nat.factorial 9 / 10 ^ 9 ∧
      ∀ n, 11 ≤ n → prob I n (fun F ↦ 1 ≤ m I F ∧ m I F ≤ M I F ∧ M I F ≤ 4) = 0 := by
  sorry

end NyushiMath.ScienceTokyo.Y2025.MedDent.Problem01
