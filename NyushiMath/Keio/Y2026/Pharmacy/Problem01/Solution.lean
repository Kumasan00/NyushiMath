module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 薬学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Pharmacy/Problem01/README.md)

(1) の玉はすべて区別し，初期状態で箱 A に入っている 5 個を `.inl i`，箱 B に入っている 7 個を `.inr i` で
表す。どちらの箱も i = 0，1，2 が赤玉，残りが白玉。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Pharmacy.Problem01

open MeasureTheory
open scoped Affine

/-! ### (1) の設定 -/

/-- 玉：初期状態で A に入っている 5 個（`.inl i`）と，B に入っている 7 個（`.inr i`）。 -/
abbrev Ball := Fin 5 ⊕ Fin 7

/-- 初期状態で箱 A に入っている玉。 -/
def boxA : Finset Ball := {x | x.isLeft}

/-- 初期状態で箱 B に入っている玉。 -/
def boxB : Finset Ball := {x | x.isRight}

/-- 赤玉：A の 5 個のうち 3 個と，B の 7 個のうち 3 個（残りの 2 個と 4 個は白玉）。 -/
def redBalls : Finset Ball := Finset.disjSum {0, 1, 2} {0, 1, 2}

/-- (i) の起こりうる結果 (a, b) の全体：A から玉 a を，B から玉 b を取り出して C に入れる。 -/
def outcomes₁ : Finset (Ball × Ball) := boxA ×ˢ boxB

/-- (i) の操作の後に C に入っている玉。 -/
def boxC₁ (a b : Ball) : Finset Ball := {a, b}

/-- (ii) の起こりうる結果 (a, b, b', c) の全体：(i) の操作に続けて，B に残っている玉から b' を，C に
入っている玉から c を同時に取り出して交換する。 -/
def outcomes₂ : Finset (Ball × Ball × Ball × Ball) :=
  {(a, b, b', c) | (a, b) ∈ outcomes₁ ∧ b' ∈ boxB.erase b ∧ c ∈ boxC₁ a b}

/-- (ii) の操作の後に C に入っている玉：c を取り出し，b' を入れる。 -/
def boxC₂ (a b b' c : Ball) : Finset Ball := insert b' ((boxC₁ a b).erase c)

/-- 起こりうる結果の全体を Ω（どの結果も同様に確からしい）とするときの，事象 E の確率。 -/
def prob {α : Type*} (Ω : Finset α) (E : α → Prop) [DecidablePred E] : ℚ :=
  (Ω.filter E).card / Ω.card

/-! ### (2) の設定 -/

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- (2) の設定：OA = OB = 1 の三角形 OAB（3 点は同一直線上にない）と 0 < p < 1 について，C は辺 OA 上の
OC : CA = p : (1 - p) を満たす点，D は辺 OB 上の OD : DB = (1 - p) : p を満たす点，E は線分 AD と BC の
交点，F は直線 OE と辺 AB の交点。 -/
def Setting₂ (p : ℝ) (O A B C D E F : Plane) : Prop :=
  AffineIndependent ℝ ![O, A, B] ∧ dist O A = 1 ∧ dist O B = 1 ∧ 0 < p ∧ p < 1 ∧
    (C ∈ segment ℝ O A ∧ dist O C * (1 - p) = dist C A * p) ∧
    (D ∈ segment ℝ O B ∧ dist O D * p = dist D B * (1 - p)) ∧
    (E ∈ segment ℝ A D ∧ E ∈ segment ℝ B C) ∧
    (F ∈ line[ℝ, O, E] ∧ F ∈ segment ℝ A B)

/-- (2) の設定を満たす点が存在する（0 < p < 1 と ∠AOB の大きさ θ は任意にとれる）。 -/
theorem exists_setting₂ {p θ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ∃ O A B C D E F, Setting₂ p O A B C D E F ∧ EuclideanGeometry.angle A O B = θ := by
  sorry

/-! ### (3) の設定 -/

/-- 数列 {a_n}（n ≧ 1）の条件：a₁ = 1/2，n ≧ 2 のとき a_n / a_{n-1} = n / ((n + 1)(n - 1))。 -/
def IsSeq (a : ℕ → ℝ) : Prop :=
  a 1 = 1 / 2 ∧ ∀ n : ℕ, 2 ≤ n → a n / a (n - 1) = n / ((n + 1) * (n - 1))

/-- 条件を満たす数列 {a_n} が存在する。 -/
theorem exists_isSeq : ∃ a, IsSeq a := by
  sorry

/-! ### (4) の設定 -/

/-- 放物線 C の式 ax²。 -/
def f (a x : ℝ) : ℝ := a * x ^ 2

/-- 放物線 C：y = ax²。 -/
def parabola (a : ℝ) : Set Plane := {q | q 1 = f a (q 0)}

/-- y 軸。 -/
noncomputable def yAxis : AffineSubspace ℝ Plane := line[ℝ, !₂[0, 0], !₂[0, 1]]

/-- 直線 l：y = b。 -/
def l (b : ℝ) : Set Plane := {q | q 1 = b}

/-- 放物線 C 上の点 Q における C の接線：Q を通り，傾きが Q の x 座標での微分係数の直線。 -/
def tangent (a : ℝ) (Q : Plane) : Set Plane := {q | q 1 - Q 1 = deriv (f a) (Q 0) * (q 0 - Q 0)}

/-- (4) の設定：a，b は正の定数，p ≠ 0，b > ap²。P は l 上の点 (p, b)，Q は直線 PQ が y 軸と平行となる
C 上の点，S，T は Q における C の接線 m と，y 軸，直線 l それぞれとの交点。 -/
def Setting₄ (a b p : ℝ) (P Q S T : Plane) : Prop :=
  0 < a ∧ 0 < b ∧ p ≠ 0 ∧ b > a * p ^ 2 ∧ P = !₂[p, b] ∧
    (Q ∈ parabola a ∧ line[ℝ, P, Q] ∥ yAxis) ∧
    (S ∈ tangent a Q ∧ S ∈ yAxis) ∧ (T ∈ tangent a Q ∧ T ∈ l b)

/-- (4) の設定を満たす点 P，Q，S，T が存在する。 -/
theorem exists_setting₄ {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p ≠ 0) (h : b > a * p ^ 2) :
    ∃ P Q S T, Setting₄ a b p P Q S T := by
  sorry

/-- (4) (ii) の点 R の条件：R は y 軸の正の部分にあり，∠RQS = ∠PQT。 -/
def IsR (P Q S T R : Plane) : Prop :=
  (R ∈ yAxis ∧ 0 < R 1) ∧ EuclideanGeometry.angle R Q S = EuclideanGeometry.angle P Q T

/-! ### (5) の設定 -/

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 1 つの頂点 V から出る 3 辺のベクトルを u₀，u₁，u₂ とする立方体の頂点：V に，添字の集合 s に属する
u_i を加えた点（s は 8 通り）。 -/
def vertex (V : Space) (u : Fin 3 → Space) (s : Finset (Fin 3)) : Space := V + ∑ i ∈ s, u i

/-- u₀，u₁，u₂ は 1 辺の長さが 2 の立方体の 3 辺のベクトル：長さが 2 で，互いに垂直。 -/
def IsCubeEdges (u : Fin 3 → Space) : Prop :=
  (∀ i, ‖u i‖ = 2) ∧ ∀ i j, i ≠ j → inner ℝ (u i) (u j) = 0

/-- 立方体 T：8 頂点の凸包。 -/
def cube (V : Space) (u : Fin 3 → Space) : Set Space := convexHull ℝ (Set.range (vertex V u))

/-- 立方体 T の 12 本の辺：u_i だけ離れた 2 頂点を結ぶ線分。 -/
def edges (V : Space) (u : Fin 3 → Space) : Set (Set Space) :=
  {e | ∃ i s, i ∉ s ∧ e = segment ℝ (vertex V u s) (vertex V u (insert i s))}

/-- 立方体 T の 6 つの面：各 i について，u_i を加えない 4 頂点を頂点とする正方形と，u_i を加えた 4 頂点を
頂点とする正方形。 -/
def faces (V : Space) (u : Fin 3 → Space) : Set (Set Space) :=
  {K | ∃ i, K = convexHull ℝ (vertex V u '' {s | i ∉ s}) ∨
    K = convexHull ℝ (vertex V u '' {s | i ∈ s})}

/-- 球面 S が辺（面）K に接する：K を含む直線（平面）と S の共有点がただ 1 つで，それが K 上にある。 -/
def Touches (S K : Set Space) : Prop := ∃ P ∈ K, (affineSpan ℝ K : Set Space) ∩ S = {P}

/-- (5) (i) 中心 c，半径 r の球 S が立方体 T に内接する：S が T の 6 つの面すべてに接する。 -/
def IsInscribed (V : Space) (u : Fin 3 → Space) (c : Space) (r : ℝ) : Prop :=
  ∀ K ∈ faces V u, Touches (Metric.sphere c r) K

/-- (5) (ii) 中心 c，半径 r の球 S が立方体 T に外接する：S が T の 8 頂点すべてを通る。 -/
def IsCircumscribed (V : Space) (u : Fin 3 → Space) (c : Space) (r : ℝ) : Prop :=
  ∀ s, vertex V u s ∈ Metric.sphere c r

/-- (5) (iii) 中心 c，半径 r の球 S が立方体 T の 12 辺すべてに接する。 -/
def TouchesEdges (V : Space) (u : Fin 3 → Space) (c : Space) (r : ℝ) : Prop :=
  ∀ e ∈ edges V u, Touches (Metric.sphere c r) e

/-- 1 辺の長さが 2 の立方体が存在する。 -/
theorem exists_isCubeEdges : ∃ u, IsCubeEdges u := by
  sorry

/-! ### 主定理 -/

/-- (1) (i) (ア) C の中に赤玉が少なくとも 1 個入る確率は 27/35。 -/
theorem part1_1 : prob outcomes₁ (fun (a, b) ↦ 1 ≤ (boxC₁ a b ∩ redBalls).card) = 27 / 35 := by
  sorry

/-- (1) (ii) (イ) C の中に赤玉が 2 個入る確率は 1/5。 -/
theorem part1_2 :
    prob outcomes₂ (fun (a, b, b', c) ↦ (boxC₂ a b b' c ∩ redBalls).card = 2) = 1 / 5 := by
  sorry

/-- (2) (i) (ウ) OE→ = (p²/(1 - p + p²)) OA→ + ((1 - p)²/(1 - p + p²)) OB→。 -/
theorem part2_1 {p : ℝ} {O A B C D E F : Plane} (h : Setting₂ p O A B C D E F) :
    E - O = (p ^ 2 / (1 - p + p ^ 2)) • (A - O) + ((1 - p) ^ 2 / (1 - p + p ^ 2)) • (B - O) := by
  sorry

/-- (2) (ii) AF : FB = 9 : 4，OE→・OB→ = 1/2 であるのは，(エ) p = 2/5，(オ) cos∠AOB = 1/8 のとき。 -/
theorem part2_2 {p : ℝ} {O A B C D E F : Plane} (h : Setting₂ p O A B C D E F) :
    (dist A F * 4 = dist F B * 9 ∧ inner ℝ (E - O) (B - O) = 1 / 2) ↔
      p = 2 / 5 ∧ Real.cos (EuclideanGeometry.angle A O B) = 1 / 8 := by
  sorry

/-- (3) (i) (カ) a₃ = 1/8，(キ) n ≧ 6 のとき
a_n = a_{n-5} / ((n + 1)(n - 1)(n - 2)(n - 3)(n - 5))。 -/
theorem part3_1 {a : ℕ → ℝ} (ha : IsSeq a) :
    a 3 = 1 / 8 ∧ ∀ n : ℕ, 6 ≤ n →
      a n = a (n - 5) / ((n + 1) * (n - 1) * (n - 2) * (n - 3) * (n - 5)) := by
  sorry

/-- (3) (ii) (ク) a_n = n/(n + 1)!，(ケ) a₁ + a₂ + … + a_n = 1 - 1/(n + 1)!。 -/
theorem part3_2 {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = n / (n + 1).factorial ∧
      ∑ k ∈ Finset.Icc 1 n, a k = 1 - 1 / (n + 1).factorial := by
  sorry

/-- (4) (i) (コ) 接線 m の方程式は y = 2apx - ap²。 -/
theorem part4_1 {a b p : ℝ} {P Q S T : Plane} (h : Setting₄ a b p P Q S T) :
    tangent a Q = {q | q 1 = 2 * a * p * q 0 - a * p ^ 2} := by
  sorry

/-- (4) (ii) (サ) 点 R の座標は (0, 1/(4a))。 -/
theorem part4_2 {a b p : ℝ} {P Q S T : Plane} (h : Setting₄ a b p P Q S T) (R : Plane) :
    IsR P Q S T R ↔ R = !₂[0, 1 / (4 * a)] := by
  sorry

/-- (5) (i) (シ) 球 S が立方体 T に内接するとき r = 1。 -/
theorem part5_1 (V : Space) {u : Fin 3 → Space} (hu : IsCubeEdges u) (r : ℝ) :
    (∃ c, IsInscribed V u c r) ↔ r = 1 := by
  sorry

/-- (5) (ii) (ス) 球 S が立方体 T に外接するとき r = √3。 -/
theorem part5_2 (V : Space) {u : Fin 3 → Space} (hu : IsCubeEdges u) (r : ℝ) :
    (∃ c, IsCircumscribed V u c r) ↔ r = √3 := by
  sorry

/-- (5) (iii) 球 S が立方体 T の 12 辺すべてに接するとき (セ) r = √2 であり，(ソ) S のうち T の外側にある
部分の体積は (8√2 - 10)π。 -/
theorem part5_3 (V : Space) {u : Fin 3 → Space} (hu : IsCubeEdges u) :
    (∀ r, (∃ c, TouchesEdges V u c r) ↔ r = √2) ∧
      ∀ c r, TouchesEdges V u c r →
        volume (Metric.closedBall c r \ cube V u) =
          ENNReal.ofReal ((8 * √2 - 10) * Real.pi) := by
  sorry

end NyushiMath.Keio.Y2026.Pharmacy.Problem01
