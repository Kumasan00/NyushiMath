module

public import Mathlib

/-!
# 大阪医科薬科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.Medicine.Problem03

open MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Plane := !₂[0, 0]

/-- 曲線 C: y = x² - x + 2。 -/
def C : Set Plane := {p | p 1 = p 0 ^ 2 - p 0 + 2}

/-- 直線 L: y = 2x。 -/
def L : Set Plane := {p | p 1 = 2 * p 0}

/-- 曲線 C と直線 L で囲まれた図形 S：C 上にも L 上にもない点のうち，C と L を横切らずに行ける範囲
（C と L の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた図形は境界を含む）。 -/
def S : Set Plane :=
  closure {p | p ∉ C ∪ L ∧ Bornology.IsBounded (connectedComponentIn (C ∪ L)ᶜ p)}

/-- 点 P の条件：P は図形 S の境界に含まれる C 上の点である。 -/
def IsP (P : Plane) : Prop := P ∈ frontier S ∧ P ∈ C

/-- H は点 P から L におろした垂線と L の交点（P が L 上にあるときは P 自身）：H は L 上にあり，
PH ⊥ L（L 上のどの点 Y についても HP→ · HY→ = 0）。 -/
def IsFoot (P H : Plane) : Prop := H ∈ L ∧ ∀ Y ∈ L, inner ℝ (P - H) (Y - H) = 0

/-- 図形 S の境界に含まれる C 上の点は，C 上の 1 ≦ x ≦ 2 の部分の点である（とくに，存在する）。 -/
theorem isP_iff {P : Plane} : IsP P ↔ P ∈ C ∧ P 0 ∈ Set.Icc 1 2 := by
  sorry

/-- 点 P から L におろした垂線と L の交点 H がただ1つ存在する。 -/
theorem existsUnique_isFoot (P : Plane) : ∃! H, IsFoot P H := by
  sorry

/-- 座標平面の点 (x, y) を座標空間の点 (x, y, 0) とみなす。 -/
noncomputable def embed (p : Plane) : Space := !₂[p 0, p 1, 0]

/-- 図形 S を直線 L の周りに1回転させてできる立体：S の各点 X を，X から L におろした垂線と L の
交点 H を中心として，L に垂直な平面上で角 θ だけ回転した点 H + cos θ · HX→ + sin θ · |HX| (0, 0, 1)
（(0, 0, 1) は座標平面に垂直な単位ベクトル）の全体。 -/
def solid : Set Space :=
  {q | ∃ X ∈ S, ∃ H, IsFoot X H ∧ ∃ θ : ℝ,
    q = embed H + cos θ • (embed X - embed H) + (sin θ * dist X H) • !₂[0, 0, 1]}

/-- 立体の体積 V。 -/
noncomputable def V : ℝ := (volume solid).toReal

/-- (1) 点 P の x 座標を t とするとき，r = PH = (-t² + 3t - 2)/√5，h = OH = (2t² - t + 4)/√5。 -/
theorem part1 {P H : Plane} (hP : IsP P) (hH : IsFoot P H) {t : ℝ} (ht : P 0 = t) :
    dist P H = (-t ^ 2 + 3 * t - 2) / √5 ∧ dist O H = (2 * t ^ 2 - t + 4) / √5 := by
  sorry

/-- (2) 図形 S を直線 L の周りに1回転させてできる立体の体積は V = √5π/150。 -/
theorem part2 : V = √5 * π / 150 := by
  sorry

end NyushiMath.OMPU.Y2025.Medicine.Problem03
