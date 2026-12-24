module

public import Mathlib

/-!
# 日本医科大学 2026年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/LateMedicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.LateMedicine.Problem04

open MeasureTheory Filter Topology Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 関数 f(x) = √3 x + e^{-x}。 -/
noncomputable def f (x : ℝ) : ℝ := √3 * x + exp (-x)

/-- 曲線 C: y = f(x)（x ≥ 0）。 -/
def C : Set Plane := {p | 0 ≤ p 0 ∧ p 1 = f (p 0)}

/-- 直線 L: y = √3 x。 -/
def L : Set Plane := {p | p 1 = √3 * p 0}

/-- X は点 P から直線 L に下ろした垂線 PX の足：X は L 上にあり，PX ⊥ L
（L 上のどの点 Y についても XP→ · XY→ = 0）。 -/
def IsFoot (P X : Plane) : Prop := X ∈ L ∧ ∀ Y ∈ L, inner ℝ (P - X) (Y - X) = 0

/-- 点 P から直線 L に下ろした垂線の足 X がただ 1 つ存在する。 -/
theorem existsUnique_isFoot (P : Plane) : ∃! X, IsFoot P X := by
  sorry

/-- 点 Pₙ(aₙ, n)。 -/
noncomputable def P (a : ℕ → ℝ) (n : ℕ) : Plane := !₂[a n, n]

/-- 数列 aₙ の条件：1 以上の整数 n について，直線 y = n と曲線 C の共有点が Pₙ(aₙ, n)
（ただ 1 つ）である。 -/
def IsSeq (a : ℕ → ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → {p : Plane | p 1 = n} ∩ C = {P a n}

/-- 直線 y = n と曲線 C の共有点は各 n ≥ 1 でただ 1 つ存在し，数列 aₙ が定まる。 -/
theorem exists_isSeq : ∃ a, IsSeq a := by
  sorry

/-- 点 Xₙ の条件：1 以上の整数 n について，Xₙ は点 Pₙ から直線 L に下ろした垂線 PₙXₙ の足。 -/
def IsFeet (a : ℕ → ℝ) (X : ℕ → Plane) : Prop := ∀ n : ℕ, 1 ≤ n → IsFoot (P a n) (X n)

/-- 囲まれた部分の境界になる曲線 C，直線 L，線分 PₙXₙ，線分 Pₙ₊₁Xₙ₊₁ の和集合。 -/
noncomputable def boundary (a : ℕ → ℝ) (X : ℕ → Plane) (n : ℕ) : Set Plane :=
  C ∪ L ∪ segment ℝ (P a n) (X n) ∪ segment ℝ (P a (n + 1)) (X (n + 1))

/-- 曲線 C，直線 L，線分 PₙXₙ，線分 Pₙ₊₁Xₙ₊₁ で囲まれた部分：これらの上にない点のうち，これらを
横切らずに行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region (a : ℕ → ℝ) (X : ℕ → Plane) (n : ℕ) : Set Plane :=
  closure {p | p ∉ boundary a X n ∧
    Bornology.IsBounded (connectedComponentIn (boundary a X n)ᶜ p)}

/-- 座標平面を座標空間の xy 平面とみなす埋め込み (x, y) ↦ (x, y, 0)。 -/
noncomputable def embed (p : Plane) : Space := !₂[p 0, p 1, 0]

/-- 囲まれた部分を直線 L の周りに 1 回転させてできる立体：囲まれた部分の点 p から L に下ろした垂線の
足を H とし，p を L の周りに角 θ だけ回転した点 H + cos θ · Hp→ + sin θ · |Hp| (0, 0, 1)
（(0, 0, 1) は平面に垂直な単位ベクトル）全体。 -/
def solid (a : ℕ → ℝ) (X : ℕ → Plane) (n : ℕ) : Set Space :=
  {q | ∃ p ∈ region a X n, ∃ H, IsFoot p H ∧ ∃ θ : ℝ,
    q = embed H + cos θ • (embed p - embed H) + (sin θ * dist p H) • !₂[0, 0, 1]}

/-- 立体の体積 Vₙ。 -/
noncomputable def V (a : ℕ → ℝ) (X : ℕ → Plane) (n : ℕ) : ℝ := (volume (solid a X n)).toReal

/-- 問1 C 上の点 P(x, f(x)) から直線 L に下ろした垂線を PX とすると，線分 PX の長さは
d(x) = e^{-x}/2，線分 OX の長さは s(x) = 2x + (√3/2)e^{-x} である。 -/
theorem part1 {x : ℝ} (hx : 0 ≤ x) {X : Plane} (hX : IsFoot !₂[x, f x] X) :
    dist !₂[x, f x] X = exp (-x) / 2 ∧ dist O X = 2 * x + √3 / 2 * exp (-x) := by
  sorry

/-- 問2 aₙ - (√3/3)n の n → ∞ での極限は 0 である。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsSeq a) :
    Tendsto (fun n : ℕ ↦ a n - √3 / 3 * n) atTop (𝓝 0) := by
  sorry

/-- 問3 F(x) = π((√3/24)e^{-3x} - (1/4)e^{-2x}) とすると，1 以上のすべての整数 n について
Vₙ = F(aₙ₊₁) - F(aₙ) が成り立つ。 -/
theorem part3 {a : ℕ → ℝ} (ha : IsSeq a) {X : ℕ → Plane} (hX : IsFeet a X) :
    let F : ℝ → ℝ := fun x ↦ π * (√3 / 24 * exp (-3 * x) - 1 / 4 * exp (-2 * x))
    ∀ n : ℕ, 1 ≤ n → V a X n = F (a (n + 1)) - F (a n) := by
  sorry

/-- 問4 の対象：極限 lim e^{kn}Vₙ（n → ∞）が存在し，かつその極限値が正となる正の定数 k の全体。 -/
def goodK (a : ℕ → ℝ) (X : ℕ → Plane) : Set ℝ :=
  {k | 0 < k ∧ ∃ l, 0 < l ∧ Tendsto (fun n : ℕ ↦ exp (k * n) * V a X n) atTop (𝓝 l)}

/-- 問4 極限 lim e^{kn}Vₙ が存在し，かつその極限値が正となる正の定数 k は 2√3/3 だけで，そのときの
極限値は (π/4)(1 - e^{-2√3/3}) である。 -/
theorem part4 {a : ℕ → ℝ} (ha : IsSeq a) {X : ℕ → Plane} (hX : IsFeet a X) :
    goodK a X = {2 * √3 / 3} ∧
      Tendsto (fun n : ℕ ↦ exp (2 * √3 / 3 * n) * V a X n) atTop
        (𝓝 (π / 4 * (1 - exp (-(2 * √3 / 3))))) := by
  sorry

end NyushiMath.NMS.Y2026.LateMedicine.Problem04
