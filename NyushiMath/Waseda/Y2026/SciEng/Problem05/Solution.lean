module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 基幹・創造・先進理工学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SciEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SciEng.Problem05

open Filter MeasureTheory Real Set Topology

/-- 関数 f(x) = x log x（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := x * log x

/-- 関数 g(x) = ax - 1。 -/
def g (a x : ℝ) : ℝ := a * x - 1

/-- 曲線 y = f(x)（x > 0）。 -/
def C : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = f p.1}

/-- 直線 y = g(x)。 -/
def ℓ (a : ℝ) : Set (ℝ × ℝ) := {p | p.2 = g a p.1}

/-- 直線 x = 1/e。 -/
def m : Set (ℝ × ℝ) := {p | p.1 = 1 / exp 1}

/-- (3) の境界：曲線 y = f(x)，直線 y = g(x)，直線 x = 1/e の和集合。 -/
def boundary (a : ℝ) : Set (ℝ × ℝ) := C ∪ ℓ a ∪ m

/-- 曲線 y = f(x)，直線 y = g(x)，直線 x = 1/e で囲まれた部分：曲線上にも2直線上にもない点のうち，
曲線と2直線を横切らずに行ける範囲（3つの和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region (a : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary a ∧ Bornology.IsBounded (connectedComponentIn (boundary a)ᶜ p)}

/-- 囲まれた部分を y 軸の周りに1回転させてできる立体：座標平面を座標空間の平面 z = 0 とみなし，
囲まれた部分の点 (x, y) を y 軸の周りに角 θ だけ回転した点 (x cos θ, y, x sin θ) 全体。 -/
def solid (a : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ region a, ∃ θ : ℝ, q = (p.1 * cos θ, p.2, p.1 * sin θ)}

/-- (1) x > 0 において，f は 0 < x ≤ 1/e で減少，x ≥ 1/e で増加する。極小となるのは x = 1/e だけで
極小値は -1/e，極大値はない。グラフは下に凸で，x → +0 で f(x) → 0（原点に近づく），点 (1, 0) を
通り，x → ∞ で f(x) → ∞ となる。 -/
theorem part1 :
    StrictAntiOn f (Ioc 0 (1 / exp 1)) ∧ StrictMonoOn f (Ici (1 / exp 1)) ∧
      {x ∈ Ioi 0 | IsLocalMin f x} = {1 / exp 1} ∧ f (1 / exp 1) = -(1 / exp 1) ∧
      {x ∈ Ioi 0 | IsLocalMax f x} = ∅ ∧
      StrictConvexOn ℝ (Ioi 0) f ∧
      Tendsto f (𝓝[>] 0) (𝓝 0) ∧ (1, 0) ∈ C ∧ Tendsto f atTop atTop := by
  sorry

/-- (2) 曲線 y = f(x) と直線 y = g(x) の共有点の個数は，a < 1 のとき 0 個，a = 1 のとき 1 個，
a > 1 のとき 2 個。 -/
theorem part2 (a : ℝ) :
    (a < 1 → (C ∩ ℓ a).encard = 0) ∧ (a = 1 → (C ∩ ℓ a).encard = 1) ∧
      (1 < a → (C ∩ ℓ a).encard = 2) := by
  sorry

/-- (3) 曲線 y = f(x) と直線 y = g(x) の共有点の個数が 1 個のとき，曲線 y = f(x)，直線 y = g(x)，
直線 x = 1/e で囲まれた部分を y 軸の周りに1回転させてできる立体の体積は
π(1/9 - 1/e² + 14/(9e³))。 -/
theorem part3 (a : ℝ) (h : (C ∩ ℓ a).encard = 1) :
    (volume (solid a)).toReal = π * (1 / 9 - 1 / exp 1 ^ 2 + 14 / (9 * exp 1 ^ 3)) := by
  sorry

end NyushiMath.Waseda.Y2026.SciEng.Problem05
