module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateHumanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateHumanities.Problem02

open Set

/-- 関数 f(x) = x³ - 3x² + a。 -/
def f (a x : ℝ) : ℝ := x ^ 3 - 3 * x ^ 2 + a

/-- 条件：x についての方程式 f(x) = 0 は異なる3つの実数解を持つ。 -/
def HasThreeRoots (a : ℝ) : Prop := {x : ℝ | f a x = 0}.encard = 3

/-- f(x) = 0 の3つの実数解を p，q，r（p < q < r）とする：解全体が {p, q, r} で，p < q < r。 -/
def IsRoots (a p q r : ℝ) : Prop := p < q ∧ q < r ∧ {x : ℝ | f a x = 0} = {p, q, r}

/-- 曲線 C: y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (a t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv (f a) t * (X.1 - t) + f a t}

/-- 直線 ℓ は C 上の点 P(p, 0) を通り，P 以外の点 S(s, f(s)) で C と接する：ℓ は S における C の
接線で，P を通り，S ≠ P。 -/
def IsTangentThrough (a p s : ℝ) (ℓ : Set (ℝ × ℝ)) : Prop :=
  ℓ = tangent a s ∧ (p, 0) ∈ ℓ ∧ (s, f a s) ≠ (p, 0)

/-- 直線 ℓ の傾きが k：ℓ はある実数 c について直線 y = kx + c。 -/
def HasSlope (ℓ : Set (ℝ × ℝ)) (k : ℝ) : Prop := ∃ c, ℓ = {X | X.2 = k * X.1 + c}

/-- f(x) = 0 が異なる3つの実数解を持つとき，それらを p < q < r と並べられる。 -/
theorem exists_isRoots {a : ℝ} (h : HasThreeRoots a) : ∃ p q r, IsRoots a p q r := by
  sorry

/-- 最小の解 p について，P(p, 0) を通り P 以外の点 S で C と接する直線 ℓ があり，その傾き k が
定まる。 -/
theorem exists_isTangentThrough {a p q r : ℝ} (ha : HasThreeRoots a) (h : IsRoots a p q r) :
    ∃ s ℓ k, IsTangentThrough a p s ℓ ∧ HasSlope ℓ k := by
  sorry

/-- (1) f(x) = 0 が異なる3つの実数解を持つのは 0 < a < 4 のときである。 -/
theorem part1 (a : ℝ) : HasThreeRoots a ↔ a ∈ Ioo 0 4 := by
  sorry

/-- (2) a が (1) の範囲を動くとき，最小の解 p のとりうる値の範囲は -1 < p < 0 である。 -/
theorem part2 (p : ℝ) : (∃ a q r, HasThreeRoots a ∧ IsRoots a p q r) ↔ p ∈ Ioo (-1) 0 := by
  sorry

/-- (3) k = 3p²/4 - 3p/2 - 9/4，s = (3 - p)/2 であり，a が (1) の範囲を動くとき，k のとりうる
値の範囲は -9/4 < k < 0 である。 -/
theorem part3 :
    (∀ a p q r s ℓ k, HasThreeRoots a → IsRoots a p q r → IsTangentThrough a p s ℓ →
      HasSlope ℓ k → k = 3 / 4 * p ^ 2 - 3 / 2 * p - 9 / 4 ∧ s = (3 - p) / 2) ∧
    ∀ k, (∃ a p q r s ℓ, HasThreeRoots a ∧ IsRoots a p q r ∧ IsTangentThrough a p s ℓ ∧
      HasSlope ℓ k) ↔ k ∈ Ioo (-9 / 4) 0 := by
  sorry

end NyushiMath.YNU.Y2025.LateHumanities.Problem02
