module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 理工学系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem03/README.md)

コインを L 回投げた結果を `s : Fin L → Bool` で表す。`s i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem03

open Finset Filter Topology

/-- コインを L 回投げて結果が s となる確率：各回の確率（表は p，裏は 1 - p）の積。 -/
def prob (p : ℝ) {L : ℕ} (s : Fin L → Bool) : ℝ := ∏ i, if s i then p else 1 - p

/-- 投げた結果の列 l（先頭が1回目）の最後の回でゲームが終了する：最後の2回が続けて裏で，
最後の1回を除いた部分には2回続けて裏が出たところがない。 -/
def EndsAtLast (l : List Bool) : Prop :=
  [false, false] <:+ l ∧ ¬[false, false] <:+: l.dropLast

open Classical in
/-- Q_n：ゲームが終わったときに n 点（表が n 回出た）となっている確率。ゲームが L 回目で
終わり，そのとき n 点となる結果の確率の和を，L = 0, 1, 2, … について足し合わせたもの。 -/
noncomputable def Q (p : ℝ) (n : ℕ) : ℝ :=
  ∑' L : ℕ, ∑ s : Fin L → Bool with EndsAtLast (List.ofFn s) ∧ (List.ofFn s).count true = n,
    prob p s

/-- (1) Q₁ = p(1 - p)²(2 - p)，Q₂ = p²(1 - p)²(2 - p)²。 -/
theorem part1 (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    Q p 1 = p * (1 - p) ^ 2 * (2 - p) ∧ Q p 2 = p ^ 2 * (1 - p) ^ 2 * (2 - p) ^ 2 := by
  sorry

/-- (2) Qₙ = (1 - p)² pⁿ (2 - p)ⁿ。 -/
theorem part2 (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (n : ℕ) :
    Q p n = (1 - p) ^ 2 * p ^ n * (2 - p) ^ n := by
  sorry

/-- (3) 0 < x < 1 のとき，Σ_{n=0}^∞ (n + 1)xⁿ は 1/(1 - x)² に収束する。 -/
theorem part3 (x : ℝ) (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun N ↦ ∑ n ∈ range (N + 1), (n + 1) * x ^ n) atTop (𝓝 (1 / (1 - x) ^ 2)) := by
  sorry

/-- (4) Σ_{n=0}^∞ n Qₙ は p(2 - p)/(1 - p)² に収束する。 -/
theorem part4 (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    Tendsto (fun N ↦ ∑ n ∈ range (N + 1), n * Q p n) atTop
      (𝓝 (p * (2 - p) / (1 - p) ^ 2)) := by
  sorry

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem03
