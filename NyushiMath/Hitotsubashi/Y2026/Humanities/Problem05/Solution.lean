module

public import Mathlib

/-!
# 一橋大学 2026年度入試 文系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/Humanities/Problem05/README.md)

4 本のひもを `Fin 4` で，ひも i の 2 つの端を `(i, 0)`，`(i, 1)` で表す。8 つの端を 2 つずつ
4 つの組に分ける分け方は，端全体の分割で各組が 2 元のもので表し，どの分け方も
同様に確からしいとする。輪は，同じ組の端どうしを結んだときにひとつながりになるひものまとまり
（ひもを頂点とするグラフの連結成分）として数える。
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.Humanities.Problem05

/-- 8 つの端：`(i, j)` はひも i の j 番目の端。 -/
abbrev StringEnd := Fin 4 × Fin 2

/-- 8 つの端を 2 つずつ 4 つの組に分ける分け方：端全体の分割で，どの組も 2 つの端からなるもの
（どれも同様に確からしい）。 -/
def Grouping := {P : Finpartition (Finset.univ : Finset StringEnd) // ∀ p ∈ P.parts, p.card = 2}

instance : Fintype Grouping := by unfold Grouping; infer_instance

/-- ひも i とひも j が結ばれている：i の端と j の端で同じ組に属するものがある。
ひもを頂点とし，結ばれているひもを辺で結んだグラフ（自分自身と結ばれる場合は辺にしない）。 -/
def tied (P : Grouping) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦ ∃ a b, ∃ p ∈ P.1.parts, (i, a) ∈ p ∧ (j, b) ∈ p

/-- 輪の数 N：結ばれてひとつながりになったひものまとまり（グラフ `tied P` の連結成分）の数。 -/
noncomputable def N (P : Grouping) : ℕ := Nat.card (tied P).ConnectedComponent

/-- 分け方が事象 E に入る確率：同様に確からしい分け方のうち E を満たすものの割合。 -/
noncomputable def prob (E : Grouping → Prop) : ℚ :=
  Nat.card {P : Grouping // E P} / Nat.card Grouping

/-- N の期待値：同様に確からしい分け方すべてにわたる N の平均。 -/
noncomputable def expectation : ℚ := (∑ P : Grouping, (N P : ℚ)) / Nat.card Grouping

/-- (1) N = 4 となる確率は 1/105。 -/
theorem part1 : prob (N · = 4) = 1 / 105 := by
  sorry

/-- (2) N = 1 となる確率は 16/35。 -/
theorem part2 : prob (N · = 1) = 16 / 35 := by
  sorry

/-- (3) N の期待値は 176/105。 -/
theorem part3 : expectation = 176 / 105 := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem05
