module

public import Mathlib

/-!
# 硬貨で並べる白玉と黒玉（九州大学 2026年度入試 理系 第3問・文系 第4問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Common/CoinAndBalls/README.md)

硬貨を m 回投げた結果を `ω : Fin m → Bool` で表す。`ω i` は i + 1 回目の結果で，表を `true`，
裏を `false` とする。玉の並びは左から順に並べたリスト `List Ball`（先頭が左端の玉）で表す。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Common.CoinAndBalls

open Finset

/-- 玉の色：白玉（`white`）か黒玉（`black`）。 -/
inductive Ball
  | white
  | black
  deriving DecidableEq

/-- 硬貨を1回投げて置く玉：表（`true`）なら白玉を2つ，裏（`false`）なら黒玉を1つ。 -/
def place : Bool → List Ball
  | true => [.white, .white]
  | false => [.black]

/-- 硬貨の結果の列 l（先頭が1回目）の順に，置く玉を左から右に並べた玉の列（先頭が左端）。 -/
def balls (l : List Bool) : List Ball := l.flatMap place

/-- 玉の列 bs の左から k 番目（k ≥ 1）の玉が黒である（k 番目の玉がないときは成り立たない）。 -/
def Black (bs : List Ball) (k : ℕ) : Prop := bs[k - 1]? = some .black

instance (bs : List Ball) (k : ℕ) : Decidable (Black bs k) :=
  inferInstanceAs (Decidable (_ = _))

/-- 硬貨を m 回投げて結果が ω となる確率：各回の確率（表は r，裏は 1 - r）の積。 -/
def weight (r : ℝ) {m : ℕ} (ω : Fin m → Bool) : ℝ := ∏ i, if ω i then r else 1 - r

/-- 硬貨を m 回投げたとき，並んだ玉の列が条件 E を満たす確率：そうなる結果の列 ω それぞれの
確率の和。 -/
def prob (r : ℝ) (m : ℕ) (E : List Ball → Prop) [DecidablePred E] : ℝ :=
  ∑ ω : Fin m → Bool with E (balls (List.ofFn ω)), weight r ω

/-- p_n：n + 2 回硬貨を投げたとき，左から n，n + 1，n + 2 番目の玉がすべて黒である確率。 -/
def p (r : ℝ) (n : ℕ) : ℝ :=
  prob r (n + 2) fun bs ↦ Black bs n ∧ Black bs (n + 1) ∧ Black bs (n + 2)

/-- 問題文の例：結果が順に「裏，表，表」であれば，左から順に「黒，白，白，白，白」と並ぶ。 -/
theorem balls_example :
    balls [false, true, true] = [.black, .white, .white, .white, .white] := rfl

/-- 1回投げるごとに玉は1つ以上置かれるので，m 回投げると玉は m 個以上並ぶ。 -/
theorem length_le_length_balls (l : List Bool) : l.length ≤ (balls l).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have : 1 ≤ (place b).length := by cases b <;> simp [place]
    simp only [balls, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- (1) p₁ = (1 - r)³，p₂ = (1 - r)⁴。 -/
theorem part1 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) :
    p r 1 = (1 - r) ^ 3 ∧ p r 2 = (1 - r) ^ 4 := by
  sorry

/-- (2) n ≥ 2 のとき，n + 2 回硬貨を投げて左から 1，n，n + 1，n + 2 番目の玉がすべて黒である
確率は (1 - r) p_{n-1}。 -/
theorem part2 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 2 ≤ n) :
    prob r (n + 2) (fun bs ↦ Black bs 1 ∧ Black bs n ∧ Black bs (n + 1) ∧ Black bs (n + 2)) =
      (1 - r) * p r (n - 1) := by
  sorry

/-- (3) n ≥ 3 のとき，p_n = (1 - r) p_{n-1} + r p_{n-2}。 -/
theorem part3 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 3 ≤ n) :
    p r n = (1 - r) * p r (n - 1) + r * p r (n - 2) := by
  sorry

/-- (4) p_n = (1 - r)³{1 - (-r)ⁿ}/(1 + r)。 -/
theorem part4 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r n = (1 - r) ^ 3 * (1 - (-r) ^ n) / (1 + r) := by
  sorry

end NyushiMath.Kyushu.Y2026.Common.CoinAndBalls
