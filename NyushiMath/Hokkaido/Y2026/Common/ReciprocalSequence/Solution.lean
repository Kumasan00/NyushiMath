module

public import Mathlib

/-!
# 逆数を用いた漸化式の変形（北海道大学 2026年度入試 理系 第1問 (2)・文系 第2問 (1)）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Common/ReciprocalSequence/README.md)

漸化式 a_{n+1}(aₙ + 1) = 2 と，bₙ = 1/(aₙ + 2) による変形（理系 (2)・文系 (1)）だけが共通。
初項（理系 -8，文系 4）と文系の「すべての項が正」の条件，理系 (1)(3)・文系 (2) は
`NyushiMath.Hokkaido.Y2026.Science.Problem01`・`NyushiMath.Hokkaido.Y2026.Humanities.Problem02` にある。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence

/-- 漸化式：a_{n+1}(aₙ + 1) = 2 (n = 1, 2, 3, …)（理系・文系で共通。初項は各コースで与える）。 -/
def Rec (a : ℕ → ℝ) : Prop := ∀ n ≥ 1, a (n + 1) * (a n + 1) = 2

/-- 理系 (2)・文系 (1)：aₙ ≠ -2 (n = 1, 2, 3, …)（bₙ が定義される条件。理系では (1)，文系では
すべての項が正であることから成り立つ）のとき，bₙ = 1/(aₙ + 2) とおくと b_{n+1} = (1 - bₙ)/2。 -/
theorem part2 {a : ℕ → ℝ} (ha : Rec a) (h₂ : ∀ n ≥ 1, a n ≠ -2) (b : ℕ → ℝ)
    (hb : ∀ n ≥ 1, b n = 1 / (a n + 2)) :
    ∀ n ≥ 1, b (n + 1) = (1 - b n) / 2 := by
  intro n hn
  have h1 : a n + 2 ≠ 0 := fun h ↦ h₂ n hn (by linarith)
  have h2 : a (n + 1) + 2 ≠ 0 := fun h ↦ h₂ (n + 1) (by omega) (by linarith)
  rw [hb (n + 1) (by omega), hb n hn]
  -- 分母を払うと，漸化式 a_{n+1}(aₙ + 1) = 2 から従う
  field_simp
  linear_combination -ha n hn

end NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence
