module

public import Mathlib

/-!
# 一橋大学 2026年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem03/README.md)

硬貨を n 回投げた結果を `s : Fin n → Bool` で表す。`s i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。2ⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem03

/-- i + 1 回目から i + m 回目まで m 回続けて表が出る（i + 1 回目以降の m 回がすべて表）。 -/
def HeadsRun {n : ℕ} (s : Fin n → Bool) (i m : ℕ) : Prop :=
  ((List.ofFn s).drop i).take m = List.replicate m true

/-- 条件：m 回続けて表が出ることがちょうど 2 度あり，m + 1 回以上続けて表が出ることはない。
また，それ以外の回ではすべて裏が出る。 -/
def Cond {n : ℕ} (s : Fin n → Bool) (m : ℕ) : Prop :=
  {i | HeadsRun s i m}.ncard = 2 ∧
    (∀ k, m + 1 ≤ k → ∀ i, ¬HeadsRun s i k) ∧
    ∀ j : Fin n, (¬∃ i, HeadsRun s i m ∧ i ≤ j ∧ (j : ℕ) < i + m) → s j = false

/-- 条件を満たす 1 以上の整数 m が存在する確率：2ⁿ 通りの硬貨の出方のうち，
そのような m が存在するものの割合。 -/
noncomputable def p (n : ℕ) : ℚ :=
  ({s : Fin n → Bool | ∃ m, 1 ≤ m ∧ Cond s m}.ncard : ℚ) / 2 ^ n

/-- 求める確率は，n が偶数なら n(n - 2)(2n + 1)/(3·2^(n+3))，
奇数なら (n - 1)(n + 1)(2n - 3)/(3·2^(n+3)) である。 -/
theorem main (n : ℕ) :
    (Even n → p n = n * (n - 2) * (2 * n + 1) / (3 * 2 ^ (n + 3))) ∧
      (Odd n → p n = (n - 1) * (n + 1) * (2 * n - 3) / (3 * 2 ^ (n + 3))) := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem03
