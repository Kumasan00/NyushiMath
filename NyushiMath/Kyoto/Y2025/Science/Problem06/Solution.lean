module

public import Mathlib

/-!
# 京都大学 2025年度入試 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem06/README.md)

硬貨を n 回投げた結果を `s : Fin n → Bool` で表す。`s i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。2ⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem06

open Finset

/-- k 回目（1 ≤ k ≤ n）に表が出たら 1，裏が出たら 0 とする X_k。範囲外の k では 0 とするが，
Y_n では k - 1 は 1, …, n - 1，k は 2, …, n を動くので使われない。 -/
def X {n : ℕ} (s : Fin n → Bool) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ n then (if s ⟨k - 1, by omega⟩ then 1 else 0) else 0

/-- Y_n = Σ_{k=2}^{n} X_{k-1} X_k。 -/
def Y {n : ℕ} (s : Fin n → Bool) : ℕ := ∑ k ∈ Icc 2 n, X s (k - 1) * X s k

/-- Y_n が奇数である確率 p_n：2ⁿ 通りの硬貨の出方のうち Y_n が奇数となるものの割合。 -/
def p (n : ℕ) : ℚ := ((univ.filter fun s : Fin n → Bool ↦ Odd (Y s)).card : ℚ) / 2 ^ n

/-- Y_n が奇数である確率は p_n = 1/2 - 1/2^(⌊n/2⌋ + 1) である（n が偶数なら 1/2 - 1/2^(n/2 + 1)，
奇数なら 1/2 - 1/2^((n + 1)/2)）。 -/
theorem main (n : ℕ) (hn : 2 ≤ n) : p n = 1 / 2 - 1 / 2 ^ (n / 2 + 1) := by
  sorry

end NyushiMath.Kyoto.Y2025.Science.Problem06
