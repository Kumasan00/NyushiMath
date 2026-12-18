module

public import Mathlib

/-!
# 数の表し方（最高位の数字）

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 最高位の数字：1 ≦ d < b で d·bᵏ ≦ n < (d + 1)·bᵏ ならば，n を b 進法で表したときの最高位の
  数字は d。10 進法の場合は，常用対数で log₁₀ n の小数部分を評価して最高位の数字を読み取るのに使う。

桁数（bᵏ ≦ n < bᵏ⁺¹ ならば n は b 進法で k + 1 桁）は，Mathlib の `Nat.digits_length_le_iff` と
`Nat.lt_digits_length_iff` を組み合わせるだけで出るので，ここには置かない。
-/

@[expose] public section

namespace NyushiMath

/-- 最高位の数字（b 進法）：1 ≦ d < b で d·bᵏ ≦ n < (d + 1)·bᵏ ならば，n を b 進法で表したときの
最高位の数字は d。 -/
theorem getLast?_digits_eq {b n k d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b)
    (h₁ : d * b ^ k ≤ n) (h₂ : n < (d + 1) * b ^ k) :
    (Nat.digits b n).getLast? = some d := by
  have hdiv : n / b ^ k = d := Nat.div_eq_of_lt_le h₁ h₂
  have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity) h₁).ne'
  rw [Nat.self_div_pow_eq_ofDigits_drop k n hb] at hdiv
  -- n を bᵏ で割った商 d の各位の数字は，n の各位の数字の下 k 桁を除いたもの
  have hdrop : (Nat.digits b n).drop k = [d] := by
    rw [← Nat.digits_ofDigits b hb ((Nat.digits b n).drop k)
      (fun l hl ↦ Nat.digits_lt_base hb (List.mem_of_mem_drop hl))
      (fun h ↦ by rw [List.getLast_drop]; exact Nat.getLast_digit_ne_zero b hn), hdiv]
    exact Nat.digits_of_lt b d (by omega) hdb
  rw [← List.take_append_drop k (Nat.digits b n), List.getLast?_append, hdrop]
  simp

/-- 最高位の数字（10 進法）：1 ≦ d ≦ 9 で d·10ᵏ ≦ n < (d + 1)·10ᵏ ならば，n の最高位の数字は d。
`getLast?_digits_eq` で b = 10 の場合。 -/
theorem getLast?_digits_ten_eq {n k d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9)
    (h₁ : d * 10 ^ k ≤ n) (h₂ : n < (d + 1) * 10 ^ k) :
    (Nat.digits 10 n).getLast? = some d :=
  getLast?_digits_eq (by norm_num) hd (by omega) h₁ h₂

end NyushiMath
