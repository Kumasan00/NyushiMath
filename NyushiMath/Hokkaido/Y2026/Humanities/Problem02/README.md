# 北海道大学 2026年度入試 文系 第2問

数列 $\{a_n\}$ は，すべての項が正であり，次の条件を満たすとする。

$$
  a_1 = 4, \quad a_{n+1}(a_n + 1) = 2 \quad (n = 1, 2, 3, \ldots)
$$

次の問いに答えよ。

(1) $b_n = \dfrac{1}{a_n + 2}$ とおく。$b_{n+1}$ を $b_n$ で表せ。

(2) $\{a_n\}$ の一般項を求めよ。

(1) の漸化式の変形が理系 第1問 (2) と共通。初項は文系では $4$，理系では $-8$ である。[理系 第1問](../../Science/Problem01/README.md)・[共通の Lean ファイル](../../Common/ReciprocalSequence/Solution.lean)

出典は[北海道大学 2026年度一般選抜の試験問題](https://www.hokudai.ac.jp/admission/faculty/general/R8examanswer.html)。問題文の表記を整え，答えは NyushiMath が作成した。

## 答え

(1) $b_{n+1} = \dfrac{1 - b_n}{2}$

(2) $a_n = \dfrac{2^n - 2(-1)^n}{2^n + (-1)^n}$
