# 北海道大学 2026年度入試 理系 第1問

数列 $\{a_n\}$ は次の条件を満たすとする。

$$
  a_1 = -8, \quad a_{n+1}(a_n + 1) = 2 \quad (n = 1, 2, 3, \ldots)
$$

次の問いに答えよ。

(1) $a_n \ne -2 \quad (n = 1, 2, 3, \ldots)$ を示せ。

(2) $b_n = \dfrac{1}{a_n + 2}$ とおく。$b_{n+1}$ を $b_n$ で表せ。

(3) $\{a_n\}$ の一般項を求めよ。

(2) の漸化式の変形が文系 第2問 (1) と共通。初項は理系では $-8$，文系では $4$ で，文系ではすべての項が正とされている。[文系 第2問](../../Humanities/Problem02/README.md)・[共通の Lean ファイル](../../Common/ReciprocalSequence/Solution.lean)

出典は[北海道大学 2026年度一般選抜の試験問題](https://www.hokudai.ac.jp/admission/faculty/general/R8examanswer.html)。問題文の表記を整え，答えは NyushiMath が作成した。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $b_{n+1} = \dfrac{1 - b_n}{2}$

(3) $a_n = \dfrac{2^n - 6(-1)^n}{2^n + 3(-1)^n}$
