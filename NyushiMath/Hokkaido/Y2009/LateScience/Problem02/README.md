# 北海道大学 2009年度入試 後期 理系 第2問

$a_1 > 1$ とする。数列 $\{a_n\}$ を漸化式

$$
  a_{n+1} = \frac{1}{2} + \frac{1}{2a_n} \quad (n \geqq 1)
$$

によって定める。$k$ を自然数として，以下の問いに答えよ。

(1) $a_{2k+1}$ を $a_{2k-1}$ で表せ。

(2) $1 < a_{2k+1} < a_{2k-1}$ を示せ。

(3) $\displaystyle\lim_{n \to \infty} a_n = 1$ を示せ。

## 答え

(1) $a_{2k+1} = \dfrac{3a_{2k-1} + 1}{2(a_{2k-1} + 1)}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
