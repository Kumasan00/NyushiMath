# 大阪大学 1999年度入試 後期 理系 第1問

実数 $x$ に対して，$x$ を越えない最大の整数を $[x]$ で表す。$a_m = [\sqrt{m}]$ $(m = 1, 2, 3, \ldots)$ に対して，数列 $b_1, b_2, b_3, \ldots$ を $b_1 = 0$，$k \geqq 2$ のとき $a_m < k \leqq a_{m+1}$ となる $m$ に対して $b_k = m$ と定める。

次の問いに答えよ。

(1) 数列 $\{b_k\}$ の一般項を求めよ。

(2) すべての自然数 $n$ に対して $\displaystyle\sum_{m=1}^{n^2} a_m + \sum_{k=1}^{n} b_k = n^3$ が成り立つことを示せ。

(3) $\displaystyle\sum_{m=1}^{n^2} [\sqrt{m}]$ を求めよ。

## 答え

(1) $b_k = k^2 - 1$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{n(4n^2 - 3n + 5)}{6}$
