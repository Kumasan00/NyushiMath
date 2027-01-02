# 北海道大学 1990年度入試 後期 理系 第3問

$n$ が正の整数のとき，数直線上の区間 $[0, 2]$ が $n$ 個の小区間に分けられているとする。ただし，各小区間の長さ $\ell_k$ $(k = 1, 2, \ldots, n)$ はすべて $1 \leqq 3n\ell_k \leqq 15$ を満たすとする。正の数 $a$ に対し

$$
  S_n = (\ell_1)^a + (\ell_2)^a + \cdots + (\ell_n)^a
$$

とおく。

(1) $a > 1$ ならば $\displaystyle\lim_{n \to \infty} S_n = 0$ であることを示せ。

(2) $\displaystyle\lim_{n \to \infty} S_n = \infty$ となる $a$ の範囲を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $0 < a < 1$
