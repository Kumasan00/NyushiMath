# 東京大学 1999年度入試 理科 第2問

複素数 $z_n$ $(n = 1, 2, \ldots)$ を

$$
  z_1 = 1, \quad z_{n+1} = (3 + 4i)z_n + 1
$$

によって定める。ただし $i$ は虚数単位である。

(1) すべての自然数 $n$ について

$$
  \frac{3 \times 5^{n-1}}{4} < |z_n| < \frac{5^n}{4}
$$

が成り立つことを示せ。

(2) 実数 $r > 0$ に対して，$|z_n| \leqq r$ を満たす $z_n$ の個数を $f(r)$ とおく。このとき，

$$
  \lim_{r \to +\infty} \frac{f(r)}{\log r}
$$

を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{1}{\log 5}$
