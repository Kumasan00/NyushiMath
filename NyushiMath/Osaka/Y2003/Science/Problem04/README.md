# 大阪大学 2003年度入試 理系 第4問

数列 $\{a_k\}$ が $a_k < a_{k+1} \quad (k = 1, 2, \ldots)$ および

$$
  a_{k\ell} = a_k + a_\ell, \quad k = 1, 2, \ldots, \quad \ell = 1, 2, \ldots
$$

をみたすとする。

(1) $k$，$\ell$ を $2$ 以上の自然数とする。自然数 $n$ が与えられたとき

$$
  \ell^{m-1} \leqq k^n < \ell^m
$$

をみたす自然数 $m$ が存在することを示せ。

(2) $k$，$\ell$ を $2$ 以上の自然数とするとき

$$
  -\frac{1}{n} < \frac{a_k}{a_\ell} - \frac{\log k}{\log \ell} < \frac{1}{n}, \quad n = 1, 2, \ldots
$$

が成り立つことを示せ。

(3) $a_2 = a$ とするとき，数列 $\{a_k\}$ の一般項を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $a_k = a\log_2 k$
