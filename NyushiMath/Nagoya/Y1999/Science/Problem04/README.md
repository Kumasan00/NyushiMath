# 名古屋大学 1999年度入試 理系 第4問

$n$ を $2$ 以上の自然数とする。条件

$$
  k_1 \geqq 1, \quad \ldots, \quad k_{n-1} \geqq 1, \quad k_n \geqq 0
$$

をみたす $n$ 個の整数の組 $(k_1, k_2, \ldots, k_n)$ に対して，自然数 $m(k_1, k_2, \ldots, k_n)$ を次のように定める。

$$
  m(k_1, k_2, \ldots, k_n) = 2^{k_1 + k_2 + \cdots + k_n} - 2^{k_2 + \cdots + k_n} - 2^{k_3 + \cdots + k_n} - \cdots - 2^{k_n}
$$

(1) $1999 = m(k_1, k_2, k_3, k_4)$ となる $(k_1, k_2, k_3, k_4)$ を求めよ。

(2) $m(k_1, k_2) = m(\ell_1, \ell_2)$ であれば，$k_1 = \ell_1$，$k_2 = \ell_2$ が成り立つことを示せ。

(3) $n \geqq 3$ のとき，$m(k_1, k_2, \ldots, k_n) = m(\ell_1, \ell_2, \ldots, \ell_n)$ であれば，$k_j = \ell_j$（$j = 1, 2, \ldots, n$）が成り立つことを示せ。

## 答え

(1) $(k_1, k_2, k_3, k_4) = (6, 1, 4, 0)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
