# 京都大学 1991年度入試 後期 理学部 第1問

$f(x)$ は $x$ に関する $n$ 次の整式（多項式）とする $(n \geqq 0)$。

(1) $2$ 変数 $x$，$y$ の整式として

$$
  f(x + y) = P_0(x) + P_1(x)y + P_2(x)y^2 + \cdots + P_n(x)y^n
$$

と書き表す。ただし $P_i(x) \quad (i = 0, 1, 2, \ldots, n)$ は $x$ に関する整式である。このとき

$$
  P_0(x) = f(x), \quad P_1(x) = f'(x), \quad P_2(x) = \frac{1}{2}f''(x)
$$

かつ $P_n(x) =$「$f(x)$ における $x^n$ の係数」であることを示せ。

(2) ある定数 $c$ があって，$f(x + y) - f(x) = yf'(x + cy)$ が成立すれば $f(x)$ の次数は $2$ 以下であることを示せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
