# 東北大学 2023年度入試 後期 理系 第6問

以下の問いに答えよ。

(1) 次の式が成り立つことを示せ。

$$
  \lim_{n \to \infty} \frac{1}{\log n} \sum_{m=1}^{n} \frac{1}{m} = 1
$$

(2) 数列 $\{a_n\}$ を

$$
  a_n = \int_0^1 \frac{x^{n-1}}{\sqrt{x + 1}} \, dx \quad (n = 1, 2, 3, \ldots)
$$

と定める。正の整数 $n$ に対して，部分積分を用いて次の式が成り立つことを示せ。

$$
  a_n = \frac{1}{\sqrt{2}n} + \frac{1}{4\sqrt{2}n(n + 1)} + \frac{3}{4n(n + 1)} \int_0^1 \frac{x^{n+1}}{(x + 1)^{\frac{5}{2}}} \, dx
$$

(3) 設問 (2) で定めた数列 $\{a_n\}$ を用いて

$$
  b_n = \frac{1}{\log n} \sum_{m=1}^{n} a_m \quad (n = 2, 3, 4, \ldots)
$$

とおくとき，極限値 $\displaystyle\lim_{n \to \infty} b_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{\sqrt{2}}{2}$
