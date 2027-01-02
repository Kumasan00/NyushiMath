# 北海道大学 1990年度入試 理II・III系 第5問

数列 $\{a_n\}$ は，

$$
  0 < a_1 < 1, \quad a_{n+1} = \frac{na_n^2 + 2n + 1}{a_n + 3n} \quad (n = 1, 2, 3, \ldots)
$$

を満たしているとする。

(1) $0 < a_n < 1 \quad (n = 1, 2, 3, \ldots)$ であることを示せ。

(2) $1 - a_{n+1} < \dfrac{2}{3}(1 - a_n) \quad (n = 1, 2, 3, \ldots)$ であることを示し，$\displaystyle\lim_{n \to \infty} a_n$ を求めよ。

(3) $\displaystyle\lim_{n \to \infty} \dfrac{1 - a_{n+1}}{1 - a_n}$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 不等式は証明問題（[Solution.lean](Solution.lean) の `part2`）。$\displaystyle\lim_{n \to \infty} a_n = 1$

(3) $\dfrac{2}{3}$
