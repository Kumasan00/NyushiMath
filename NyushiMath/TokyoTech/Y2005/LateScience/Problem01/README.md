# 東京工業大学 2005年度入試 後期 理系 第1問

数列 $\{a_m\}$（ただし $a_m = m$ とする）に対し $b_n = \displaystyle\sum_{m=1}^{n} a_m$ とおく。

(1) $0 < r < 1$ とするとき，$\displaystyle\lim_{n \to \infty} nr^n = 0$ および $\displaystyle\lim_{n \to \infty} n^2 r^n = 0$ となることを証明せよ。

(2) $S_m = a_1 r + a_2 r^2 + \cdots + a_m r^m$，$T_n = b_1 r + b_2 r^2 + \cdots + b_n r^n$ とおくとき，$\displaystyle\lim_{m \to \infty} S_m$ および $\displaystyle\lim_{n \to \infty} T_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\displaystyle\lim_{m \to \infty} S_m = \dfrac{r}{(1 - r)^2}$，$\displaystyle\lim_{n \to \infty} T_n = \dfrac{r}{(1 - r)^3}$
