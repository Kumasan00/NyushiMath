# 北海道大学 2020年度入試 理系 第4問

$\alpha$ を $0 < \alpha < 1$ を満たす実数とし，$f(x) = \sin\dfrac{\pi x}{2}$ とする。数列 $\{a_n\}$ が

$$
  a_1 = \alpha, \quad a_{n+1} = f(a_n) \quad (n = 1, 2, \ldots)
$$

で定義されるとき，次の問に答えよ。

(1) すべての自然数 $n$ に対して，$0 < a_n < 1$ かつ $a_{n+1} > a_n$ が成り立つことを示せ。

(2) $b_n = \dfrac{1 - a_{n+1}}{1 - a_n}$ とおくとき，すべての自然数 $n$ に対して，$b_{n+1} < b_n$ が成り立つことを示せ。

(3) $\displaystyle\lim_{n \to \infty} a_n$ および (2) で定めた $\{b_n\}$ に対して $\displaystyle\lim_{n \to \infty} b_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\displaystyle\lim_{n \to \infty} a_n = 1$，$\displaystyle\lim_{n \to \infty} b_n = 0$
