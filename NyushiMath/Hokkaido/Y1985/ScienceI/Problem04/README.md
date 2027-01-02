# 北海道大学 1985年度入試 理I系 第4問

数列 $a_0$，$a_1$，$a_2$，$\ldots$，$a_n$，$\ldots$ は

$$
  4{a_{n+1}}^3 + 3a_{n+1} - a_n = 0 \quad (n = 0, 1, 2, \ldots)
$$

を満たすとし，$\displaystyle S_n = \sum_{k=1}^{n} 3^{k-1}{a_k}^3$ $(n = 1, 2, 3, \ldots)$ とおく。ただし，$a_0 \neq 0$ とする。

(1) すべての自然数 $n$ に対して，$S_n = -\dfrac{3^n}{4}a_n + \dfrac{1}{4}a_0$ が成り立つことを数学的帰納法で示せ。

(2) $f(x) = \dfrac{e^x - e^{-x}}{2}$（$e$ は自然対数の底）とし，数列 $x_0$，$x_1$，$x_2$，$\ldots$，$x_n$，$\ldots$ は $a_n = f(x_n)$ を満たすとする。$x_n$ を $x_0$ で表せ。

(3) $\displaystyle\lim_{n \to \infty} S_n$ を $x_0$ で表せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $x_n = \dfrac{x_0}{3^n}$

(3) $\dfrac{e^{x_0} - e^{-x_0}}{8} - \dfrac{x_0}{4}$
