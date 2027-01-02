# 北海道大学 1986年度入試 理I系 第3問

$g(x) = \dfrac{e^{2x} - 1}{e^{2x} + 1}$，$f(x) = \dfrac{g(a) + x}{1 + g(a)x}$ とする。ただし，$a$ は定数，$e$ は自然対数の底である。

(1) すべての実数 $t$ に対して，$f(g(t)) = g(t + a)$ を示せ。

(2) $x_1 = g(a)$，$x_{n+1} = f(x_n)$ $(n = 1, 2, 3, \ldots)$ により数列 $\{x_n\}$ を定める。$a > 0$ として，$\displaystyle\lim_{n \to \infty} x_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $1$
