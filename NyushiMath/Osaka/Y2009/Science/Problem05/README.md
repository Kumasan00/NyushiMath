# 大阪大学 2009年度入試 理系 第5問

$n = 1, 2, 3, \ldots$ に対して，$y = \log(nx)$ と $\left(x - \dfrac{1}{n}\right)^2 + y^2 = 1$ の交点のうち第 $1$ 象限にある点を $(p_n, q_n)$ とする。

(1) 不等式 $1 - q_n^2 \leqq \dfrac{(e - 1)^2}{n^2}$ を示すことにより，$\displaystyle\lim_{n \to \infty} q_n = 1$ を証明せよ。ただし，$e$ は自然対数の底である。

(2) $S_n = \displaystyle\int_{\frac{1}{n}}^{p_n} \log(nx)\, dx$ を $p_n$ で表せ。

(3) $\displaystyle\lim_{n \to \infty} nS_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $S_n = p_n \log(np_n) - p_n + \dfrac{1}{n}$

(3) $1$
