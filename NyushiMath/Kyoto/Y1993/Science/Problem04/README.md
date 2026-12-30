# 京都大学 1993年度入試 理系 第4問

自然数 $n$ に対して，

$$
  a_n = \int_0^1 (1 + x)^{-n-1} e^{x^2} \, dx
$$

$$
  b_n = \int_0^1 (1 + x)^{-n} x e^{x^2} \, dx
$$

とおく。

(1) $\displaystyle b_n \leqq e \cdot \int_0^1 (1 + x)^{-n} \, dx$ が成り立つことを示し，$\displaystyle\lim_{n \to \infty} b_n$ を求めよ。

(2) $\displaystyle\lim_{n \to \infty} na_n$ を求めよ。

## 答え

(1) 前半は証明問題（[Solution.lean](Solution.lean) の `part1`），$\displaystyle\lim_{n \to \infty} b_n = 0$

(2) $\displaystyle\lim_{n \to \infty} na_n = 1$
