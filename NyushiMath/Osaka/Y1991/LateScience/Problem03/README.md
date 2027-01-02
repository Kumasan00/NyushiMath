# 大阪大学 1991年度入試 後期 理系 第3問

$n = 1, 2, 3, \ldots$ に対し

$$
  h_n(t) = \begin{cases}
    1 - n|t| & \left(|t| \leqq \dfrac{1}{n} \text{ のとき}\right) \\
    0 & \left(|t| > \dfrac{1}{n} \text{ のとき}\right)
  \end{cases}
$$

とする。

$$
  f_n(x) = n \int_{-1}^{1} h_n(t) \sin(x - t)\, dt
$$

とおくとき，

(1) $f_n(x)$ を求めよ。

(2) $\displaystyle\lim_{n \to \infty} f_n(x)$ を求めよ。

## 答え

(1) $f_n(x) = 2n^2\left(1 - \cos\dfrac{1}{n}\right)\sin x$

(2) $\displaystyle\lim_{n \to \infty} f_n(x) = \sin x$
