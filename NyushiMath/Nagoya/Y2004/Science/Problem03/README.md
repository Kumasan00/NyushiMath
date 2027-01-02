# 名古屋大学 2004年度入試 理系 第3問

多項式の列 $f_n(x)$，$n = 0, 1, 2, \ldots$ が，$f_0(x) = 2$，$f_1(x) = x$，

$$
  f_n(x) = xf_{n-1}(x) - f_{n-2}(x), \quad n = 2, 3, 4, \ldots
$$

をみたすとする。

(1) $f_n(2\cos\theta) = 2\cos n\theta$，$n = 0, 1, 2, \ldots$ であることを示せ。

(2) $n \geqq 2$ のとき，方程式 $f_n(x) = 0$ の $|x| \leqq 2$ における最大の実数解を $x_n$ とおく。このとき，$\displaystyle\int_{x_n}^{2} f_n(x) \, dx$ の値を求めよ。

(3) $\displaystyle\lim_{n \to \infty} n^2 \int_{x_n}^{2} f_n(x) \, dx$ の値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{4}{n^2 - 1}\left(n\sin\dfrac{\pi}{2n} - 1\right)$

(3) $2\pi - 4$
