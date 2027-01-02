# 東北大学 2006年度入試 理系 第4問

$x > 0$ において，関数

$$
  f(x) = x\sin\frac{\pi}{x}
$$

を考える。関数 $f(x)$ の導関数を $f'(x)$ と書くことにし，以下の問に答えよ。

(1) $f'(2)$ を求め，$x > 2$ のとき $f'(x) < 1$ であることを示せ。

(2) $k$ が自然数のとき，$f'\left(\dfrac{1}{k}\right)$ を求めよ。

(3) $f'(x) = 1$ となる $x$ を値の大きいものから順に $x_1$，$x_2$，$x_3$，$\ldots$ とおく。$n \geqq 2$ である自然数 $n$ に対して，$\dfrac{1}{n} < x_n < \dfrac{1}{n - 1}$ を示せ。

(4) $\displaystyle\lim_{n \to \infty} f(x_n)$ を求めよ。

## 答え

(1) $f'(2) = 1$（$x > 2$ のとき $f'(x) < 1$ であることの証明は [Solution.lean](Solution.lean) の `part1`）

(2) $f'\left(\dfrac{1}{k}\right) = (-1)^{k+1}k\pi$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $0$
