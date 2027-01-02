# 北海道大学 2013年度入試 理系 第5問

区間 $-\infty < x < \infty$ で定義された連続関数 $f(x)$ に対して

$$
  F(x) = \int_0^{2x} tf(2x - t) \, dt
$$

とおく。

(1) $F\left(\dfrac{x}{2}\right) = \displaystyle\int_0^x (x - s)f(s) \, ds$ となることを示せ。

(2) $2$ 次導関数 $F''$ を $f$ で表せ。

(3) $F$ が $3$ 次多項式で $F(1) = f(1) = 1$ となるとき，$f$ と $F$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $F''(x) = 4f(2x)$

(3) $f(x) = \dfrac{3}{2}x - \dfrac{1}{2}$，$F(x) = 2x^3 - x^2$
