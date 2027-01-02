# 東北大学 2010年度入試 後期 理系 第4問

$f(x) = \sqrt{x + 2}$ として，数列 $x_0$，$x_1$，$x_2$，$\ldots$ を

$$
  x_0 = 0, \quad x_n = f(x_{n-1}) \quad (n = 1, 2, 3, \ldots)
$$

で定義する。以下の問いに答えよ。

(1) すべての自然数 $n$ に対して

$$
  2 - \left(\frac{1}{2}\right)^{n-1} < x_n < x_{n+1} < 2
$$

が成り立つことを示せ。

(2) すべての自然数 $n$ に対して

$$
  x_n < 2 - \left(\frac{1}{4}\right)^n
$$

が成り立つことを示せ。

(3) すべての自然数 $n$ に対して $x_n < 2 - \alpha^n$ を満たす正の定数 $\alpha$ のうち，最大のものを求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\alpha = \dfrac{1}{4}$
