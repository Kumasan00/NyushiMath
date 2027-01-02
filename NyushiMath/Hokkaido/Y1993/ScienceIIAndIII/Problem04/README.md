# 北海道大学 1993年度入試 理II・III系 第4問

関数

$$
  f(x) = x^4 + (1 - t)x^3 - tx^2
$$

について，次の問に答えよ。ただし，$t > 0$ とする。

(1) 方程式 $f'(x) = 0$ の解のうち，$0$ でないものが $2$ つある。その小さい方を $\alpha$，大きい方を $\beta$ とするとき，$\alpha$ と $\beta$ をそれぞれ $t$ で表せ。

(2) $f(x)$ は $x = \alpha$，$x = \beta$ でそれぞれ極小となることを示せ。（ただし，極小値は求めなくてよい。）

(3) $\displaystyle\lim_{t \to \infty} \alpha$ と $\displaystyle\lim_{t \to \infty} \dfrac{f(\alpha)}{t}$ を求めよ。

## 答え

(1) $\alpha = \dfrac{3t - 3 - \sqrt{9t^2 + 14t + 9}}{8}$，$\beta = \dfrac{3t - 3 + \sqrt{9t^2 + 14t + 9}}{8}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\displaystyle\lim_{t \to \infty} \alpha = -\dfrac{2}{3}$，$\displaystyle\lim_{t \to \infty} \dfrac{f(\alpha)}{t} = -\dfrac{4}{27}$
