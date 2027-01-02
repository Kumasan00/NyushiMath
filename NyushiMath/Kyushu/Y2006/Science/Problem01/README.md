# 九州大学 2006年度入試 理系 第1問

次の問いに答えよ。ただし，$\displaystyle\lim_{x \to \infty} \frac{\log x}{x} = 0$ であること，また，$e$ は自然対数の底で，$e < 3$ であることを用いてよい。

(1) 自然数 $n$ に対して，方程式 $\dfrac{\log x}{x} = \dfrac{1}{3n}$ は $x > 0$ の範囲にちょうど $2$ つの実数解をもつことを示せ。

(2) (1)の $2$ つの実数解を $\alpha_n$，$\beta_n$ $(\alpha_n < \beta_n)$ とするとき，

$$
  1 < \alpha_n < e^{\frac{1}{n}}, \quad ne < \beta_n
$$

が成り立つことを示せ。また，$\displaystyle\lim_{n \to \infty} \alpha_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 不等式は証明問題（[Solution.lean](Solution.lean) の `part2`）。$\displaystyle\lim_{n \to \infty} \alpha_n = 1$
