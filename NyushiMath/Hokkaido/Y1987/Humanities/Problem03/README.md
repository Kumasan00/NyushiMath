# 北海道大学 1987年度入試 文系 第3問

$2$ 次方程式 $x^2 + x - 1 = 0$ の $2$ つの解を $\alpha$，$\beta$ とおく。

(1) $\alpha^n + \beta^n = \alpha^{n+1} + \beta^{n+1} + \alpha^{n+2} + \beta^{n+2}$ が成り立つことを示せ。ただし，$n$ は自然数とする。

(2)

$$
  t_n = \frac{\alpha^n - \beta^n}{\sqrt{5}}, \quad s_n = {t_n}^2 - t_nt_{n+1} - {t_{n+1}}^2 \quad (n = 1, 2, 3, \ldots)
$$

とおく。$s_n$ を $n$ を用いて表し，$\displaystyle\sum_{k=1}^{n} (2k - 1)s_k$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $s_n = (-1)^{n-1}$，$\displaystyle\sum_{k=1}^{n} (2k - 1)s_k = (-1)^{n-1}n$
