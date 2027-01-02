# 対数の大小と3次関数の符号（名古屋大学 2021年度入試 理系・文系 第2問）

$4$ つの実数を $\alpha = \log_2 3$，$\beta = \log_3 5$，$\gamma = \log_5 2$，$\delta = \dfrac{3}{2}$ とおく。以下の問に答えよ。

(1) $\alpha\beta\gamma = 1$ を示せ。

(2) $\alpha$，$\beta$，$\gamma$，$\delta$ を小さい順に並べよ。

(3) $p = \alpha + \beta + \gamma$，$q = \dfrac{1}{\alpha} + \dfrac{1}{\beta} + \dfrac{1}{\gamma}$ とし，$f(x) = x^3 + px^2 + qx + 1$ とする。このとき $f\left(-\dfrac{1}{2}\right)$，$f(-1)$ および $f\left(-\dfrac{3}{2}\right)$ の正負を判定せよ。

- [理系 第2問](../../Science/Problem02/README.md)
- [文系 第2問](../../Humanities/Problem02/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\gamma < \beta < \delta < \alpha$

(3) $f\left(-\dfrac{1}{2}\right) < 0$，$f(-1) < 0$，$f\left(-\dfrac{3}{2}\right) > 0$
