# 2次関数の反復で定まる数列の極限（九州大学 1988年度入試 A日程 理系・文系 第3問）

$\alpha$，$\beta$ は定数で，$0 < \alpha < \beta < 1$ を満たすとし，$f(x) = x + (x - \alpha)(x - \beta)$ とする。数列 $\{x_n\}$ を $x_1 = \alpha\beta$，$x_n = f(x_{n-1})$ $(n \geqq 2)$ で定める。

(1) $0 < x < \alpha$ のとき，次の不等式が成り立つことを示せ。

(i) $x < f(x) < \alpha$

(ii) $\dfrac{\alpha - f(x)}{\alpha - x} < 1 + \alpha - \beta$

(2) すべての自然数 $n$ に対し，$0 < x_n < \alpha$ であることを示せ。

(3) $\displaystyle\lim_{n \to \infty} (\alpha - x_n) = 0$ を示せ。

- [A日程 理系 第3問](../../ScheduleAScience/Problem03/README.md)
- [A日程 文系 第3問](../../ScheduleAHumanities/Problem03/README.md)

## 答え

(1)

(i) 証明問題（[Solution.lean](Solution.lean) の `part1_1`）

(ii) 証明問題（[Solution.lean](Solution.lean) の `part1_2`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
