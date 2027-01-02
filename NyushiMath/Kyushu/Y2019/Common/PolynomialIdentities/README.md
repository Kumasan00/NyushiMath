# 2つの整式の恒等式（九州大学 2019年度入試 理系 第2問・文系 第4問）

$0$ でない $2$ つの整式 $f(x)$，$g(x)$ が以下の恒等式を満たすとする。

$$
  \begin{aligned}
    f(x^2) &= (x^2 + 2)g(x) + 7 \\
    g(x^3) &= x^4 f(x) - 3x^2 g(x) - 6x^2 - 2
  \end{aligned}
$$

以下の問いに答えよ。

(1) $f(x)$ の次数と $g(x)$ の次数はともに $2$ 以下であることを示せ。

(2) $f(x)$ と $g(x)$ を求めよ。

- [理系 第2問](../../Science/Problem02/README.md)
- [文系 第4問](../../Humanities/Problem04/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $f(x) = x^2 + 3$，$g(x) = x^2 - 2$
