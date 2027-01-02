# 名古屋大学 2015年度入試 理系 第2問

次の問に答えよ。

(1) $\alpha = \sqrt{13} + \sqrt{9 + 2\sqrt{17}} + \sqrt{9 - 2\sqrt{17}}$ とするとき，整数係数の $4$ 次多項式 $f(x)$ で $f(\alpha) = 0$ となるもののうち，$x^4$ の係数が $1$ であるものを求めよ。

(2) $8$ つの実数

$$
  \pm\sqrt{13} \pm \sqrt{9 + 2\sqrt{17}} \pm \sqrt{9 - 2\sqrt{17}}
$$

（ただし，複号 $\pm$ はすべての可能性にわたる）の中で，(1) で求めた $f(x)$ に対して方程式 $f(x) = 0$ の解となるものをすべて求め，それ以外のものが解でないことを示せ。

(3) (2) で求めた $f(x) = 0$ の解の大小関係を調べ，それらを大きい順に並べよ。

(1)(2) が文系 第3問 (2)(3) と共通。(3) は理系のみの設問。[文系 第3問](../../Humanities/Problem03/README.md)・[共通の Lean ファイル](../../Common/NestedRadicalQuartic/Solution.lean)

## 答え

(1) $f(x) = x^4 - 62x^2 - 104x - 27$

(2) 解となるものは次の $4$ つ。それ以外のものが解でないことは証明問題（[Solution.lean](Solution.lean) の `part2`）。

$$
  \begin{aligned}
    &\sqrt{13} + \sqrt{9 + 2\sqrt{17}} + \sqrt{9 - 2\sqrt{17}} \\
    &\sqrt{13} - \sqrt{9 + 2\sqrt{17}} - \sqrt{9 - 2\sqrt{17}} \\
    &-\sqrt{13} + \sqrt{9 + 2\sqrt{17}} - \sqrt{9 - 2\sqrt{17}} \\
    &-\sqrt{13} - \sqrt{9 + 2\sqrt{17}} + \sqrt{9 - 2\sqrt{17}}
  \end{aligned}
$$

(3) 大きい順に

$$
  \begin{aligned}
    &\sqrt{13} + \sqrt{9 + 2\sqrt{17}} + \sqrt{9 - 2\sqrt{17}} \\
    &-\sqrt{13} + \sqrt{9 + 2\sqrt{17}} - \sqrt{9 - 2\sqrt{17}} \\
    &\sqrt{13} - \sqrt{9 + 2\sqrt{17}} - \sqrt{9 - 2\sqrt{17}} \\
    &-\sqrt{13} - \sqrt{9 + 2\sqrt{17}} + \sqrt{9 - 2\sqrt{17}}
  \end{aligned}
$$
