# 名古屋大学 2015年度入試 文系 第3問

次の問に答えよ。

(1) $\left(\sqrt{9 + 2\sqrt{17}} + \sqrt{9 - 2\sqrt{17}}\right)^2$ を計算し，$2$ 重根号を用いない形で表せ。

(2) $\alpha = \sqrt{13} + \sqrt{9 + 2\sqrt{17}} + \sqrt{9 - 2\sqrt{17}}$ とするとき，整数係数の $4$ 次多項式 $f(x)$ で $f(\alpha) = 0$ となるもののうち，$x^4$ の係数が $1$ であるものを求めよ。

(3) $8$ つの実数

$$
  \pm\sqrt{13} \pm \sqrt{9 + 2\sqrt{17}} \pm \sqrt{9 - 2\sqrt{17}}
$$

（ただし，複号 $\pm$ はすべての可能性にわたる）の中で，(2) で求めた $f(x)$ に対して方程式 $f(x) = 0$ の解となるものをすべて求めよ。

(2)(3) が理系 第2問 (1)(2) と共通。(1) は文系のみの設問。[理系 第2問](../../Science/Problem02/README.md)・[共通の Lean ファイル](../../Common/NestedRadicalQuartic/Solution.lean)

## 答え

(1) $18 + 2\sqrt{13}$

(2) $f(x) = x^4 - 62x^2 - 104x - 27$

(3) 次の $4$ つ。

$$
  \begin{aligned}
    &\sqrt{13} + \sqrt{9 + 2\sqrt{17}} + \sqrt{9 - 2\sqrt{17}} \\
    &\sqrt{13} - \sqrt{9 + 2\sqrt{17}} - \sqrt{9 - 2\sqrt{17}} \\
    &-\sqrt{13} + \sqrt{9 + 2\sqrt{17}} - \sqrt{9 - 2\sqrt{17}} \\
    &-\sqrt{13} - \sqrt{9 + 2\sqrt{17}} + \sqrt{9 - 2\sqrt{17}}
  \end{aligned}
$$
