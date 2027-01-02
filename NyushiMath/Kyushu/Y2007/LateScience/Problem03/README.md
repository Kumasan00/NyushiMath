# 九州大学 2007年度入試 後期 理系 第3問

関数

$$
  f(x) = \begin{cases}
    x \log x & (x > 0) \\
    0 & (x = 0) \\
    |x \log |x|| & (x < 0)
  \end{cases}
$$

について，以下の問いに答えよ。

(1) $t \geqq 0$ のとき，不等式 $e^t \geqq 1 + t + \dfrac{t^2}{2}$ が成り立つことを証明せよ。

(2) $\displaystyle\lim_{t \to +\infty} \frac{e^t}{t} = +\infty$ と $\displaystyle\lim_{x \to +0} x \log x = 0$ を証明せよ。

(3) $a$ を実数の定数とするとき，$x$ についての方程式 $f(x) = a$ の異なる実数解の個数を求めよ。

(4) $S = \displaystyle\lim_{c \to +0} \int_c^1 |f(x)| \, dx$ の値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $a < -\dfrac{1}{e}$ のとき $0$ 個，$a = -\dfrac{1}{e}$ のとき $1$ 個，$-\dfrac{1}{e} < a < 0$ または $a > \dfrac{1}{e}$ のとき $2$ 個，$a = 0$ または $a = \dfrac{1}{e}$ のとき $3$ 個，$0 < a < \dfrac{1}{e}$ のとき $4$ 個

(4) $S = \dfrac{1}{4}$
