# 神戸大学 2026年度入試 後期 理系 第2問

関数 $f(x)$ を

$$
  f(x) = \tan x-\frac{x^2}{2} \quad \left(-\frac{\pi}{2} < x < \frac{\pi}{2}\right)
$$

で定める。以下の問に答えよ。（配点 $30$ 点）

(1) $0 \leqq x \leqq 1$ において $f'(x) > 0$ であることを証明せよ。

(2) $0 \leqq x \leqq 1$ における $y = f(x)$ の逆関数を $x = g(y)$ とし，$a = f\left(\dfrac{\pi}{4}\right) = 1-\dfrac{\pi^2}{32}$ とするとき，

$$
  \frac{dg}{dy}(a), \quad \frac{d^2g}{dy^2}(a)
$$

をそれぞれ求めよ。

(3) $g(y)$ は (2) のものとする。定積分

$$
  \int_{f(0)}^{f(1)}g(y)\, dy
$$

を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{dg}{dy}(a) = \dfrac{4}{8-\pi}$，$\dfrac{d^2g}{dy^2}(a) = -\dfrac{192}{(8-\pi)^3}$。

(3) $\tan 1+\log(\cos 1)-\dfrac{1}{3}$。
