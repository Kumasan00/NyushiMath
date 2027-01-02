# 東北大学 2015年度入試 後期 理系 第6問

$n$ を自然数とし，

$$
  I_n = \int_0^1 \frac{dx}{\sqrt{1 + x^n}}, \quad J_n = \int_0^1 \log\left(\sqrt{1 + x^n} + 1\right) \, dx
$$

とおく。ただし，対数は自然対数とする。

(1) 実数 $t \geqq 0$ に対し，次の不等式が成り立つことを示せ。

$$
  \log\left(\frac{\sqrt{1 + t} + 1}{2}\right) \leqq \frac{t}{2(\sqrt{1 + t} + 1)}
$$

(2) 次の不等式が成り立つことを示せ。

$$
  0 \leqq J_n - \log 2 \leqq \frac{1}{4(n + 1)}
$$

(3) 導関数 $\dfrac{d}{dx}\log\left(\sqrt{1 + x^n} + 1\right)$ を求めよ。

(4) 極限値 $\displaystyle\lim_{n \to \infty} n(1 - I_n)$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{nx^{n-1}}{2\sqrt{1 + x^n}\left(\sqrt{1 + x^n} + 1\right)}$

(4) $2\log\dfrac{1 + \sqrt{2}}{2}$
