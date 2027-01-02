# 東北大学 2007年度入試 理系 第6問

$a > 0$ に対し

$$
  I_0(a) = \int_0^a \sqrt{1 + x} \, dx, \quad I_n(a) = \int_0^a x^n\sqrt{1 + x} \, dx \quad (n = 1, 2, \ldots)
$$

とおく。

(1) $\displaystyle\lim_{a \to \infty} a^{-\frac{3}{2}} I_0(a)$ を求めよ。

(2) 漸化式

$$
  I_n(a) = \frac{2}{3 + 2n}a^n(1 + a)^{\frac{3}{2}} - \frac{2n}{3 + 2n}I_{n-1}(a) \quad (n = 1, 2, \ldots)
$$

を示せ。

(3) 自然数 $n$ に対して，$\displaystyle\lim_{a \to \infty} a^{-\left(\frac{3}{2} + n\right)} I_n(a)$ を求めよ。

## 答え

(1) $\dfrac{2}{3}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{2}{3 + 2n}$
