# 東京工業大学 2002年度入試 後期 理系 第1問

$n$ を自然数とする。

(1) 実数 $x$ に対して，

$$
  \sum_{k=0}^{n} (-1)^k x^{2k} - \frac{1}{1 + x^2}
$$

を求めよ。

(2) 不等式

$$
  \left| \sum_{k=0}^{n} \frac{(-1)^k}{2k + 1} - \int_0^1 \frac{dx}{1 + x^2} \right| \leqq \frac{1}{2n + 3}
$$

が成り立つことを示せ。

(3) 極限 $\displaystyle\lim_{n \to \infty} \sum_{k=0}^{n} \dfrac{(-1)^k}{2k + 1}$ を求めよ。

## 答え

(1) $\dfrac{(-1)^n x^{2n + 2}}{1 + x^2}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{\pi}{4}$
