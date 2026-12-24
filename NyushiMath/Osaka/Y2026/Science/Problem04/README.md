# 大阪大学 2026年度入試 理系 第4問

実数 $x$ に対して $f(x) = e^{-x} \cos x$ とする。ただし，$e$ は自然対数の底である。

(1) $0 \leqq x \leqq \dfrac{\pi}{2}$ のとき，不等式 $1 - x \leqq f(x) \leqq 1$ が成り立つことを示せ。

(2) $0 < a \leqq \dfrac{\pi}{2}$ をみたす実数 $a$ に対して

$$
  I(a) = \int_0^a \frac{(x + a) f(x)}{x^2 + a^2}\, dx
$$

とするとき，$\displaystyle\lim_{a \to +0} I(a)$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\displaystyle\lim_{a \to +0} I(a) = \dfrac{\pi}{4} + \dfrac{1}{2}\log 2$
