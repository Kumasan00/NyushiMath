# 大阪大学 1990年度入試 後期 理学部 第1問

(1) $\displaystyle\lim_{x \to 0} \dfrac{1 - \cos x}{x^2} = \dfrac{1}{2}$ を証明せよ。

(2) $0 < x < \pi$ のとき $x - \sin x < x(1 - \cos x)$ が成り立つことを証明せよ。

(3) $a > 0$ とする。曲線 $y = \sqrt{x + a}\, \sin\dfrac{x}{a}$（$0 \leqq x \leqq 1$）を $x$ 軸のまわりに回転してできる回転体の体積を $V(a)$ とする。$V(a)$ の値を求めよ。

(4) $\displaystyle\lim_{a \to \infty} V(a)$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $V(a) = \dfrac{\pi}{2}\left\{a + \dfrac{1}{2} - \dfrac{a(a + 1)}{2}\sin\dfrac{2}{a} + \dfrac{a^2}{4}\left(1 - \cos\dfrac{2}{a}\right)\right\}$

(4) $\displaystyle\lim_{a \to \infty} V(a) = 0$
