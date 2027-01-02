# 大阪大学 2004年度入試 後期 理系 第3問

関数

$$
  f(x) = -x^2\log x \quad (x > 0)
$$

を考える。ただし対数は自然対数とする。

(1) 曲線 $y = f(x)$ 上の点 $(a, f(a))$ における接線が原点を通るとき，接線の方程式および接点の座標を求めよ。

(2) $p$ を (1) で求めた接線の傾きとするとき，$x > 0$ において

$$
  -x\log x \leqq p
$$

が成り立つことを示せ。

(3) 極限 $\displaystyle\lim_{x \to 0} f(x)$ を求めよ。

(4) 積分

$$
  S(b) = \int_b^1 \left|f(x) - \frac{1}{2}x^2\right| dx \quad (0 < b \leqq 1)
$$

を考える。このとき $\displaystyle\lim_{b \to 0} S(b)$ を求めよ。

## 答え

(1) 接線の方程式は $y = \dfrac{1}{e}x$，接点の座標は $\left(\dfrac{1}{e}, \dfrac{1}{e^2}\right)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $0$

(4) $\dfrac{1}{18} + \dfrac{2}{9e\sqrt{e}}$
