# 九州大学 1989年度入試 理系 第1問

関数 $f(x)$ は，$\displaystyle f(x) = \int_0^x f(t)(f(t) - 1) \, dt + \frac{1}{3}$ を満たすものとする。

(1) $f(x)$ を求めよ。

(2) 曲線 $y = f(x)$ の凹凸および変曲点を調べ，概形をえがけ。

## 答え

(1) $f(x) = \dfrac{1}{1 + 2e^x}$

(2) $x < -\log 2$ で上に凸，$x > -\log 2$ で下に凸で，変曲点は $\left(-\log 2, \dfrac{1}{2}\right)$。$f(x)$ はつねに減少し，$y$ 軸と点 $\left(0, \dfrac{1}{3}\right)$ で交わる。$\displaystyle\lim_{x \to -\infty} f(x) = 1$，$\displaystyle\lim_{x \to \infty} f(x) = 0$ で，漸近線は $2$ 直線 $y = 1$，$y = 0$（$x$ 軸）。曲線はこの $2$ 直線の間にある。

![y = f(x) のグラフ](answer-2.svg)
