# 名古屋大学 1991年度入試 理系 第3問

関数 $f_n(x)$ $(n = 1, 2, \ldots)$ を次によって定める。

$$
  f_1(x) = x, \quad f_n(x) = x + \frac{1}{2}\int_0^1 e^{-x+y} f_{n-1}(y) \, dy \quad (n = 2, 3, \ldots)
$$

このとき，次の問に答えよ。

(1) $f_2(x)$ を求めよ。

(2) $f_n(x)$ を求めよ。

(3) $\displaystyle\lim_{n \to \infty} f_n(x)$ を求めよ。

## 答え

(1) $f_2(x) = x + \dfrac{1}{2}e^{-x}$

(2) $f_n(x) = x + \left\{1 - \left(\dfrac{1}{2}\right)^{n-1}\right\}e^{-x}$

(3) $x + e^{-x}$
