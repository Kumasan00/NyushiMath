# 東北大学 1994年度入試 文系 第4問

$2$ 次関数 $f_n(x)$ $(n = 1, 2, \ldots)$ を次のように定義する。

$$
  f_1(x) = 3x^2, \quad f_2(x) = 3x^2 + 4x,
$$

$$
  f_n(x) = 3x^2 + 4x\int_{0}^{1} f_{n-1}(t) \, dt - \int_{0}^{1} f_{n-2}(t) \, dt \quad (n \geqq 3)
$$

(i) $a_1 = 0$，$\displaystyle a_n = \int_{0}^{1} f_{n-1}(t) \, dt$ $(n \geqq 2)$ とおくとき，$a_n$ を $a_{n-1}$ と $a_{n-2}$ で表す漸化式を求めよ。

(ii) $f_n(x)$ を求めよ。

## 答え

(i) $a_n = 2a_{n-1} - a_{n-2} + 1 \quad (n \geqq 3)$

(ii) $f_n(x) = 3x^2 + 2n(n - 1)x - \dfrac{(n - 1)(n - 2)}{2}$
