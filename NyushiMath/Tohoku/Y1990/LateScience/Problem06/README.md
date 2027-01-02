# 東北大学 1990年度入試 後期 理系 第6問

$$
  f(x) = x^2 - 2x + \frac{7}{16} \int_{-1}^{1} |f(x)| \, dx \tag*{(＃)}
$$

を満たす関数 $f(x)$ について考える。

(i) $k$ を負でない実数とするとき，不等式

$$
  \int_{-1}^{1} |x^2 - 2x + k| \, dx \geqq \frac{4}{3} + k
$$

が成り立つことを示せ。

(ii) $f(x) = x^2 - 2x + k$（$k \geqq 1$）の形の (＃) の解を求めよ。

(iii) $f(x) = x^2 - 2x + k$（$1 > k \geqq 0$）の形の (＃) の解は存在するか。存在するならその解を求め，存在しないならそのことを示せ。

## 答え

(i) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(ii) $f(x) = x^2 - 2x + \dfrac{7}{3}$

(iii) 存在しない（存在しないことの証明は [Solution.lean](Solution.lean) の `part3`）
