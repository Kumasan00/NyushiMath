# 名古屋大学 2006年度入試 後期 理学部 第1問

$p$，$q$ は自然数とする。

(i) 実数 $x$ に対して実数 $y = f(x)$ を定める関数 $f(x)$ が，任意の実数 $x$ に対して

$$
  f(x) - 2f(x + 1) + f(x + 2) > 0 \quad (\ast)
$$

を満たせば，任意の実数 $x$ に対して

$$
  f(x) - \frac{p + q}{q}f(x + p) + \frac{p}{q}f(x + p + q) > 0
$$

が成り立つことを示せ。

(ii) $a$，$b$，$c$ を

$$
  a - \frac{p + q}{q}b + \frac{p}{q}c > 0
$$

を満たす定数とする。このとき，$f(0) = a$，$f(p) = b$，$f(p + q) = c$ でかつ任意の実数 $x$ に対して $(\ast)$ を満たす $2$ 次関数 $f(x)$ を与えよ。

(iii) $h$，$k$ が実数で，$h = \dfrac{p + q}{q}$ と $k = \dfrac{p}{q}$ の両方が成り立つことはないものとする。このとき，任意の実数 $x$ に対して $(\ast)$ を満たすが，ある実数 $x$ に対しては

$$
  f(x) - hf(x + p) + kf(x + p + q) > 0
$$

が成り立たないような関数 $f(x)$ が存在することを証明せよ。

## 答え

(i) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(ii) $f(x) = \dfrac{qa - (p + q)b + pc}{pq(p + q)}x(x - p) + \dfrac{b - a}{p}x + a$

(iii) 証明問題（[Solution.lean](Solution.lean) の `part3`）
