# 東北大学 1998年度入試 理系 第1問

(1) $f(x) = \dfrac{e^x}{e^x + 1}$ のとき，$y = f(x)$ の逆関数 $y = g(x)$ を求めよ。

(2) (1) の $f(x)$，$g(x)$ に対し，次の等式が成り立つことを示せ。

$$
  \int_a^b f(x) \, dx + \int_{f(a)}^{f(b)} g(x) \, dx = bf(b) - af(a)
$$

## 答え

(1) $g(x) = \log\dfrac{x}{1 - x}$（$0 < x < 1$）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
