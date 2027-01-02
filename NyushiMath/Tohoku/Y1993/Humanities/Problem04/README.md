# 東北大学 1993年度入試 文系 第4問

次の $2$ つの等式を同時に満たす関数 $f(x)$ と $g(x)$ を考える。

$$
  f(x) = x^2 + \int_{-1}^{1} (x - t)g(t) \, dt, \quad g(x) = \int_{-1}^{1} \left\{\frac{3}{2} f(t - x) + xg(t)\right\} dt
$$

(1) $f(x)$ は $x$ の $2$ 次式であることを示せ。

(2) $f(x)$ と $g(x)$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $f(x) = x^2 - \dfrac{4}{7}x - \dfrac{16}{21}$，$g(x) = 3x^2 + \dfrac{8}{7}x - \dfrac{9}{7}$
