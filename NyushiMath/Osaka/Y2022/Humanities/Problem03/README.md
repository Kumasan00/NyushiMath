# 大阪大学 2022年度入試 文系 第3問

以下の問いに答えよ。

(1) 実数 $\alpha$，$\beta$ に対し，

$$
  \int_\alpha^\beta (x - \alpha)(x - \beta)\, dx = \frac{(\alpha - \beta)^3}{6}
$$

が成り立つことを示せ。

(2) $a$，$b$ を $b > a^2$ を満たす定数とし，座標平面上に点 $\mathrm{A}(a, b)$ をとる。さらに，点 $\mathrm{A}$ を通り，傾きが $k$ の直線を $\ell$ とし，直線 $\ell$ と放物線 $y = x^2$ で囲まれた部分の面積を $S(k)$ とする。$k$ が実数全体を動くとき，$S(k)$ の最小値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{4}{3}(b - a^2)\sqrt{b - a^2}$
