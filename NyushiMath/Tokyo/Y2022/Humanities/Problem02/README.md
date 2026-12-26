# 東京大学 2022年度入試 文科 第2問

$y = x^3 - x$ により定まる座標平面上の曲線を $C$ とする。$C$ 上の点 $\mathrm{P}(\alpha, \alpha^3 - \alpha)$ を通り，点 $\mathrm{P}$ における $C$ の接線と垂直に交わる直線を $\ell$ とする。$C$ と $\ell$ は相異なる $3$ 点で交わるとする。

(1) $\alpha$ のとりうる値の範囲を求めよ。

(2) $C$ と $\ell$ の点 $\mathrm{P}$ 以外の $2$ つの交点の $x$ 座標を $\beta$，$\gamma$ とする。ただし $\beta < \gamma$ とする。$\beta^2 + \beta\gamma + \gamma^2 - 1 \neq 0$ となることを示せ。

(3) (2) の $\beta$，$\gamma$ を用いて，

$$
  u = 4\alpha^3 + \frac{1}{\beta^2 + \beta\gamma + \gamma^2 - 1}
$$

と定める。このとき，$u$ のとりうる値の範囲を求めよ。

## 答え

(1) $-\dfrac{\sqrt{3}}{3} < \alpha < \dfrac{\sqrt{3}}{3}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $-\dfrac{4\sqrt{3}}{9} < u \leqq 1$
