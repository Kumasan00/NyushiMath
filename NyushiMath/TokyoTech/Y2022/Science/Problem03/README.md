# 東京工業大学 2022年度入試 理系 第3問

$\alpha$ は $0 < \alpha < \dfrac{\pi}{2}$ を満たす実数とする。$\angle\mathrm{A} = \alpha$ および $\angle\mathrm{P} = \dfrac{\pi}{2}$ を満たす直角三角形 $\mathrm{APB}$ が，次の $2$ つの条件 (a)，(b) を満たしながら，時刻 $t = 0$ から時刻 $t = \dfrac{\pi}{2}$ まで $xy$ 平面上を動くとする。

(a) 時刻 $t$ での点 $\mathrm{A}$，$\mathrm{B}$ の座標は，それぞれ $\mathrm{A}(\sin t, 0)$，$\mathrm{B}(0, \cos t)$ である。

(b) 点 $\mathrm{P}$ は第一象限内にある。

このとき，次の問いに答えよ。

(1) 点 $\mathrm{P}$ はある直線上を動くことを示し，その直線の方程式を $\alpha$ を用いて表せ。

(2) 時刻 $t = 0$ から時刻 $t = \dfrac{\pi}{2}$ までの間に点 $\mathrm{P}$ が動く道のりを $\alpha$ を用いて表せ。

(3) $xy$ 平面内において，連立不等式

$$
  x^2 - x + y^2 < 0, \quad x^2 + y^2 - y < 0
$$

により定まる領域を $D$ とする。このとき，点 $\mathrm{P}$ は領域 $D$ には入らないことを示せ。

## 答え

(1) $y = \dfrac{1}{\tan\alpha} x$。ある直線上を動くことは証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $2 - \sin\alpha - \cos\alpha$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
