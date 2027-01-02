# 東京工業大学 2010年度入試 後期 理系 第2問

座標平面上で $y = (\log x)^2$ $(x > 0)$ の表す曲線を $C$ とし，$\alpha > 0$ に対し，点 $(\alpha, (\log\alpha)^2)$ における $C$ の接線を $L(\alpha)$ で表す。

(1) $C$ のグラフの概形を描け。

(2) $C$ と $L(\alpha)$ との共通点の個数を $n(\alpha)$ とする。$n(\alpha)$ を求めよ。

(3) $0 < \alpha < 1$ とし，$C$ と $L(\alpha)$ および $x$ 軸とで囲まれる領域の面積を $S(\alpha)$ とする。$S(\alpha)$ を求めよ。

## 答え

(1) $0 < x \leqq 1$ で減少，$x \geqq 1$ で増加し，$x = 1$ で極小値（最小値）$0$ をとる（$x$ 軸と点 $(1, 0)$ で接する）。$0 < x < e$ で下に凸，$x > e$ で上に凸で，変曲点は $(e, 1)$。$x \to +0$ のとき $y \to \infty$ で，$y$ 軸が漸近線。$x \to \infty$ のとき $y \to \infty$，$y' \to 0$。

![C のグラフの概形](answer-1.svg)

(2) $0 < \alpha \leqq 1$，$\alpha = e$ のとき $n(\alpha) = 1$。$1 < \alpha < e$，$\alpha > e$ のとき $n(\alpha) = 2$

(3) $S(\alpha) = 2 - \alpha\left\{(\log\alpha)^2 - 2\log\alpha + 2\right\} + \dfrac{\alpha(\log\alpha)^3}{4}$
