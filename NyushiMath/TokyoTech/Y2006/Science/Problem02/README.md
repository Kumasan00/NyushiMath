# 東京工業大学 2006年度入試 理系 第2問

以下の問に答えよ。

(1) $a$，$b$ を正の定数とし，$g(t) = \dfrac{1}{b}t^a - \log t$ とおく。$t > 0$ における関数 $g(t)$ の増減を調べ極値を求めよ。

(2) $m$ を正の定数とし，$xy$ 座標平面において条件

(a) $y > x > 0$；

(b) すべての $t > 0$ に対し $\dfrac{1}{y}t^x - \log t \geqq m$

を満たす点 $(x, y)$ からなる領域を $D$ とする。$D$ の概形を図示せよ。

(3) (2) の領域 $D$ の面積を求めよ。

## 答え

(1) $0 < t \leqq \left(\dfrac{b}{a}\right)^{\frac{1}{a}}$ で減少し，$t \geqq \left(\dfrac{b}{a}\right)^{\frac{1}{a}}$ で増加する。$t = \left(\dfrac{b}{a}\right)^{\frac{1}{a}}$ のとき極小値 $\dfrac{1}{a}\left(1 + \log\dfrac{a}{b}\right)$ をとり，極大値はない。

(2) 連立不等式 $0 < x < \dfrac{1}{m}$，$x < y \leqq xe^{1 - mx}$ の表す領域。直線 $y = x$ と曲線 $y = xe^{1 - mx}$ は $2$ 点 $(0, 0)$，$\left(\dfrac{1}{m}, \dfrac{1}{m}\right)$ で交わり，$D$ はこの $2$ 点の間で直線と曲線に挟まれた部分である。曲線は $0 \leqq x \leqq \dfrac{1}{m}$ で増加し上に凸で，原点での接線の傾きは $e$，点 $\left(\dfrac{1}{m}, \dfrac{1}{m}\right)$ での接線は $x$ 軸に平行である。境界は，曲線 $y = xe^{1 - mx}$ の上の点は含み，直線 $y = x$ の上の点（$2$ つの交点も）は含まない。

![領域 D の図](answer-2.svg)

(3) $\dfrac{2e - 5}{2m^2}$
