# 名古屋大学 2000年度入試 後期 工学部 第1問

下図に示すように，$y$ 軸上の点 $\mathrm{A}(0, a)$ に中心を持つ半径 $a$ ($> 0$) の円 $x^2 + (y - a)^2 = a^2$ がある。この円の $|x| \leqq \dfrac{\sqrt{3}}{2}a$，$0 \leqq y \leqq \dfrac{a}{2}$ を満たす円弧 $\mathrm{BC}$ に，直線 $y = a$ 上の $0 < |t| \leqq \dfrac{\sqrt{3}}{2}a$ を満たす任意の点 $\mathrm{P}(t, a)$ から $y$ 軸に平行に円弧に下ろした直線が円弧 $\mathrm{BC}$ と交わる点を $\mathrm{Q}$ とする。つぎに，線分 $\mathrm{QA}$ に関して $\angle\mathrm{PQA} = \angle\mathrm{AQS}$ となるように点 $\mathrm{Q}$ から引いた直線と $y$ 軸との交点を $\mathrm{S}(0, s)$ とする。

![円弧 BC と点 A，P，Q，S の位置](figure.svg)

（図：円弧 $\mathrm{BC}$ は，円の下側の，原点 $\mathrm{O}$ を最下点とする弧で，左端の $\mathrm{B}$ の $x$ 座標は $-\dfrac{\sqrt{3}}{2}a$，右端の $\mathrm{C}$ の $x$ 座標は $\dfrac{\sqrt{3}}{2}a$ である。$t > 0$ の場合がかかれていて，直線 $y = a$ 上の点 $\mathrm{P}$ の真下の円弧上に $\mathrm{Q}$ があり，$y$ 軸上の点 $\mathrm{S}$ は $\mathrm{A}$ と $\mathrm{O}$ の間にある。線分 $\mathrm{QA}$ は $\angle\mathrm{PQS}$ を $2$ 等分し，$\mathrm{Q}$ における円の接線と垂直である。）

つぎの問に答えよ。

(1) 点 $\mathrm{S}$ の $y$ 座標 $s$ を $t$ の関数として導け。

(2) 前問において $X = \dfrac{t}{a}$，$Y = \dfrac{a}{a - s}$ とおく。$X$ と $Y$ の関係を求めよ。

また，点 $\mathrm{P}$ の $x$ 座標 $t$ を $0 < |t| \leqq \dfrac{\sqrt{3}}{2}a$ の範囲で変化させたとき，点 $(X, Y)$ が描く軌跡を図示せよ。

(3) 線分 $\mathrm{PQ}$ と線分 $\mathrm{QS}$ の長さの和を $L$ とする。$L$ の最小値を与える $t$ の値とそのときの $L$ の値を求めよ。

## 答え

(1) $s = a - \dfrac{a^2}{2\sqrt{a^2 - t^2}}$

(2) $Y = 2\sqrt{1 - X^2}$，すなわち $X^2 + \dfrac{Y^2}{4} = 1$（$Y > 0$）。軌跡は，楕円 $X^2 + \dfrac{Y^2}{4} = 1$ の $Y \geqq 1$ の部分から点 $(0, 2)$ を除いたもの。両端の点 $\left(\pm\dfrac{\sqrt{3}}{2}, 1\right)$ は含む。

![点 (X, Y) の軌跡](answer-2.svg)

(3) $t = \pm\dfrac{\sqrt{2}}{2}a$ のとき $L = \sqrt{2}a$
