# 大阪大学 2002年度入試 後期 理系 第1問

図のような平行六面体 $\mathrm{ABCD}\text{-}\mathrm{EFGH}$ を考える。

![平行六面体 ABCD-EFGH](figure.svg)

（図：平行四辺形 $\mathrm{ABCD}$ を底面，平行四辺形 $\mathrm{EFGH}$ を上面とする平行六面体。辺 $\mathrm{AE}$，$\mathrm{BF}$，$\mathrm{CG}$，$\mathrm{DH}$ が平行で，$\mathrm{E}$，$\mathrm{F}$，$\mathrm{G}$，$\mathrm{H}$ がそれぞれ $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ の上にある。）

$\overrightarrow{\mathrm{AB}} = \vec{a}$，$\overrightarrow{\mathrm{AD}} = \vec{b}$，$\overrightarrow{\mathrm{AE}} = \vec{c}$ とおく。点 $\mathrm{P}$，$\mathrm{Q}$，$\mathrm{R}$，$\mathrm{S}$ をそれぞれ辺 $\mathrm{AB}$，$\mathrm{EH}$，$\mathrm{HG}$，$\mathrm{CG}$ 上に

$$
  \begin{aligned}
    \overrightarrow{\mathrm{AP}} &= x\overrightarrow{\mathrm{AB}} \quad (0 < x < 1) \\
    \overrightarrow{\mathrm{EQ}} &= y\overrightarrow{\mathrm{EH}} \quad (0 < y < 1) \\
    \overrightarrow{\mathrm{HR}} &= x\overrightarrow{\mathrm{HG}} \\
    \overrightarrow{\mathrm{CS}} &= z\overrightarrow{\mathrm{CG}} \quad (0 < z < 1)
  \end{aligned}
$$

となるようにとる。$4$ 点 $\mathrm{P}$，$\mathrm{Q}$，$\mathrm{R}$，$\mathrm{S}$ が同一平面上にあるとき，次の問いに答えよ。

(1) $z$ を $x$，$y$ を用いて表せ。

(2) $x$，$y$ がみたす不等式を求め，その表す領域を図示せよ。

(3) 線分 $\mathrm{QS}$ と $\mathrm{PR}$ の交点を $\mathrm{T}$ とする。$\overrightarrow{\mathrm{PT}} = t\overrightarrow{\mathrm{PR}}$ と表すとき $t$ を $x$，$y$ を用いて表せ。

## 答え

(1) $z = \dfrac{2x + y - xy - 1}{x}$

(2) $2x + y - xy - 1 > 0$，$0 < x < 1$，$0 < y < 1$。$xy$ 平面の正方形 $0 < x < 1$，$0 < y < 1$ のうち，双曲線 $y = 2 - \dfrac{1}{1 - x}$ より上側の部分で，境界は含まない。この双曲線は，正方形の頂点 $(0, 1)$ と辺上の点 $\left(\dfrac{1}{2}, 0\right)$ を通り，その間で上に凸で単調に減少する。

![x，y の領域の図](answer-2.svg)

(3) $t = x + y - xy$
