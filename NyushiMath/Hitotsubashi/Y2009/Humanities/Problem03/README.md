# 一橋大学 2009年度入試 文系 第3問

$p$，$q$ を実数とする。放物線 $y = x^2 - 2px + q$ が，中心 $(p, 2q)$ で半径 $1$ の円と中心 $(p, p)$ で半径 $1$ の円の両方と共有点をもつ。この放物線の頂点が存在しうる領域を $xy$ 平面上に図示せよ。

## 答え

連立不等式

$$
  \begin{cases}
    -2x^2 - 1 \leqq y \leqq -2x^2 + \dfrac{5}{4} \\[1ex]
    x - \dfrac{5}{4} \leqq y \leqq x + 1
  \end{cases}
$$

の表す領域（境界を含む）。

直線 $y = x - \dfrac{5}{4}$ と放物線 $y = -2x^2 + \dfrac{5}{4}$ の交点の $x$ 座標は $x_1 = \dfrac{-1 - \sqrt{21}}{4}$，$x_4 = \dfrac{-1 + \sqrt{21}}{4}$ である。直線 $y = x + 1$ と放物線 $y = -2x^2 + \dfrac{5}{4}$ の交点の $x$ 座標と，直線 $y = x - \dfrac{5}{4}$ と放物線 $y = -2x^2 - 1$ の交点の $x$ 座標は，ともに $x_2 = \dfrac{-1 - \sqrt{3}}{4}$，$x_3 = \dfrac{-1 + \sqrt{3}}{4}$ である。

領域の上側の境界は，$x_1 \leqq x \leqq x_2$ と $x_3 \leqq x \leqq x_4$ で放物線 $y = -2x^2 + \dfrac{5}{4}$，$x_2 \leqq x \leqq x_3$ で直線 $y = x + 1$ である。下側の境界は，$x_1 \leqq x \leqq x_2$ と $x_3 \leqq x \leqq x_4$ で直線 $y = x - \dfrac{5}{4}$，$x_2 \leqq x \leqq x_3$ で放物線 $y = -2x^2 - 1$ である。

![領域の図](answer.svg)
