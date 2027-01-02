# 一橋大学 1995年度入試 文系 第3問

座標平面上の直線 $x = 1$ を行列 $\begin{pmatrix} t & 1 \\ t^3 & 3t^2 \end{pmatrix}$ の表す一次変換でうつした直線を $\ell_t$ で表す。$t$ が $0 \leqq t \leqq 1$ の範囲を動くとき，直線 $\ell_t$ の通りうる点の存在範囲を求め，それを図示せよ。

## 答え

次の不等式を満たす点 $(x, y)$ の全体（境界はすべて含む）。

- $x \leqq 0$ のとき $3x - 2 \leqq y \leqq 0$
- $0 \leqq x \leqq \dfrac{2}{3}$ のとき $3x - 2 \leqq y \leqq x^3$
- $\dfrac{2}{3} \leqq x \leqq 1$ のとき $0 \leqq y \leqq x^3$
- $x \geqq 1$ のとき $0 \leqq y \leqq 3x - 2$

境界は，$x$ 軸，直線 $y = 3x - 2$，曲線 $y = x^3$ の $0 \leqq x \leqq 1$ の部分からなる。$x$ 軸と直線 $y = 3x - 2$ は点 $\left(\dfrac{2}{3}, 0\right)$ で交わり，曲線 $y = x^3$ は原点で $x$ 軸に，点 $(1, 1)$ で直線 $y = 3x - 2$ に接する。

![存在範囲の図](answer.svg)
