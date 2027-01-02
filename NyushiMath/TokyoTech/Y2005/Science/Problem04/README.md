# 東京工業大学 2005年度入試 理系 第4問

実数 $x$，$y$ が $x^2 + y^2 \leqq 1$ を満たしながら変化するとする。

(1) $s = x + y$，$t = xy$ とするとき，点 $(s, t)$ の動く範囲を $st$ 平面上に図示せよ。

(2) 負でない定数 $m \geqq 0$ をとるとき，$xy + m(x + y)$ の最大値，最小値を $m$ を用いて表せ。

## 答え

(1) 連立不等式 $\dfrac{s^2 - 1}{2} \leqq t \leqq \dfrac{s^2}{4}$，$-\sqrt{2} \leqq s \leqq \sqrt{2}$ の表す領域（境界を含む）。上側の境界は放物線 $t = \dfrac{s^2}{4}$，下側の境界は放物線 $t = \dfrac{s^2 - 1}{2}$ で，$2$ つの放物線は領域の両端の点 $\left(\pm\sqrt{2}, \dfrac{1}{2}\right)$ で交わる。放物線 $t = \dfrac{s^2}{4}$ は原点を頂点とし，放物線 $t = \dfrac{s^2 - 1}{2}$ は点 $\left(0, -\dfrac{1}{2}\right)$ を頂点として $s$ 軸と $2$ 点 $(\pm 1, 0)$ で交わる。

![点 (s, t) の動く範囲の図](answer-1.svg)

(2) 最大値は $\dfrac{1}{2} + \sqrt{2}m$。最小値は

$$
  \begin{cases}
    -\dfrac{m^2 + 1}{2} & (0 \leqq m \leqq \sqrt{2}) \\
    \dfrac{1}{2} - \sqrt{2}m & (m \geqq \sqrt{2})
  \end{cases}
$$
