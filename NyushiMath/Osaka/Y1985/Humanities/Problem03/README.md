# 大阪大学 1985年度入試 文系 第3問

$xy$ 平面において，曲線 $y = x^2$ と正方形 $\{(x, y) : a \leqq x \leqq a + 1,\ b \leqq y \leqq b + 1\}$ が共通点をもつとき，点 $(a, b)$ の存在する範囲を求め，これを図示せよ。

## 答え

点 $(a, b)$ の存在する範囲は

$$
  \begin{cases}
    (a + 1)^2 - 1 \leqq b \leqq a^2 & (a \leqq -1) \\[1ex]
    -1 \leqq b \leqq a^2 & \left(-1 \leqq a \leqq -\dfrac{1}{2}\right) \\[1ex]
    -1 \leqq b \leqq (a + 1)^2 & \left(-\dfrac{1}{2} \leqq a \leqq 0\right) \\[1ex]
    a^2 - 1 \leqq b \leqq (a + 1)^2 & (a \geqq 0)
  \end{cases}
$$

$ab$ 平面で，上の境界は放物線 $b = a^2$ の $a \leqq -\dfrac{1}{2}$ の部分と放物線 $b = (a + 1)^2$ の $a \geqq -\dfrac{1}{2}$ の部分を点 $\left(-\dfrac{1}{2}, \dfrac{1}{4}\right)$ でつないだもの，下の境界は放物線 $b = (a + 1)^2 - 1$ の $a \leqq -1$ の部分，$2$ 点 $(-1, -1)$，$(0, -1)$ を結ぶ線分，放物線 $b = a^2 - 1$ の $a \geqq 0$ の部分をつないだものである。求める範囲はこの $2$ つの境界にはさまれた部分で，境界はすべて含む。直線 $a = -\dfrac{1}{2}$ に関して対称で，左右に限りなくのびる。

![点 (a, b) の存在する範囲の図](answer.svg)
