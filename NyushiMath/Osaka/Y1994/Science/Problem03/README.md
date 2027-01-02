# 大阪大学 1994年度入試 理系 第3問

$\alpha$，$\beta$ を $0 < \alpha < \beta < \pi$ を満たす定数とし，$t$ を変数とする。空間内の曲線 $(x(t), y(t), z(t))$ を

$$
  \begin{aligned}
    x(t) &= \sin(t + \alpha), \\
    y(t) &= \sin(t + \beta), \\
    z(t) &= \sin t
  \end{aligned}
$$

で定める。ただし $t$ は $0 \leqq t < 2\pi$ の範囲で動くこととする。

(1) この曲線は原点を通る平面に含まれることを示し，その平面の方程式を求めよ。

(2) $\alpha = \theta$，$\beta = 2\theta$ とおき，$\theta$ を $0 < \theta < \dfrac{\pi}{2}$ の範囲で動かすとき，(1) で求めた平面と点 $(-1, 2, 0)$ との距離の最大値を求めよ。

## 答え

(1) 平面の方程式は $x\sin\beta - y\sin\alpha - z\sin(\beta - \alpha) = 0$。平面に含まれることは証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\sqrt{3}$
