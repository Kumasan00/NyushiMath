# 東北大学 2025年度入試 後期 理系 第3問

$xy$ 平面上に $4$ 点 $\mathrm{A}(-1, 0)$，$\mathrm{B}(0, 1)$，$\mathrm{O}(0, 0)$，$\mathrm{P}(1, 1)$ がある。$a$，$b$ を実数とし，$a$ は $0 \leqq a \leqq 1$ を満たすとする。また，放物線 $y = (x - a)^2 - b$ が線分 $\mathrm{OP}$ および線分 $\mathrm{AB}$ の両方と共有点をもつような $a$，$b$ の組 $(a, b)$ の全体からなる集合を $E$ とする。$ab$ 平面上に $E$ を図示せよ。

## 答え

$E$ は $ab$ 平面上の，$0 \leqq a \leqq 1$ の範囲にある，境界を含む次の領域である。

$$
  E = \left\{(a, b) \,\middle|\, 0 \leqq a \leqq \frac{1}{2},\ -a - \frac{1}{4} \leqq b \leqq a^2\right\} \cup \left\{(a, b) \,\middle|\, \frac{1}{2} \leqq a \leqq 1,\ a^2 - 1 \leqq b \leqq a^2\right\}
$$

上側の境界は放物線 $b = a^2$（原点 $(0, 0)$ から点 $(1, 1)$ まで）。下側の境界は，点 $\left(0, -\dfrac{1}{4}\right)$ から直線 $b = -a - \dfrac{1}{4}$ に沿って点 $\left(\dfrac{1}{2}, -\dfrac{3}{4}\right)$ に至り，そこから放物線 $b = a^2 - 1$ に沿って点 $(1, 0)$ に至る。左端は線分 $a = 0$，$-\dfrac{1}{4} \leqq b \leqq 0$，右端は線分 $a = 1$，$0 \leqq b \leqq 1$ である。

![領域 E の図](answer.svg)
