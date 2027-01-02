# 北海道大学 1995年度入試 文系 第2問

$f$ をつぎの行列 $A$ で与えられる一次変換とする。

$$
  A = \begin{pmatrix}
    \frac{3}{4} & -\frac{1}{4} \\
    -\frac{1}{4} & \frac{3}{4}
  \end{pmatrix}
$$

(1) 点 $\mathrm{P}(x, y)$，$(x^2 + y^2 = 2)$ が，$f(\mathrm{P}) = \mathrm{P}$ をみたすとき，$\mathrm{P}$ の座標を求めよ。

(2) 点 $\mathrm{P}_0(x_0, y_0)$ を出発点とし，点 $\mathrm{P}_n(x_n, y_n)$ を $\mathrm{P}_{n+1} = f(\mathrm{P}_n)$ によって順に定める。$(x_0, y_0) = (1, 1)$ のとき，$\mathrm{P}_n$ の座標は $\left(\left(\dfrac{1}{2}\right)^n, \left(\dfrac{1}{2}\right)^n\right)$ となることを示せ。

(3) $(x_0, y_0) = (2, 0)$ のとき $\mathrm{P}_n$ の座標を求めよ。

## 答え

(1) $(1, -1)$，$(-1, 1)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\left(\left(\dfrac{1}{2}\right)^n + 1, \left(\dfrac{1}{2}\right)^n - 1\right)$
