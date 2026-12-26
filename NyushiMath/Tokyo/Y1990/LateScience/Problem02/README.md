# 東京大学 1990年度入試 後期 理科 第2問

$$
  A = \begin{pmatrix}
    \frac{1}{2} & -\frac{\sqrt{3}}{2} \\
    \frac{\sqrt{3}}{2} & \frac{1}{2}
  \end{pmatrix}
$$

とし，$\mathrm{P}_0$ を $xy$ 平面上の原点とする。$i = 1, \ldots, 6$ に対して，$a_i$ を正の実数とし，

$$
  \begin{pmatrix}
    x_i \\
    y_i
  \end{pmatrix}
  = A^i
  \begin{pmatrix}
    a_i \\
    0
  \end{pmatrix}
$$

とおいたとき，点 $\mathrm{P}_i$ を $\overrightarrow{\mathrm{P}_{i-1}\mathrm{P}_i} = (x_i, y_i)$ となるように定める。ただし，このとき $\mathrm{P}_6 = \mathrm{P}_0$ となっているものとする。$\mathrm{P}_0$，$\mathrm{P}_1$，$\ldots$，$\mathrm{P}_6$ を順に結んで得られる六角形を $H$ とおく。

(1) $a_1 - a_4 = a_5 - a_2 = a_3 - a_6$ であることを示せ。

(2) $\displaystyle\sum_{i=1}^6 a_i = 6$，$a_1 - a_4 = 1$ とするとき，$H$ の面積の最大値を求めよ。

(3) $\displaystyle\sum_{i=1}^6 a_i = 6$ とするとき，$H$ の面積の最大値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{11\sqrt{3}}{8}$

(3) $\dfrac{3\sqrt{3}}{2}$
