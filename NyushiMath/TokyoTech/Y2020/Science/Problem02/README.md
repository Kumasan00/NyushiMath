# 東京工業大学 2020年度入試 理系 第2問

複素数平面上の異なる $3$ 点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ を複素数 $\alpha$，$\beta$，$\gamma$ で表す。ここで $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ は同一直線上にないと仮定する。

(1) $\triangle\mathrm{ABC}$ が正三角形となる必要十分条件は，

$$
  \alpha^2 + \beta^2 + \gamma^2 = \alpha\beta + \beta\gamma + \gamma\alpha
$$

であることを示せ。

(2) $\triangle\mathrm{ABC}$ が正三角形のとき，$\triangle\mathrm{ABC}$ の外接円上の点 $\mathrm{P}$ を任意にとる。このとき，

$$
  \mathrm{AP}^2 + \mathrm{BP}^2 + \mathrm{CP}^2
$$

および

$$
  \mathrm{AP}^4 + \mathrm{BP}^4 + \mathrm{CP}^4
$$

を外接円の半径 $R$ を用いて表せ。ただし $2$ 点 $\mathrm{X}$，$\mathrm{Y}$ に対し，$\mathrm{XY}$ とは線分 $\mathrm{XY}$ の長さを表す。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\mathrm{AP}^2 + \mathrm{BP}^2 + \mathrm{CP}^2 = 6R^2$，$\mathrm{AP}^4 + \mathrm{BP}^4 + \mathrm{CP}^4 = 18R^4$
