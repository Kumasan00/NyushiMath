# 大阪大学 2002年度入試 文系 第3問

平面上に原点 $\mathrm{O}$ を中心とする半径 $1$ の円 $K_1$ を考える。$K_1$ の直径を $1$ つとり，その両端を $\mathrm{A}$，$\mathrm{B}$ とする。円 $K_1$ の周上の任意の点 $\mathrm{Q}$ に対し，線分 $\mathrm{QA}$ を $1 : 2$ の比に内分する点を $\mathrm{R}$ とする。いま $k$ を正の定数として，

$$
  \vec{p} = \overrightarrow{\mathrm{AQ}} + k\overrightarrow{\mathrm{BR}}
$$

とおく。ただし，$\mathrm{Q} = \mathrm{A}$ のときは $\mathrm{R} = \mathrm{A}$ とする。また，$\overrightarrow{\mathrm{OA}} = \vec{a}$，$\overrightarrow{\mathrm{OQ}} = \vec{q}$ とおく。

(1) $\overrightarrow{\mathrm{BR}}$ を $\vec{a}$，$\vec{q}$ を用いて表せ。

(2) 点 $\mathrm{Q}$ が円 $K_1$ の周上を動くとき，$\overrightarrow{\mathrm{OP}} = \vec{p}$ となるような点 $\mathrm{P}$ がえがく図形を $K_2$ とする。$K_2$ は円であることを示し，中心の位置ベクトルと半径を求めよ。

(3) 円 $K_2$ の内部に点 $\mathrm{A}$ が含まれるような $k$ の値の範囲を求めよ。

## 答え

(1) $\overrightarrow{\mathrm{BR}} = \dfrac{4}{3}\vec{a} + \dfrac{2}{3}\vec{q}$

(2) 円であることは証明問題（[Solution.lean](Solution.lean) の `part2`）。中心の位置ベクトルは $\left(\dfrac{4}{3}k - 1\right)\vec{a}$，半径は $\dfrac{2}{3}k + 1$

(3) $\dfrac{1}{2} < k < \dfrac{9}{2}$
