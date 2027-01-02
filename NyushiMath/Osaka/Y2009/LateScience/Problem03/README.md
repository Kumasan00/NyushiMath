# 大阪大学 2009年度入試 後期 理系 第3問

$\mathrm{O}$ を原点とする $xyz$ 空間に $3$ 点 $\mathrm{A}(-2, -2, 0)$，$\mathrm{B}(6, -2, 0)$，$\mathrm{C}(-2, 4, 0)$ をとり，球 $S : x^2 + y^2 + (z - 4)^2 \leqq 4$ を考える。

(1) 三角形 $\mathrm{ABC}$ の周または内部の点を $\mathrm{P}$ とする。このとき，$\alpha + \beta + \gamma = 1$ となるような $0$ 以上の $3$ つの実数 $\alpha$，$\beta$，$\gamma$ を用いて

$$
  \overrightarrow{\mathrm{OP}} = \alpha\overrightarrow{\mathrm{OA}} + \beta\overrightarrow{\mathrm{OB}} + \gamma\overrightarrow{\mathrm{OC}}
$$

と表されることを示せ。

(2) 点 $\mathrm{P}$ が三角形 $\mathrm{ABC}$ の周および内部を，点 $\mathrm{Q}$ は球 $S$ の表面および内部を動くとき，線分 $\mathrm{PQ}$ の中点 $\mathrm{M}$ が動いてできる立体を $V$ とする。次に，$3$ 点 $\mathrm{A}'$，$\mathrm{B}'$，$\mathrm{C}'$ に対して，大きさ $1$ 以下のベクトル $\vec{r}$ と $\alpha + \beta + \gamma = 1$ となるような $0$ 以上の $3$ つの実数 $\alpha$，$\beta$，$\gamma$ を用いて

$$
  \overrightarrow{\mathrm{OR}} = \alpha\overrightarrow{\mathrm{OA}'} + \beta\overrightarrow{\mathrm{OB}'} + \gamma\overrightarrow{\mathrm{OC}'} + \vec{r}
$$

と表される点 $\mathrm{R}$ 全体のなす集合を $W$ とする。$V$ と $W$ が一致するような $3$ 点 $\mathrm{A}'$，$\mathrm{B}'$，$\mathrm{C}'$ を求めよ。

(3) 立体 $V$ の体積を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\mathrm{A}'(-1, -1, 2)$，$\mathrm{B}'(3, -1, 2)$，$\mathrm{C}'(-1, 2, 2)$（$3$ 点の順序は入れかえてもよい）

(3) $12 + \dfrac{22}{3}\pi$
