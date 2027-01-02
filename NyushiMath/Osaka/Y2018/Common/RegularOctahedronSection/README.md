# 正八面体の切り口（大阪大学 2018年度入試 理系 第4問・文系 第3問）

座標空間に $6$ 点

$$
  \mathrm{A}(0, 0, 1), \quad \mathrm{B}(1, 0, 0), \quad \mathrm{C}(0, 1, 0), \quad \mathrm{D}(-1, 0, 0), \quad \mathrm{E}(0, -1, 0), \quad \mathrm{F}(0, 0, -1)
$$

を頂点とする正八面体 $\mathrm{ABCDEF}$ がある。$s$，$t$ を $0 < s < 1$，$0 < t < 1$ を満たす実数とする。線分 $\mathrm{AB}$，$\mathrm{AC}$ をそれぞれ $1 - s : s$ に内分する点を $\mathrm{P}$，$\mathrm{Q}$ とし，線分 $\mathrm{FD}$，$\mathrm{FE}$ をそれぞれ $1 - t : t$ に内分する点を $\mathrm{R}$，$\mathrm{S}$ とする。

(1) $4$ 点 $\mathrm{P}$，$\mathrm{Q}$，$\mathrm{R}$，$\mathrm{S}$ が同一平面上にあることを示せ。

(2) 線分 $\mathrm{PQ}$ の中点を $\mathrm{L}$ とし，線分 $\mathrm{RS}$ の中点を $\mathrm{M}$ とする。$s$，$t$ が $0 < s < 1$，$0 < t < 1$ の範囲を動くとき，線分 $\mathrm{LM}$ の長さの最小値 $m$ を求めよ。

(3) 正八面体 $\mathrm{ABCDEF}$ の $4$ 点 $\mathrm{P}$，$\mathrm{Q}$，$\mathrm{R}$，$\mathrm{S}$ を通る平面による切り口の面積を $X$ とする。線分 $\mathrm{LM}$ の長さが (2) の値 $m$ をとるとき，$X$ を最大とするような $s$，$t$ の値と，そのときの $X$ の値を求めよ。

![正八面体 ABCDEF](figure.svg)

（図：正八面体 $\mathrm{ABCDEF}$ の見取図。上の頂点が $\mathrm{A}$，下の頂点が $\mathrm{F}$ で，その間に四角形 $\mathrm{BCDE}$ があり，$\mathrm{A}$，$\mathrm{F}$ はそれぞれ $\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$，$\mathrm{E}$ と辺で結ばれている。$\mathrm{B}$ が左，$\mathrm{C}$ が手前，$\mathrm{D}$ が右，$\mathrm{E}$ が奥にあり，$\mathrm{E}$ を端点とする $4$ 辺は隠れた辺として破線で描かれている。）

- [理系 第4問](../../Science/Problem04/README.md)
- [文系 第3問](../../Humanities/Problem03/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $m = \dfrac{2\sqrt{3}}{3}$

(3) $s = t = \dfrac{1}{3}$ のとき $X = \dfrac{5\sqrt{6}}{9}$
