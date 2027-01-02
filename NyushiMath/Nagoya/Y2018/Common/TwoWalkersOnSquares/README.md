# 正方形を並べた図形の頂点上の2点の移動（名古屋大学 2018年度入試 理系 第4問・文系 第3問）

図 $1$ のように $2$ つの正方形 $\mathrm{ABCD}$ と $\mathrm{CDEF}$ を並べた図形を考える。$2$ 点 $\mathrm{P}$，$\mathrm{Q}$ が $6$ 個の頂点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$，$\mathrm{E}$，$\mathrm{F}$ を以下の規則 (a)，(b) に従って移動する。

(a) 時刻 $0$ では図 $2$ のように点 $\mathrm{P}$ は頂点 $\mathrm{A}$ に，点 $\mathrm{Q}$ は頂点 $\mathrm{C}$ にいる。

(b) 点 $\mathrm{P}$，$\mathrm{Q}$ は時刻が $1$ 増えるごとに独立に，今いる頂点と辺で結ばれている頂点に等確率で移動する。

時刻 $n$ まで $2$ 点 $\mathrm{P}$，$\mathrm{Q}$ が同時に同じ頂点にいることが一度もない確率を $p_n$ と表す。また時刻 $n$ まで $2$ 点 $\mathrm{P}$，$\mathrm{Q}$ が同時に同じ頂点にいることが一度もなく，かつ時刻 $n$ に $2$ 点 $\mathrm{P}$，$\mathrm{Q}$ がともに同じ正方形上にいる確率を $a_n$ と表し，$b_n = p_n - a_n$ と定める。このとき，次の問に答えよ。

(1) 時刻 $1$ での点 $\mathrm{P}$，$\mathrm{Q}$ の可能な配置を，図 $2$ にならってすべて図示せよ。

(2) $a_1$，$b_1$，$a_2$，$b_2$ を求めよ。

(3) $a_{n+1}$，$b_{n+1}$ を $a_n$，$b_n$ で表せ。

(4) $p_n \leqq \left(\dfrac{3}{4}\right)^n$ を示せ。

![図1 と図2](figure.svg)

（図：図 $1$ は，$2$ つの正方形 $\mathrm{ABCD}$ と $\mathrm{CDEF}$ が辺 $\mathrm{CD}$ を共有して左右に並んだ図形。上の辺に左から $\mathrm{A}$，$\mathrm{D}$，$\mathrm{E}$，下の辺に左から $\mathrm{B}$，$\mathrm{C}$，$\mathrm{F}$ が並ぶ。辺は $\mathrm{AB}$，$\mathrm{BC}$，$\mathrm{CD}$，$\mathrm{DA}$，$\mathrm{DE}$，$\mathrm{EF}$，$\mathrm{FC}$ の $7$ 本。図 $2$ は，同じ図形で頂点 $\mathrm{A}$ の位置に点 $\mathrm{P}$，頂点 $\mathrm{C}$ の位置に点 $\mathrm{Q}$ をかいたもの。）

- [理系 第4問](../../Science/Problem04/README.md)
- [文系 第3問](../../Humanities/Problem03/README.md)

## 答え

(1) 点 $\mathrm{P}$ は頂点 $\mathrm{B}$，$\mathrm{D}$ のいずれか，点 $\mathrm{Q}$ は頂点 $\mathrm{B}$，$\mathrm{D}$，$\mathrm{F}$ のいずれかにいるので，次の $6$ 通り（$\mathrm{P}$ と $\mathrm{Q}$ が同じ頂点にいる $2$ 通りを含む）。

$$
  (\mathrm{P}, \mathrm{Q}) = (\mathrm{D}, \mathrm{B}), (\mathrm{D}, \mathrm{D}), (\mathrm{D}, \mathrm{F}), (\mathrm{B}, \mathrm{B}), (\mathrm{B}, \mathrm{D}), (\mathrm{B}, \mathrm{F})
$$

![時刻1での可能な配置](answer-1.svg)

(2) $a_1 = \dfrac{1}{2}$，$b_1 = \dfrac{1}{6}$，$a_2 = \dfrac{1}{3}$，$b_2 = \dfrac{1}{8}$

(3) $a_{n+1} = \dfrac{a_n + b_n}{2}$，$b_{n+1} = \dfrac{2a_n + 3b_n}{12}$

(4) 証明問題（[Solution.lean](Solution.lean) の `part4`）
