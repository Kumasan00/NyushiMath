# 東北大学 2003年度入試 後期 文系 第3問

図のような空間内の $8$ 点

$$
  \mathrm{O}(0, 0, 0), \quad \mathrm{A}(1, 0, 0), \quad \mathrm{B}(1, 2, 0), \quad \mathrm{C}(0, 2, 0),
$$

$$
  \mathrm{D}(1, 0, 1), \quad \mathrm{E}(1, 2, 1), \quad \mathrm{F}(0, 2, 1), \quad \mathrm{G}(0, 0, 1)
$$

を頂点とする直方体を考える。この直方体の辺上を $6$ 個の動点 $\mathrm{P}$，$\mathrm{Q}$，$\mathrm{R}$，$\mathrm{S}$，$\mathrm{T}$，$\mathrm{U}$ が次の条件 (i)，(ii) を満たすように動くものとする。

(i) 時刻 $t = 0$ において，$\mathrm{P}$，$\mathrm{Q}$ は $\mathrm{O}$ から，$\mathrm{R}$，$\mathrm{S}$ は $\mathrm{E}$ から，$\mathrm{T}$ は $\mathrm{A}$ から，$\mathrm{U}$ は $\mathrm{F}$ から，それぞれ出発する。

(ii) $\mathrm{P}$ は $\mathrm{A}$ に，$\mathrm{Q}$，$\mathrm{U}$ は $\mathrm{C}$ に，$\mathrm{R}$ は $\mathrm{F}$ に，$\mathrm{S}$，$\mathrm{T}$ は $\mathrm{D}$ に向かってそれぞれ一定の速度で辺上を動き，時刻 $t = 1$ において $\mathrm{A}$，$\mathrm{C}$，$\mathrm{F}$，$\mathrm{D}$ に到着する。

![直方体と 6 個の動点](figure.svg)

（図：$x$，$y$，$z$ 軸と，原点 $\mathrm{O}$ を $1$ つの頂点とする直方体 $\mathrm{OABC}$-$\mathrm{GDEF}$。辺 $\mathrm{OA}$ 上に $\mathrm{P}$，辺 $\mathrm{OC}$ 上に $\mathrm{Q}$，辺 $\mathrm{EF}$ 上に $\mathrm{R}$，辺 $\mathrm{ED}$ 上に $\mathrm{S}$，辺 $\mathrm{AD}$ 上に $\mathrm{T}$，辺 $\mathrm{FC}$ 上に $\mathrm{U}$ があり，矢印はそれぞれ $\mathrm{A}$，$\mathrm{C}$，$\mathrm{F}$，$\mathrm{D}$，$\mathrm{D}$，$\mathrm{C}$ に向かう向きを示す。）

(1) $\mathrm{R}$ は常に $\mathrm{P}$，$\mathrm{T}$，$\mathrm{U}$ の定める平面上にあることを示せ。

(2) 各時刻 $t$ における四角形 $\mathrm{PURT}$ の面積を求めよ。

(3) $\mathrm{Q}$，$\mathrm{S}$ が共に $\mathrm{P}$，$\mathrm{T}$，$\mathrm{U}$ の定める平面上にある時刻 $t$ $(0 < t < 1)$ を求めよ。

(1)(3) が後期 理系 第2問 (1)(2) と共通。(2) は文系のみの設問。[後期 理系 第2問](../../LateScience/Problem02/README.md)・[共通の Lean ファイル](../../Common/CuboidMovingPoints/Solution.lean)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\sqrt{4t^4 - 8t^3 + 16t^2 - 12t + 5}$

(3) $t = \dfrac{1}{2}$
