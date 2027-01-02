# 三角形を正三角形に移す1次変換（北海道大学 1993年度入試 理I系 第2問・理II・III系 第1問）

平面上の $3$ 点を $\mathrm{A}(2, 2)$，$\mathrm{B}(3, 1)$，$\mathrm{C}(-2, 0)$ とする。$1$ 次変換 $f$ によって $\triangle\mathrm{ABC}$ が次の (i)，(ii) を満たす正三角形に移されている。

(i) $1$ つの頂点は $\mathrm{P}(4, 0)$ である。

(ii) $x$ 軸によって面積が $2$ 等分されている。

このとき，次の問に答えよ。

(1) 線分 $\mathrm{OA}$ と辺 $\mathrm{BC}$ の交点 $\mathrm{D}$ は，$\mathrm{BC}$ の中点であることを示せ。ただし，$\mathrm{O}$ は原点とする。

(2) $f$ は $\mathrm{A}$ を $\mathrm{P}$ に移すことを示し，$\mathrm{D}$ の $f$ による像 $\mathrm{S}$ の座標を求めよ。

(3) $f$ を表す行列 $X$ を求めよ。

- [理I系 第2問](../../ScienceI/Problem02/README.md)
- [理II・III系 第1問](../../ScienceIIAndIII/Problem01/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $f$ が $\mathrm{A}$ を $\mathrm{P}$ に移すことは証明問題（[Solution.lean](Solution.lean) の `part2`）。$\mathrm{S}(1, 0)$

(3) $X = \begin{pmatrix} -\frac{1}{2} & \frac{5}{2} \\ \frac{\sqrt{3}}{2} & -\frac{\sqrt{3}}{2} \end{pmatrix}$ または $X = \begin{pmatrix} -\frac{1}{2} & \frac{5}{2} \\ -\frac{\sqrt{3}}{2} & \frac{\sqrt{3}}{2} \end{pmatrix}$
