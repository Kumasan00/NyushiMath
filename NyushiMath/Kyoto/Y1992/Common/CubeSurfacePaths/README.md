# 立方体の表面の最短径路（京都大学 1992年度入試 後期 理系 第2問・後期 文系 第3問）

一辺の長さが $n$ の立方体 $\mathrm{ABCD}-\mathrm{PQRS}$ がある。ただし，$2$ つの正方形 $\mathrm{ABCD}$，$\mathrm{PQRS}$ は立方体の向かい合った面で $\mathrm{AP}$，$\mathrm{BQ}$，$\mathrm{CR}$，$\mathrm{DS}$ は，それぞれ，立方体の辺である。

立方体の各面は一辺の長さ $1$ の正方形に碁盤目（ごばんめ）状に区切られているとする。そこで，頂点 $\mathrm{A}$ から頂点 $\mathrm{R}$ へ碁盤目上の辺をたどっていくときの最短径路を考える。

(1) 辺 $\mathrm{BC}$ 上の点を通過する最短径路は全部で何通りあるか。

(2) 頂点 $\mathrm{A}$ から頂点 $\mathrm{R}$ への最短径路は全部で何通りあるか。

- [後期 理系 第2問](../../LateScience/Problem02/README.md)
- [後期 文系 第3問](../../LateHumanities/Problem03/README.md)

## 答え

(1) ${}_{3n}\mathrm{C}_n = \dfrac{(3n)!}{n!\,(2n)!}$ 通り

(2) $6({}_{3n}\mathrm{C}_n - {}_{2n}\mathrm{C}_n) = 6\left(\dfrac{(3n)!}{n!\,(2n)!} - \dfrac{(2n)!}{(n!)^2}\right)$ 通り
