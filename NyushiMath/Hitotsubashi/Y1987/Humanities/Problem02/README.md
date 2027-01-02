# 一橋大学 1987年度入試 文系 第2問

平面上の $3$ 点 $\mathrm{O}(0, 0)$，$\mathrm{A}(4, 0)$，$\mathrm{B}(0, 4)$ を頂点とする三角形の辺 $\mathrm{OA}$ 上に点 $\mathrm{P}$，辺 $\mathrm{OB}$ 上に点 $\mathrm{Q}$ がある。三角形 $\mathrm{OPQ}$ の面積が三角形 $\mathrm{OAB}$ の面積の $\dfrac{1}{4}$ となるように点 $\mathrm{P}$，$\mathrm{Q}$ が動くとき，線分 $\mathrm{PQ}$ の通りうる点の存在範囲を求め，それを図示せよ。

## 答え

線分 $\mathrm{PQ}$ の通りうる点 $(x, y)$ の存在範囲は，次の不等式の表す領域（境界を含む）。

- $0 \leqq x \leqq \dfrac{1}{2}$ のとき：$1 - \dfrac{x}{4} \leqq y \leqq 4 - 4x$
- $\dfrac{1}{2} \leqq x \leqq \dfrac{4}{5}$ のとき：$1 - \dfrac{x}{4} \leqq y \leqq \dfrac{1}{x}$
- $\dfrac{4}{5} \leqq x \leqq 1$ のとき：$4 - 4x \leqq y \leqq \dfrac{1}{x}$
- $1 \leqq x \leqq 2$ のとき：$0 \leqq y \leqq \dfrac{1}{x}$
- $2 \leqq x \leqq 4$ のとき：$0 \leqq y \leqq 1 - \dfrac{x}{4}$

すなわち，$5$ 点 $(0, 1)$，$\left(\dfrac{4}{5}, \dfrac{4}{5}\right)$，$(1, 0)$，$(4, 0)$，$\left(2, \dfrac{1}{2}\right)$ をこの順に結ぶ線分，点 $\left(2, \dfrac{1}{2}\right)$ から点 $\left(\dfrac{1}{2}, 2\right)$ までの曲線 $y = \dfrac{1}{x}$，$3$ 点 $\left(\dfrac{1}{2}, 2\right)$，$(0, 4)$，$(0, 1)$ をこの順に結ぶ線分で囲まれた部分である。直線 $y = 4 - 4x$，$y = 1 - \dfrac{x}{4}$ は，それぞれ点 $\left(\dfrac{1}{2}, 2\right)$，$\left(2, \dfrac{1}{2}\right)$ で曲線 $y = \dfrac{1}{x}$ に接する。

![線分 PQ の通りうる点の存在範囲の図](answer.svg)
