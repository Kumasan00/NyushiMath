# 一橋大学 1996年度入試 文系 第2問

一次変換 $f$ と点 $\mathrm{P}(1, 0)$ に対し $\mathrm{Q} = f(\mathrm{P})$，$\mathrm{R} = f(\mathrm{Q})$ とおくと，点 $\mathrm{Q}$ は $y$ 軸上にあり $f(\mathrm{R}) = \mathrm{P}$ である。

(1) 平面上の任意の点 $\mathrm{S}$ に対し，$f(f(f(\mathrm{S}))) = \mathrm{S}$ となることを示せ。

(2) $\triangle\mathrm{PQR}$ が二等辺三角形となるとき，一次変換 $f$ を表す行列を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$，$\begin{pmatrix} 0 & 1 \\ -1 & -1 \end{pmatrix}$
