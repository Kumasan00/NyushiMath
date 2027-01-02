# 東北大学 1990年度入試 文系 第3問

実数 $a$，$b$（$(a, b) \neq (0, 0)$）に対して，$T = \begin{pmatrix} a & -b \\ b & a \end{pmatrix}$ で定められる行列を考える。

(1) $\overrightarrow{v}$ を平面上の $\overrightarrow{0}$ でないベクトルとするとき，ベクトルの大きさの比 $\dfrac{|T\overrightarrow{v}|}{|\overrightarrow{v}|}$ を $a$，$b$ を使って表せ。

(2) 行列の集合 $\{T^n \mid n = 0, 1, 2, \ldots\}$ が有限集合となるとき，$T$ は回転の行列であることを示せ。ただし，$T^0$ は単位行列 $E$ を表すものとする。

(3) $\{T^n \mid n = 0, 1, 2, \ldots\}$ が $2$ 個の要素からなるように $a$，$b$ を定めよ。

## 答え

(1) $\sqrt{a^2 + b^2}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $a = -1$，$b = 0$
