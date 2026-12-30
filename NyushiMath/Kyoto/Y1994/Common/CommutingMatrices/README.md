# 行列の交換可能性（京都大学 1994年度入試 理系・文系 第1問）

$A$，$B$，$C$，$E$ は $2$ 行 $2$ 列の行列で，$A = \begin{pmatrix} 1 & 1 \\ 2 & 0 \end{pmatrix}$，$E = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ とする。

(1) $AB = BA$ ならば $B = pA + qE$ となる実数 $p$，$q$ が存在することを示せ。

(2) $AB = BA$，$AC = CA$ が成り立つならば，$BC = CB$ が成り立つことを示せ。

(3) $AB = BA$，$B^2 = E$ を満たす行列 $B$ をすべて求めよ。

- [理系 第1問](../../Science/Problem01/README.md)
- [文系 第1問](../../Humanities/Problem01/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $B = \pm\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$，$\pm\dfrac{1}{3}\begin{pmatrix} 1 & 2 \\ 4 & -1 \end{pmatrix}$（複号それぞれで，合わせて $4$ つ）
