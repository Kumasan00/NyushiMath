# 北海道大学 2004年度入試 理系 第2問

$A$ を $2$ 次の正方行列 $A = \begin{pmatrix} a & b \\ c & -a \end{pmatrix}$（ただし，$bc \neq 0$），$k$ を実数とする。行列 $X = \begin{pmatrix} x & y \\ z & -x \end{pmatrix}$ について等式

$$
  XA - AX = kA \quad \ldots\ldots (\ast)
$$

を考える。ただし，行列の成分は，すべて実数とする。

(1) $k = 0$ のとき，$(\ast)$ を満たす $X$ は $A$ の実数倍であることを示せ。

(2) $k \neq 0$ のとき，$(\ast)$ を満たす $X$ が存在するための必要十分条件は $A^2 = O$（ただし，$O$ は零行列）であることを示せ。このとき，$(\ast)$ を満たす $X$ で $z = c$ であるものを求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 必要十分条件であることは証明問題（[Solution.lean](Solution.lean) の `part2`）。$z = c$ であるものは $X = \begin{pmatrix} a - \dfrac{k}{2} & b + \dfrac{ak}{c} \\ c & -a + \dfrac{k}{2} \end{pmatrix}$
