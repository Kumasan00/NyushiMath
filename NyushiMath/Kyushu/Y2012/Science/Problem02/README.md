# 九州大学 2012年度入試 理系 第2問

$2$ 次の正方行列 $A$，$B$ はそれぞれ

$$
  \begin{aligned}
    A\begin{pmatrix} -3 \\ 5 \end{pmatrix} &= \begin{pmatrix} 0 \\ -1 \end{pmatrix}, & \quad A\begin{pmatrix} 7 \\ -9 \end{pmatrix} &= \begin{pmatrix} 8 \\ -11 \end{pmatrix}, \\
    B\begin{pmatrix} 0 \\ -1 \end{pmatrix} &= \begin{pmatrix} -5 \\ 6 \end{pmatrix}, & \quad B\begin{pmatrix} 8 \\ -11 \end{pmatrix} &= \begin{pmatrix} -7 \\ 10 \end{pmatrix}
  \end{aligned}
$$

をみたすものとする。このとき，以下の問いに答えよ。ただし，$E$ は $2$ 次の単位行列を表すものとする。

(1) 行列 $A$，$B$，$A^2$，$B^2$ を求めよ。

(2) $(AB)^3 = E$ であることを示せ。

(3) 行列 $A$ から始めて，$B$ と $A$ を交互に右から掛けて得られる行列

$$
  A, \quad AB, \quad ABA, \quad ABAB, \quad \ldots,
$$

および行列 $B$ から始めて，$A$ と $B$ を交互に右から掛けて得られる行列

$$
  B, \quad BA, \quad BAB, \quad BABA, \quad \ldots
$$

を考える。これらの行列の内で，相異なるものをすべて成分を用いて表せ。

## 答え

(1) $A = \begin{pmatrix} 5 & 3 \\ -8 & -5 \end{pmatrix}$，$B = \begin{pmatrix} 6 & 5 \\ -7 & -6 \end{pmatrix}$，$A^2 = B^2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 次の $6$ 個

$$
  \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}, \quad \begin{pmatrix} 5 & 3 \\ -8 & -5 \end{pmatrix}, \quad \begin{pmatrix} 6 & 5 \\ -7 & -6 \end{pmatrix}, \quad \begin{pmatrix} 9 & 7 \\ -13 & -10 \end{pmatrix}, \quad \begin{pmatrix} -10 & -7 \\ 13 & 9 \end{pmatrix}, \quad \begin{pmatrix} -11 & -8 \\ 15 & 11 \end{pmatrix}
$$
