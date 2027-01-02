# 名古屋大学 1989年度入試 A日程 文系 第3問

(1) $A = \begin{pmatrix} a & b \\ b & c \end{pmatrix}$ の形をした実数の行列で，$A^2 = A$ を満たし零行列 $\begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix}$ でも単位行列 $\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ でもないものをすべて求めよ。

(2) 上のような行列 $A$ によって定まる $1$ 次変換によって，平面上のすべての点は，原点を通る一定の直線上にうつされることを証明せよ。

## 答え

(1) $A = \begin{pmatrix} a & \pm\sqrt{a(1 - a)} \\ \pm\sqrt{a(1 - a)} & 1 - a \end{pmatrix}$（$0 \leqq a \leqq 1$，複号同順）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
