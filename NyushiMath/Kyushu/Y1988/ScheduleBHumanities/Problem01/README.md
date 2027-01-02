# 九州大学 1988年度入試 B日程 文系 第1問

行列 $A_0, A_1, \ldots, A_n, \ldots$ を $A_0 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$，$A_n = A_{n-1}\begin{pmatrix} n - 1 & 1 \\ 1 & 0 \end{pmatrix}$ $(n \geqq 1)$ で定める。

(1) $A_n = \begin{pmatrix} a_n & b_n \\ c_n & d_n \end{pmatrix}$ とするとき，$a_n$，$b_n$，$c_n$，$d_n$ を $a_{n-1}$，$b_{n-1}$，$c_{n-1}$，$d_{n-1}$ で表せ。

(2) $\Delta_n = a_nd_n - b_nc_n$ の値を求めよ。

(3) $(x_n, y_n)$ $(n = 0, 1, \ldots)$ が $A_n\begin{pmatrix} x_n \\ y_n \end{pmatrix} = \begin{pmatrix} x_0 \\ y_0 \end{pmatrix}$ を満たすとき，$\begin{pmatrix} x_{n+1} \\ y_{n+1} \end{pmatrix} = \begin{pmatrix} 0 & 1 \\ 1 & -n \end{pmatrix}\begin{pmatrix} x_n \\ y_n \end{pmatrix}$ が成立することを示せ。

## 答え

(1) $a_n = (n - 1)a_{n-1} + b_{n-1}$，$b_n = a_{n-1}$，$c_n = (n - 1)c_{n-1} + d_{n-1}$，$d_n = c_{n-1}$

(2) $\Delta_n = (-1)^n$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
