# 一橋大学 1991年度入試 後期 文系 第1問

行列 $A = \begin{pmatrix} a & b \\ 1 - a & 1 - b \end{pmatrix}$ に対し，$A^n = \begin{pmatrix} a_n & b_n \\ c_n & d_n \end{pmatrix}$ $(n = 1, 2, 3, \ldots)$ とおく。

(1) $a_n + c_n = b_n + d_n = 1$ を示せ。

(2) $a_n - b_n = (a - b)^n$ を示せ。

(3) $a - b \neq 1$ のとき，$a_n$ を $a$，$b$，$n$ で表せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $a_n = \dfrac{b + (1 - a)(a - b)^n}{1 - a + b}$
