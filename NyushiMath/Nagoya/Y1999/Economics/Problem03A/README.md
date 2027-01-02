# 名古屋大学 1999年度入試 経済学部 第3問 (a)

第 $3$ 問は選択問題である。つぎの $\boxed{3}$ (a) または別紙の $\boxed{3}$ (b) のいずれか一方を選んで解答せよ。

行列 $A = \begin{pmatrix} p & 1 \\ 1 - p & 0 \end{pmatrix}$ に対して，$A$ の $n$ 個の積 $A^n$ を

$$
  A^n = \begin{pmatrix} p_n & r_n \\ q_n & s_n \end{pmatrix}, \quad n = 1, 2, 3, \ldots
$$

とおく。

(1) $r_n = p_{n-1}$，$s_n = q_{n-1}$，$p_n + q_n = 1$（$n = 2, 3, 4, \ldots$）が成り立つことを示せ。

(2) $p_n$ を求めよ。

もう一方の選択問題は [第3問 (b)](../Problem03B/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $p \neq 2$ のとき $p_n = \dfrac{1 - (p - 1)^{n+1}}{2 - p}$，$p = 2$ のとき $p_n = n + 1$
