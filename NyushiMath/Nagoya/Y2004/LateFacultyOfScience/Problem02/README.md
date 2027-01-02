# 名古屋大学 2004年度入試 後期 理学部 第2問

(1) $q \neq 1$ である定数 $q$ に対して，$2$ つの正方行列 $A$，$B$ は関係式 $BA = qAB$ を満たすものとする。自然数 $n$ と $k = 1, 2, \ldots, n$ に対しては，${}_{n}\mathrm{C}_{k}(q)$ を

$$
  {}_{n}\mathrm{C}_{k}(q) = \frac{(1 - q^n)(1 - q^{n-1}) \cdots (1 - q^{n-k+1})}{(1 - q^k)(1 - q^{k-1}) \cdots (1 - q)}
$$

と定義し，$k = 0$ に対しては，${}_{n}\mathrm{C}_{0}(q) = 1$ と定義する。このとき，

(イ) ${}_{n+1}\mathrm{C}_{k}(q) = {}_{n}\mathrm{C}_{k}(q) + q^{n+1-k} \, {}_{n}\mathrm{C}_{k-1}(q)$ $(1 \leqq k \leqq n)$ が成り立つことを示せ。さらに，

(ロ) $\displaystyle (A + B)^n = \sum_{k=0}^{n} {}_{n}\mathrm{C}_{k}(q) A^{n-k}B^k$ が成り立つことを示せ。

(2) 定数 $q$ $(\neq 0, 1)$ が与えられたものとして，関係式 $BA = qAB$ を満たす $2$ 次の正方行列 $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$，$B = \begin{pmatrix} x & y \\ u & v \end{pmatrix}$ について考えよう。

(イ) $AB = BA = O$，$A \neq O$，$B \neq O$ となる例をあげよ。ここで，$O$ は零行列である。

(ロ) $BA = qAB$，$BA \neq O$ となる例をあげよ。

## 答え

(1)

(イ) 証明問題（[Solution.lean](Solution.lean) の `part1_1`）

(ロ) 証明問題（[Solution.lean](Solution.lean) の `part1_2`）

(2)

(イ) $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$，$B = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ など

(ロ) $A = \begin{pmatrix} 1 & 0 \\ 0 & q \end{pmatrix}$，$B = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ など（このとき $BA = qAB = \begin{pmatrix} 0 & q \\ 0 & 0 \end{pmatrix}$）
