# 北海道大学 2001年度入試 理系 第1問

$\omega = \dfrac{-1 + \sqrt{3}i}{2}$ とおく。ただし，$i$ は虚数単位である。

(1) 実数 $a$，$b$，$c$，$d$ に対して $a + b\omega = c + d\omega$ が成り立つとき，$a = c$ かつ $b = d$ であることを示せ。

(2) 実数 $x$，$y$ に対して，実数 $s$，$t$ を $s + t\omega = \omega(x + y\omega)$ によって定めるとき，

$$
  \begin{pmatrix} s \\ t \end{pmatrix} = A \begin{pmatrix} x \\ y \end{pmatrix}
$$

となる $2$ 次の正方行列 $A$ を求めよ。

(3) $n = 1, 2, 3, \ldots$ のとき，上の $A$ に対して $(A^2 + E)^{3n}$ を求めよ。ただし，$E$ は単位行列である。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $A = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$

(3) $(A^2 + E)^{3n} = (-1)^n E = \begin{pmatrix} (-1)^n & 0 \\ 0 & (-1)^n \end{pmatrix}$
