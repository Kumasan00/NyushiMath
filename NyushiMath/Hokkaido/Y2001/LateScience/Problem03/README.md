# 北海道大学 2001年度入試 後期 理系 第3問

$2$ 次の正方行列

$$
  A = \begin{pmatrix} 9 & -2 \\ -2 & 6 \end{pmatrix}, \quad X = \begin{pmatrix} x & z \\ z & y \end{pmatrix} \quad (x, y, z \text{ は実数})
$$

に対して，$AX = XA$ が成り立っているとき，つぎの問いに答えよ。

(1) $z$ を，$x$，$y$ で表せ。

(2) $X$ はある実数 $p$，$q$ に対して

$$
  X = p\begin{pmatrix} 1 & 2 \\ 2 & 4 \end{pmatrix} + q\begin{pmatrix} 4 & -2 \\ -2 & 1 \end{pmatrix}
$$

と表せることを示せ。

## 答え

(1) $z = \dfrac{2}{3}(y - x)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
