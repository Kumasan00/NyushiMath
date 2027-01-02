# 東北大学 1991年度入試 後期 文系 第1問

実数 $x$ に対し，行列 $A(x)$ を

$$
  A(x) = \begin{pmatrix} x - 1 & 1 \\ -1 & x + 1 \end{pmatrix}
$$

と定義する。

(i) $A(x)A(y) = A(xy) + (x + y - 1)A(0)$ を証明せよ。

(ii) $n$ が $2$ 以上の整数のとき

$$
  A(x)^n = A(x^n) + (nx^{n-1} - 1)A(0)
$$

が成り立つことを証明せよ。ただし $A(x)^1 = A(x)$，$A(x)^n = A(x)A(x)^{n-1}$（$n \geqq 2$）とする。

## 答え

(i) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(ii) 証明問題（[Solution.lean](Solution.lean) の `part2`）
