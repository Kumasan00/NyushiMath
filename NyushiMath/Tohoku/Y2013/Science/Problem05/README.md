# 東北大学 2013年度入試 理系 第5問

$2$ 次の正方行列 $A$ を $A = \begin{pmatrix} -\dfrac{1}{\sqrt{2}} & -\dfrac{1}{\sqrt{2}} \\ \dfrac{1}{\sqrt{2}} & -\dfrac{1}{\sqrt{2}} \end{pmatrix}$ で定める。$n = 1, 2, 3, \ldots$ に対して，点 $\mathrm{P}_n(x_n, y_n)$ を関係式

$$
  \begin{pmatrix} x_n \\ y_n \end{pmatrix} = A\begin{pmatrix} x_{n-1} \\ y_{n-1} \end{pmatrix} + \begin{pmatrix} 1 \\ 0 \end{pmatrix} \quad (n = 1, 2, 3, \ldots)
$$

で定める。ただし，$x_0 = 1$，$y_0 = 0$ とする。

(1) $A^4$ を求めよ。

(2) $n = 0, 1, 2, \ldots$ に対して，

$$
  \begin{pmatrix} x_n \\ y_n \end{pmatrix} = (E - A^{n+1})(E - A)^{-1}\begin{pmatrix} 1 \\ 0 \end{pmatrix}
$$

が成り立つことを示せ。ただし，$E$ は $2$ 次の単位行列とする。

(3) 原点 $\mathrm{O}$ から $\mathrm{P}_n$ までの距離 $\mathrm{OP}_n$ が最大となる $n$ を求めよ。

## 答え

(1) $A^4 = \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $n = 8k + 3 \quad (k = 0, 1, 2, \ldots)$
