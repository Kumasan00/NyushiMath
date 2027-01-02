# 九州大学 2007年度入試 理系 第2問

$p$ を $0 < p < 1$ を満たす数とし，行列 $A$，$B$，$C$ をそれぞれ

$$
  A = \begin{pmatrix} 1 & 1 \\ -1 & -1 \end{pmatrix}, \quad B = \begin{pmatrix} 1 & 1 \\ 0 & 1 + p \end{pmatrix}, \quad C = \begin{pmatrix} 0 & -1 \\ -1 - p & 0 \end{pmatrix}
$$

とおく。さらに，行列 $A_n$ $(n = 1, 2, 3, \ldots)$ を

$$
  A_1 = A, \quad A_{n+1} = A_n B - B A_n + C \quad (n = 1, 2, 3, \ldots)
$$

で定める。このとき，次の問いに答えよ。

(1) $A_2$，$A_3$ を求めよ。

(2) $A_n = \begin{pmatrix} a_n & b_n \\ c_n & d_n \end{pmatrix}$，$\Delta_n = a_n d_n - b_n c_n$ とおくとき，$\displaystyle\lim_{n \to \infty} \Delta_n$ を求めよ。

## 答え

(1) $A_2 = \begin{pmatrix} 1 & 1 + p \\ -1 & -1 \end{pmatrix}$，$A_3 = \begin{pmatrix} 1 & 1 + p + p^2 \\ -1 & -1 \end{pmatrix}$

(2) $\displaystyle\lim_{n \to \infty} \Delta_n = \dfrac{p}{1 - p}$
