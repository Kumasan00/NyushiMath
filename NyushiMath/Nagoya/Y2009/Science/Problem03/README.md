# 名古屋大学 2009年度入試 理系 第3問

行列 $A = \dfrac{1}{2}\begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$ に対して，座標空間の点 $\mathrm{P}_n$ の座標 $(a_n, b_n, c_n)$ $(n = 1, 2, 3, \ldots)$ を，$(a_1, b_1, c_1) = (1, 0, 0)$，

$$
  \begin{pmatrix} a_{n+1} \\ b_{n+1} \end{pmatrix} = A\begin{pmatrix} a_n \\ b_n \end{pmatrix}, \quad c_{n+1} = c_n + \sqrt{a_n b_n} \quad (n = 1, 2, 3, \ldots)
$$

で定める。

(1) $A^3$ を求めよ。

(2) 点 $\mathrm{P}_2$，$\mathrm{P}_3$，$\mathrm{P}_4$ の座標を求めよ。

(3) 点 $\mathrm{P}_n$ の座標を求めよ。

## 答え

(1) $A^3 = \dfrac{1}{8}\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$

(2) $\mathrm{P}_2\left(0, \dfrac{1}{2}, 0\right)$，$\mathrm{P}_3\left(-\dfrac{1}{4}, -\dfrac{1}{4}, 0\right)$，$\mathrm{P}_4\left(\dfrac{1}{8}, 0, \dfrac{1}{4}\right)$

(3) $m = 0, 1, 2, \ldots$ として

- $n = 3m + 1$ のとき $\left(\dfrac{1}{8^m}, 0, \dfrac{2}{7}\left(1 - \dfrac{1}{8^m}\right)\right)$
- $n = 3m + 2$ のとき $\left(0, \dfrac{1}{2 \cdot 8^m}, \dfrac{2}{7}\left(1 - \dfrac{1}{8^m}\right)\right)$
- $n = 3m + 3$ のとき $\left(-\dfrac{1}{4 \cdot 8^m}, -\dfrac{1}{4 \cdot 8^m}, \dfrac{2}{7}\left(1 - \dfrac{1}{8^m}\right)\right)$
