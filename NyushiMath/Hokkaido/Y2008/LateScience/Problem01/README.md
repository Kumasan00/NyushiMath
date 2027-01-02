# 北海道大学 2008年度入試 後期 理系 第1問

$2$ 次正方行列 $A$，$E$，$O$ を

$$
  A = \begin{pmatrix} 1 & a \\ 0 & 2 \end{pmatrix}, \quad E = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}, \quad O = \begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix}
$$

とする。ただし，$a$ は実数とする。

(1) $AX - XA = O$ となる $2$ 次正方行列 $X$ に対して，$X = sE + tA$ となる実数 $s$，$t$ が存在することを示せ。

(2) $1$ と異なる数 $k$ と $O$ と異なる $2$ 次正方行列 $Y$ が，$AY - kYA = O$ を満たすとする。このような $k$ と $Y$ をすべて求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $u$ を $0$ でない任意の実数として，次の $2$ つの場合。

- $k = 2$，$Y = u\begin{pmatrix} a & -a^2 \\ 1 & -a \end{pmatrix}$
- $k = \dfrac{1}{2}$，$Y = u\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$
