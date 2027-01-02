# 名古屋大学 2003年度入試 経済学部 第3問 (b)

第 $3$ 問は選択問題である。つぎの $\boxed{3}$ (b) または別紙の $\boxed{3}$ (a) のいずれか一方を選んで解答せよ。

$a$ を $0$ でない実数とする。座標平面上の点列 $\{\mathrm{P}_n(x_n, y_n)\}$ $(n = 0, 1, 2, \ldots)$ を次のように定める。$(x_0, y_0) = (0, 0)$，

$$
  \begin{pmatrix} x_n \\ y_n \end{pmatrix} = \begin{pmatrix} -2a^2 & a \\ 2a^3 & -3a^2 \end{pmatrix} \begin{pmatrix} x_{n-1} \\ y_{n-1} \end{pmatrix} + \begin{pmatrix} 1 \\ a \end{pmatrix} \quad (n = 1, 2, 3, \ldots)
$$

(1) $\mathrm{P}_n$ $(n \geqq 1)$ の座標を求めよ。

(2) $\mathrm{P}_n = \mathrm{P}_1$ となる $n \geqq 2$ が存在するための $a$ の条件を求めよ。そのときの点列をすべて求めよ。

もう一方の選択問題は [第3問 (a)](../Problem03A/README.md)。

## 答え

(1) $\mathrm{P}_n\left(\dfrac{1 - (-a^2)^n}{1 + a^2}, \dfrac{a\{1 - (-a^2)^n\}}{1 + a^2}\right)$

(2) 条件は $a = \pm 1$。点列は，$a = 1$ のとき，$n$ が偶数なら $\mathrm{P}_n(0, 0)$，$n$ が奇数なら $\mathrm{P}_n(1, 1)$。$a = -1$ のとき，$n$ が偶数なら $\mathrm{P}_n(0, 0)$，$n$ が奇数なら $\mathrm{P}_n(1, -1)$。
