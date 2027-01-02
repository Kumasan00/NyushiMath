# 九州大学 2012年度入試 後期 理系 第5問

数直線上に $2$ 点 $\mathrm{X}_1$，$\mathrm{X}_2$ を取り，それぞれの座標を $a_1$ および $a_2$ とする。ただし，$0 < a_1 < a_2$ とする。線分 $\mathrm{X}_1\mathrm{X}_2$ を $s : 1 - s$ に内分する点を $\mathrm{X}_3$，線分 $\mathrm{X}_2\mathrm{X}_3$ を $s : 1 - s$ に内分する点を $\mathrm{X}_4$，同様に自然数 $k$ に対して線分 $\mathrm{X}_k\mathrm{X}_{k+1}$ を $s : 1 - s$ に内分する点を $\mathrm{X}_{k+2}$ とする。ただし，$0 < s < 1$ とする。このとき，以下の問いに答えよ。

(1) $2$ 点 $\mathrm{X}_{2n-1}$，$\mathrm{X}_{2n}$ の座標を並べてベクトル $\begin{pmatrix} a_{2n-1} \\ a_{2n} \end{pmatrix}$ で表し，

$$
  \begin{pmatrix} a_{2n+1} \\ a_{2n+2} \end{pmatrix} = A\begin{pmatrix} a_{2n-1} \\ a_{2n} \end{pmatrix}
$$

と書くとき，行列 $A$ を $s$ を用いて表せ。ただし，$n$ は自然数である。

(2) 行列 $P$ を

$$
  P = \begin{pmatrix} 1 & 1 \\ s - 1 & 1 \end{pmatrix}
$$

とし，行列 $B$ を $B = P^{-1}AP$ とする。行列 $B$ を求めよ。

(3) 座標 $a_{2n+1}$ および $a_{2n+2}$ を $n$，$s$，$a_1$，$a_2$ を用いて表せ。

(4) 点 $\mathrm{X}_k$ の座標 $a_k$ の極限 $\displaystyle\lim_{k \to \infty} a_k$ を求めよ。

## 答え

(1) $A = \begin{pmatrix} 1 - s & s \\ s(1 - s) & s^2 - s + 1 \end{pmatrix}$

(2) $B = \begin{pmatrix} (1 - s)^2 & 0 \\ 0 & 1 \end{pmatrix}$

(3) $a_{2n+1} = \dfrac{(1 - s)a_1 + a_2 + (1 - s)^{2n}(a_1 - a_2)}{2 - s}$，$a_{2n+2} = \dfrac{(1 - s)a_1 + a_2 - (1 - s)^{2n+1}(a_1 - a_2)}{2 - s}$

(4) $\dfrac{(1 - s)a_1 + a_2}{2 - s}$
