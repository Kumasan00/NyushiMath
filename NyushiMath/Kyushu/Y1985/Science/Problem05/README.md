# 九州大学 1985年度入試 理系 第5問

$\mathrm{A}$，$\mathrm{B}$ $2$ つのつぼがある。$\mathrm{A}$ には白球 $a$ 個，赤球 $b$ 個が，$\mathrm{B}$ には白球 $b$ 個，赤球 $a$ 個が入っている $(a > 0, b > 0)$。まず，$\mathrm{A}$ より，無作為に球を取り出す。取り出した後，ただちにもとに戻す。白球が取り出されたときは，次に $\mathrm{A}$ より球を取り出し，赤球が取り出されたときは，次に $\mathrm{B}$ より球を取り出すとする。以下このようにして，球を取り出して戻すことを続けたとき，$n$ 回目に取り出した球が白球である確率を $p_n$，赤球である確率を $q_n$ で表す。このとき，次の(1)，(2)に答えよ。

(1) $\begin{pmatrix} p_{n+1} \\ q_{n+1} \end{pmatrix} = \begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix}\begin{pmatrix} p_n \\ q_n \end{pmatrix}$ $(n = 1, 2, \ldots)$ とするとき，行列 $A = \begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix}$ を求めよ。

(2) $p_n$ を求め，かつ $\displaystyle\lim_{n \to \infty} p_n$ を求めよ。

## 答え

(1) $A = \dfrac{1}{a + b}\begin{pmatrix} a & b \\ b & a \end{pmatrix}$

(2) $p_n = \dfrac{1}{2}\left\{1 + \left(\dfrac{a - b}{a + b}\right)^n\right\}$，$\displaystyle\lim_{n \to \infty} p_n = \frac{1}{2}$
