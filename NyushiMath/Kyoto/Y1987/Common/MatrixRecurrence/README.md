# 行列で定まる数列の極限（京都大学 1987年度入試 A日程 理系・文系 第2問）

定数 $a$，$p$，$q$ に対して，次のように $x_n$，$y_n$ の列を作る。

$$
  \begin{pmatrix} x_1 \\ y_1 \end{pmatrix} = \begin{pmatrix} p \\ q \end{pmatrix}, \quad
  \begin{pmatrix} x_{n+1} \\ y_{n+1} \end{pmatrix} = \begin{pmatrix} 1 - a & -1 - a \\ -1 + a & -1 + a \end{pmatrix} \begin{pmatrix} x_n \\ y_n \end{pmatrix}
$$

(1) $x_2$，$y_2$，$x_3$，$y_3$ を求めよ。

(2) $\dfrac{1}{2} < a < \dfrac{3}{2}$ のとき，$\displaystyle\lim_{n \to \infty} x_n$，$\displaystyle\lim_{n \to \infty} y_n$ を求めよ。

- [A日程 理系 第2問](../../ScheduleAScience/Problem02/README.md)
- [A日程 文系 第2問](../../ScheduleAHumanities/Problem02/README.md)

## 答え

(1) $x_2 = (1 - a)p - (1 + a)q$，$y_2 = (a - 1)(p + q)$，$x_3 = 2(1 - a)p$，$y_3 = 2(1 - a)q$

(2) $\displaystyle\lim_{n \to \infty} x_n = 0$，$\displaystyle\lim_{n \to \infty} y_n = 0$
