# 名古屋大学 2003年度入試 理系 第1問

$2$ 次方程式 $x^2 - px - q = 0$ は実数解 $\alpha$，$\beta$ を持つものとする。座標平面上の点列 $\{\mathrm{P}_n(a_n, b_n)\}$ $(n = 0, 1, 2, \ldots)$ を次のように定める。$(a_0, b_0) = (0, 0)$，

$$
  \begin{pmatrix} a_n \\ b_n \end{pmatrix} = \begin{pmatrix} q & p \\ pq & p^2 + q \end{pmatrix} \begin{pmatrix} a_{n-1} \\ b_{n-1} \end{pmatrix} + \begin{pmatrix} 1 \\ \alpha \end{pmatrix} \quad (n = 1, 2, 3, \ldots)
$$

(1) $\mathrm{P}_2$，$\mathrm{P}_3$ の座標を $\alpha$ のみを用いて表せ。

(2) $\mathrm{P}_n$ の座標を $\alpha$ のみを用いて表せ。

(3) $n \to \infty$ のとき，$\mathrm{P}_n(a_n, b_n)$ がある点 $\mathrm{P}(a, b)$ に収束するための必要十分条件を $\alpha$ に関する条件として与え，その点 $\mathrm{P}(a, b)$ を求めよ。

## 答え

(1) $\mathrm{P}_2(1 + \alpha^2, \alpha + \alpha^3)$，$\mathrm{P}_3(1 + \alpha^2 + \alpha^4, \alpha + \alpha^3 + \alpha^5)$

(2) $\alpha \neq \pm 1$ のとき $\mathrm{P}_n\left(\dfrac{1 - \alpha^{2n}}{1 - \alpha^2}, \dfrac{\alpha(1 - \alpha^{2n})}{1 - \alpha^2}\right)$，$\alpha = \pm 1$ のとき $\mathrm{P}_n(n, n\alpha)$（$n = 0$ のときは $\alpha^0 = 1$ とする）

(3) 条件は $-1 < \alpha < 1$，$\mathrm{P}\left(\dfrac{1}{1 - \alpha^2}, \dfrac{\alpha}{1 - \alpha^2}\right)$
