# 大阪大学 1995年度入試 後期 理学部 第2問

(1) 平面 $H : ax + ay + bz = 1$（$ab \neq 0$）を考える。一般に点 $\mathrm{P}(x, y, 0)$ に対し，$\mathrm{P}$ をとおり $H$ に垂直な直線が $H$ と交わる点を $\mathrm{Q}(X, Y, Z)$ とする。次の等式が成り立つように $k$，$\ell$，$m$，$k'$，$\ell'$，$m'$ を定めよ。

$$
  X = kx + \ell y + m, \quad Y = k'x + \ell'y + m'
$$

(2) 点 $(x, y)$ に点 $(X, Y) = (kx + \ell y + m, k'x + \ell'y + m')$ を対応させる写像を $f$ とおく。

いま，点 $\mathrm{A}(\alpha, \beta)$ から始めて点 $\mathrm{A}_1$，$\mathrm{A}_2$，$\ldots$ を $\mathrm{A}_1 = \mathrm{A}$，$\mathrm{A}_n = f(\mathrm{A}_{n-1})$（$n = 2, 3, \ldots$）により定める。$\mathrm{A}_n$ の $x$ 座標および $y$ 座標をそれぞれ $x_n$，$y_n$ とする。

(i) $\mathrm{A}_1$，$\mathrm{A}_2$，$\ldots$ はすべて同一直線上にあることを示せ。

(ii) $x_n$，$y_n$ を $n$，$\alpha$，$\beta$，$a$，$b$ で表せ。また $\displaystyle\lim_{n \to \infty} x_n$，$\displaystyle\lim_{n \to \infty} y_n$ を $\alpha$，$\beta$，$a$，$b$ で表せ。

## 答え

(1) $k = \ell' = \dfrac{a^2 + b^2}{2a^2 + b^2}$，$\ell = k' = -\dfrac{a^2}{2a^2 + b^2}$，$m = m' = \dfrac{a}{2a^2 + b^2}$

(2)

(i) 証明問題（[Solution.lean](Solution.lean) の `part2_1`）

(ii) $x_n = \dfrac{1}{2}\left\{\alpha - \beta + \dfrac{1}{a} + \left(\alpha + \beta - \dfrac{1}{a}\right)\left(\dfrac{b^2}{2a^2 + b^2}\right)^{n-1}\right\}$，$y_n = \dfrac{1}{2}\left\{\beta - \alpha + \dfrac{1}{a} + \left(\alpha + \beta - \dfrac{1}{a}\right)\left(\dfrac{b^2}{2a^2 + b^2}\right)^{n-1}\right\}$

$\displaystyle\lim_{n \to \infty} x_n = \dfrac{1}{2}\left(\alpha - \beta + \dfrac{1}{a}\right)$，$\displaystyle\lim_{n \to \infty} y_n = \dfrac{1}{2}\left(\beta - \alpha + \dfrac{1}{a}\right)$
