# 大阪大学 2008年度入試 後期 理系 第2問

$a$，$b$ を $a > b > 0$ をみたす定数とし，直線 $\ell$，$m$ をそれぞれ，$y = ax$，$y = bx$ とする。点 $\mathrm{P}_1(p, q)$ を $\ell$ 上にも $m$ 上にもない点とする。

(1) $\mathrm{P}_1$ から $\ell$ に下ろした垂線が $\ell$ と交わる点を $\mathrm{Q}$，$\mathrm{P}_1$ から $m$ に下ろした垂線が $m$ と交わる点を $\mathrm{R}$ とする。$\mathrm{Q}$ と $\mathrm{R}$ の座標をそれぞれ求めよ。

(2) 四角形 $\mathrm{P}_1\mathrm{Q}\mathrm{P}_2\mathrm{R}$ が平行四辺形となるように点 $\mathrm{P}_2$ をとる。$\mathrm{P}_1$ を $\mathrm{P}_2$ に移す一次変換 $f$ を表す行列 $M$ を求めよ。

(3) 一次変換 $f$ によって，$\mathrm{P}_2$ は $\mathrm{P}_3$ に，$\mathrm{P}_3$ は $\mathrm{P}_4$ に，$\ldots$，$\mathrm{P}_{n-1}$ は $\mathrm{P}_n$ に移るとする。このとき，$\mathrm{P}_n$ の座標を求めよ。

## 答え

(1) $\mathrm{Q}\left(\dfrac{p + aq}{1 + a^2}, \dfrac{a(p + aq)}{1 + a^2}\right)$，$\mathrm{R}\left(\dfrac{p + bq}{1 + b^2}, \dfrac{b(p + bq)}{1 + b^2}\right)$

(2) $M = \dfrac{1 + ab}{(1 + a^2)(1 + b^2)} \begin{pmatrix} 1 - ab & a + b \\ a + b & ab - 1 \end{pmatrix}$

(3) $K = \dfrac{(1 + ab)^2}{(1 + a^2)(1 + b^2)}$ とおくと，

$n$ が奇数のとき $\mathrm{P}_n\left(K^{\frac{n-1}{2}} p, K^{\frac{n-1}{2}} q\right)$

$n$ が偶数のとき $\mathrm{P}_n\left(K^{\frac{n}{2}} \cdot \dfrac{(1 - ab)p + (a + b)q}{1 + ab}, K^{\frac{n}{2}} \cdot \dfrac{(a + b)p - (1 - ab)q}{1 + ab}\right)$
