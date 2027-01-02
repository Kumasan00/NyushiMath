# 北海道大学 2008年度入試 文系 第3問

$k$ を実数とし，$a_1 = 0$，$a_2 = 1$，$a_{n+2} = ka_{n+1} - a_n \quad (n = 1, 2, 3, \ldots)$ で数列 $\{a_n\}$ を定める。

(1) $k = 2$ のとき，一般項 $a_n$ を求めよ。

(2) すべての $n$ について $a_{n+2} - \beta a_{n+1} = \alpha(a_{n+1} - \beta a_n)$ を満たす $\alpha$，$\beta$ に対して，$\alpha + \beta = k$，$\alpha\beta = 1$ が成り立つことを示せ。

(3) (2) において，異なる実数 $\alpha$ と $\beta$ が存在するための $k$ の条件を求め，そのときの $\alpha$ と $\beta$ の値を求めよ。

## 答え

(1) $a_n = n - 1$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 条件は $k < -2$ または $k > 2$。このとき $(\alpha, \beta) = \left(\dfrac{k + \sqrt{k^2 - 4}}{2}, \dfrac{k - \sqrt{k^2 - 4}}{2}\right)$，$\left(\dfrac{k - \sqrt{k^2 - 4}}{2}, \dfrac{k + \sqrt{k^2 - 4}}{2}\right)$
