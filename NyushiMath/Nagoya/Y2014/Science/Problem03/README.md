# 名古屋大学 2014年度入試 理系 第3問

$xy$ 平面の $y \geqq 0$ の部分にあり，$x$ 軸に接する円の列 $C_1, C_2, C_3, \ldots$ を次のように定める。

- $C_1$ と $C_2$ は半径 $1$ の円で，互いに外接する。
- 正の整数 $n$ に対し，$C_{n+2}$ は $C_n$ と $C_{n+1}$ に外接し，$C_n$ と $C_{n+1}$ の弧および $x$ 軸で囲まれる部分にある。

円 $C_n$ の半径を $r_n$ とする。

(1) 等式 $\dfrac{1}{\sqrt{r_{n+2}}} = \dfrac{1}{\sqrt{r_n}} + \dfrac{1}{\sqrt{r_{n+1}}}$ を示せ。

(2) すべての正の整数 $n$ に対して $\dfrac{1}{\sqrt{r_n}} = s\alpha^n + t\beta^n$ が成り立つように，$n$ によらない定数 $\alpha$，$\beta$，$s$，$t$ の値を一組与えよ。

(3) $n \to \infty$ のとき数列 $\left\{\dfrac{r_n}{k^n}\right\}$ が正の値に収束するように実数 $k$ の値を定め，そのときの極限値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\alpha = \dfrac{1 + \sqrt{5}}{2}$，$\beta = \dfrac{1 - \sqrt{5}}{2}$，$s = \dfrac{1}{\sqrt{5}}$，$t = -\dfrac{1}{\sqrt{5}}$

(3) $k = \dfrac{3 - \sqrt{5}}{2}$，極限値は $5$
