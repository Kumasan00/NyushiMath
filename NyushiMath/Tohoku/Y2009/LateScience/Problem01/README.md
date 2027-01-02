# 東北大学 2009年度入試 後期 理系 第1問

一直線上にない $3$ 点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ の位置ベクトルをそれぞれ $\vec{a}$，$\vec{b}$，$\vec{c}$ とする。$0 < t < 1$ を満たす実数 $t$ に対して，三角形 $\triangle\mathrm{ABC}$ の辺 $\mathrm{BC}$，$\mathrm{CA}$，$\mathrm{AB}$ を $t : (1 - t)$ に内分する点をそれぞれ $\mathrm{D}$，$\mathrm{E}$，$\mathrm{F}$ とする。また，線分 $\mathrm{BE}$ と $\mathrm{CF}$ の交点を $\mathrm{G}$，線分 $\mathrm{CF}$ と $\mathrm{AD}$ の交点を $\mathrm{H}$，線分 $\mathrm{AD}$ と $\mathrm{BE}$ の交点を $\mathrm{I}$ とする。以下の問いに答えよ。

(1) 実数 $x$，$y$，$z$ が $x + y + z = 0$，$x\vec{a} + y\vec{b} + z\vec{c} = \vec{0}$ を満たすとき，$x = y = z = 0$ となることを示せ。

(2) 点 $\mathrm{G}$ の位置ベクトル $\vec{g}$ を $\vec{a}$，$\vec{b}$，$\vec{c}$，$t$ で表せ。

(3) $3$ 点 $\mathrm{G}$，$\mathrm{H}$，$\mathrm{I}$ が一致するような $t$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\vec{g} = \dfrac{t(1 - t)\vec{a} + t^2\vec{b} + (1 - t)^2\vec{c}}{1 - t + t^2}$

(3) $t = \dfrac{1}{2}$
