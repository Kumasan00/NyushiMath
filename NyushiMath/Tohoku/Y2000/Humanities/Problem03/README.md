# 東北大学 2000年度入試 文系 第3問

二つの正の数 $a$，$b$ に対し，$xy$ 平面上の $3$ 点を $\mathrm{A}(-a, 0)$，$\mathrm{B}(0, b)$，$\mathrm{C}(a, 0)$ とする。$0 < t < 1$ である各 $t$ に対し，線分 $\mathrm{AB}$ と $\mathrm{BC}$ を $t : 1 - t$ に内分する点をそれぞれ $\mathrm{P}(t)$，$\mathrm{Q}(t)$ とし，さらに線分 $\mathrm{P}(t)\mathrm{Q}(t)$ を $t : 1 - t$ に内分する点を $\mathrm{R}(t)$ とし，点 $\mathrm{R}(t)$，$0 \leqq t \leqq 1$ の描く曲線を $R$ とする。ただし，$\mathrm{R}(0) = \mathrm{A}$，$\mathrm{R}(1) = \mathrm{C}$ とする。

(1) 曲線 $R$ を $x$ と $y$ で表せ。

(2) $2$ 点 $\mathrm{P}(t)$，$\mathrm{Q}(t)$ を結ぶ直線 $\ell(t)$ の方程式を求め，$\ell(t)$ が，点 $\mathrm{R}(t)$ で曲線 $R$ に接することを示せ。

(3) 三角形 $\mathrm{ABC}$ 内で直線 $\ell(t)$，$0 \leqq t \leqq 1$ が通る点の領域を図示し，その面積 $S$ を求めよ。ただし，$\ell(0)$ は点 $\mathrm{A}$，$\mathrm{B}$ を通る直線とし，$\ell(1)$ は点 $\mathrm{B}$，$\mathrm{C}$ を通る直線とする。

## 答え

(1) $y = \dfrac{b}{2}\left(1 - \dfrac{x^2}{a^2}\right)$ $(-a \leqq x \leqq a)$

(2) $y = \dfrac{b(1 - 2t)}{a}x + b(2t^2 - 2t + 1)$（点 $\mathrm{R}(t)$ で曲線 $R$ に接することの証明は [Solution.lean](Solution.lean) の `part2`）

(3) 線分 $\mathrm{AB}$，$\mathrm{BC}$ と曲線 $R$ で囲まれた部分（境界を含む）。曲線 $R$ は頂点が $\left(0, \dfrac{b}{2}\right)$ の上に凸の放物線の弧で，点 $\mathrm{A}$ で直線 $\mathrm{AB}$ に，点 $\mathrm{C}$ で直線 $\mathrm{BC}$ に接する。面積は $S = \dfrac{1}{3}ab$

![直線 ℓ(t) が通る領域](answer-3.svg)
