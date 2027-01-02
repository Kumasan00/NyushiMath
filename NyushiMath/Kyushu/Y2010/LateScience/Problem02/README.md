# 九州大学 2010年度入試 後期 理系 第2問

鋭角三角形 $\mathrm{ABC}$ において，$\vec{a} = \overrightarrow{\mathrm{CA}}$，$\vec{b} = \overrightarrow{\mathrm{CB}}$ とする。以下の問いに答えよ。

1\. 線分 $\mathrm{AC}$ を $1 : 2$ に内分する点を $\mathrm{P}$，線分 $\mathrm{BC}$ を $2 : 3$ に内分する点を $\mathrm{Q}$ とする。ここで線分 $\mathrm{AC}$ の長さを $|\mathrm{AC}|$ で表すとして，$|\mathrm{AC}| = 12$ および $|\mathrm{BC}| = 5\sqrt{5}$ とする。このとき，$|\mathrm{AQ}| > |\mathrm{BP}|$ であることを示せ。

2\. $n$ を正の整数，$r$ を $0 < r < 1$ をみたす実数とする。線分 $\mathrm{AC}$ を $1 - r : r$ に内分する点を $\mathrm{E}$，線分 $\mathrm{BC}$ を $1 - r^n : r^n$ に内分する点を $\mathrm{F}$ とし，線分 $\mathrm{AF}$ と線分 $\mathrm{BE}$ の交点を $\mathrm{R}$ とする。$\overrightarrow{\mathrm{CR}}$ を $\vec{a}$，$\vec{b}$，$n$，$r$ を用いて表せ。

3\. 2\. において，$n$ を固定して $r \to 1$ としたとき，交点 $\mathrm{R}$ は辺 $\mathrm{AB}$ 上のある点 $\mathrm{S}$ に近づく。このとき，$|\mathrm{AS}| : |\mathrm{SB}|$ を求めよ。

## 答え

1\. 証明問題（[Solution.lean](Solution.lean) の `part1`）

2\. $\overrightarrow{\mathrm{CR}} = \dfrac{r(1 - r^n)}{1 - r^{n+1}}\vec{a} + \dfrac{r^n(1 - r)}{1 - r^{n+1}}\vec{b}$

3\. $|\mathrm{AS}| : |\mathrm{SB}| = 1 : n$
