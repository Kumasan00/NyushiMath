# 大阪大学 2016年度入試 理系 第5問

円上の $5$ 点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$，$\mathrm{E}$ は反時計回りにこの順に並び，円周を $5$ 等分している。$5$ 点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$，$\mathrm{E}$ を頂点とする正五角形を $\mathrm{R}_1$ とする。$\overrightarrow{\mathrm{AB}} = \vec{a}$，$\overrightarrow{\mathrm{CD}} = \vec{c}$ とおき，$\vec{a}$ の大きさを $x$ とする。

(1) $\overrightarrow{\mathrm{AC}}$ の大きさを $y$ とするとき，$x^2 = y(y - x)$ がなりたつことを示せ。

(2) $\overrightarrow{\mathrm{BC}}$ を $\vec{a}$，$\vec{c}$ を用いて表せ。

(3) $\mathrm{R}_1$ の対角線の交点として得られる $\mathrm{R}_1$ の内部の $5$ つの点を頂点とする正五角形を $\mathrm{R}_2$ とする。$\mathrm{R}_2$ の一辺の長さを $x$ を用いて表せ。

(4) $n = 1, 2, 3, \ldots$ に対して，$\mathrm{R}_n$ の対角線の交点として得られる $\mathrm{R}_n$ の内部の $5$ つの点を頂点とする正五角形を $\mathrm{R}_{n+1}$ とし，$\mathrm{R}_n$ の面積を $S_n$ とする。

$$
  \lim_{n \to \infty} \frac{1}{S_1} \sum_{k=1}^{n} (-1)^{k+1} S_k
$$

を求めよ。

![円に内接する正五角形 ABCDE と対角線が作る正五角形](figure.svg)

斜線部分が $\mathrm{R}_2$

（図：円に内接する正五角形 $\mathrm{ABCDE}$ が，$\mathrm{A}$ を一番上にして，$\mathrm{A}$ から反時計回りに $\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$，$\mathrm{E}$ の順にかかれている。$5$ 本の対角線が点線でかかれ，それらに囲まれた中央の正五角形 $\mathrm{R}_2$ に斜線が引かれている。）

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\overrightarrow{\mathrm{BC}} = \dfrac{1 + \sqrt{5}}{2}(\vec{a} + \vec{c})$

(3) $\dfrac{3 - \sqrt{5}}{2}x$

(4) $\dfrac{3 + \sqrt{5}}{6}$
