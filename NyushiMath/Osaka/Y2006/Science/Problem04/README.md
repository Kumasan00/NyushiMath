# 大阪大学 2006年度入試 理系 第4問

三角形 $\mathrm{OAB}$ の辺 $\mathrm{OA}$，$\mathrm{OB}$ 上に，それぞれ点 $\mathrm{P}$，$\mathrm{Q}$ をとり

$$
  \overrightarrow{\mathrm{OP}} = a\overrightarrow{\mathrm{OA}}, \quad \overrightarrow{\mathrm{OQ}} = b\overrightarrow{\mathrm{OB}} \quad (0 < a < 1, \quad 0 < b < 1)
$$

とする。三角形 $\mathrm{OAB}$ の重心 $\mathrm{G}$ が三角形 $\mathrm{OPQ}$ の内部に含まれるための必要十分条件を $a$，$b$ を用いて表せ。また，その条件を満たす点 $(a, b)$ はどのような範囲にあるかを座標平面上に図示せよ。ただし，三角形 $\mathrm{OPQ}$ の辺上の点は，三角形 $\mathrm{OPQ}$ の内部に含まれないと考える。

## 答え

必要十分条件は $a + b < 3ab$（$0 < a < 1$，$0 < b < 1$）

点 $(a, b)$ の範囲は，$\dfrac{1}{2} < a < 1$，$\dfrac{a}{3a - 1} < b < 1$ の表す領域（境界は含まない）。境界は，双曲線 $\left(a - \dfrac{1}{3}\right)\left(b - \dfrac{1}{3}\right) = \dfrac{1}{9}$ のうち点 $\left(\dfrac{1}{2}, 1\right)$ と点 $\left(1, \dfrac{1}{2}\right)$ を結ぶ部分（原点の側に凸の曲線）と，直線 $a = 1$ の $\dfrac{1}{2} \leqq b \leqq 1$ の部分，直線 $b = 1$ の $\dfrac{1}{2} \leqq a \leqq 1$ の部分からなる。双曲線の漸近線は直線 $a = \dfrac{1}{3}$，$b = \dfrac{1}{3}$ である。

![点 (a, b) の範囲の図](answer.svg)
