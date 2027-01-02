# 東北大学 2000年度入試 後期 理系 第2問

(1) $\vec{0}$ でない平面ベクトル $\vec{a}$，$\vec{b}$，$\vec{c}$ が，

$$
  \frac{\vec{a}}{|\vec{a}|} + \frac{\vec{b}}{|\vec{b}|} + \frac{\vec{c}}{|\vec{c}|} = \vec{0}
$$

を満たすとき，三つのベクトルの互いになす角をそれぞれ求めよ。

(2) $\vec{a} \neq \vec{0}$，$\vec{x}$ を任意の平面ベクトルとするとき，

$$
  |\vec{a} - \vec{x}| \geqq |\vec{a}| - \vec{x} \cdot \frac{\vec{a}}{|\vec{a}|}
$$

であることを示せ。

ここで，$\vec{x} \cdot \dfrac{\vec{a}}{|\vec{a}|}$ は $\vec{x}$ と $\dfrac{\vec{a}}{|\vec{a}|}$ の内積を表す。

(3) すべての内角が $120^\circ$ 未満の三角形 $\mathrm{ABC}$ の内部の点 $\mathrm{X}$ から各頂点までの距離の和

$$
  |\overrightarrow{\mathrm{XA}}| + |\overrightarrow{\mathrm{XB}}| + |\overrightarrow{\mathrm{XC}}|
$$

が最小となるような $\mathrm{X}$ を求めよ。

## 答え

(1) どの $2$ つのベクトルのなす角も $120^\circ$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\angle\mathrm{AXB} = \angle\mathrm{BXC} = \angle\mathrm{CXA} = 120^\circ$ となる点 $\mathrm{X}$（三角形 $\mathrm{ABC}$ の内部にただ $1$ つ存在する）
