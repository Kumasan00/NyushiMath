# 東京工業大学 2021年度入試 理系 第4問

$S$ を，座標空間内の原点 $\mathrm{O}$ を中心とする半径 $1$ の球面とする。$S$ 上を動く点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ に対して

$$
  F = 2(\mathrm{AB}^2 + \mathrm{BC}^2 + \mathrm{CA}^2) - 3(\mathrm{AD}^2 + \mathrm{BD}^2 + \mathrm{CD}^2)
$$

とおく。以下の問いに答えよ。

(1) $\overrightarrow{\mathrm{OA}} = \vec{a}$，$\overrightarrow{\mathrm{OB}} = \vec{b}$，$\overrightarrow{\mathrm{OC}} = \vec{c}$，$\overrightarrow{\mathrm{OD}} = \vec{d}$ とするとき，$\vec{a}$，$\vec{b}$，$\vec{c}$，$\vec{d}$ によらない定数 $k$ によって

$$
  F = k(\vec{a} + \vec{b} + \vec{c}) \cdot (\vec{a} + \vec{b} + \vec{c} - 3\vec{d})
$$

と書けることを示し，定数 $k$ を求めよ。

(2) 点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ が球面 $S$ 上を動くときの，$F$ の最大値 $M$ を求めよ。

(3) 点 $\mathrm{C}$ の座標が $\left(-\dfrac{1}{4}, \dfrac{\sqrt{15}}{4}, 0\right)$，点 $\mathrm{D}$ の座標が $(1, 0, 0)$ であるとき，$F = M$ となる $S$ 上の点 $\mathrm{A}$，$\mathrm{B}$ の組をすべて求めよ。

## 答え

(1) $k = -2$。このように書けることは証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $M = \dfrac{9}{2}$

(3) $\mathrm{A}$，$\mathrm{B}$ がともに点 $\left(\dfrac{7}{8}, -\dfrac{\sqrt{15}}{8}, 0\right)$ である組のみ
