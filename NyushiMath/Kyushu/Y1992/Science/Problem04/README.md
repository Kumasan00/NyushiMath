# 九州大学 1992年度入試 理系 第4問

立方体 $\mathrm{ABCD}$-$\mathrm{EFGH}$ の辺 $\mathrm{AE}$，$\mathrm{CG}$ の中点を，それぞれ，$\mathrm{L}$，$\mathrm{M}$ とする。点 $\mathrm{X}$ が辺 $\mathrm{AB}$ 上を動くとき，$3$ 点 $\mathrm{L}$，$\mathrm{M}$，$\mathrm{X}$ を通る平面によるこの立方体の切り口を $K_{\mathrm{X}}$ とし，この多角形 $K_{\mathrm{X}}$ の周の長さが最小となる点を $\mathrm{X}_0$ とする。このとき，次の問に答えよ。

(1) $\mathrm{AB} = 2$，$\mathrm{AX} = 2t$ として，$K_{\mathrm{X}}$ の周の長さ $s(t)$ を表す式を求めよ。

(2) $\mathrm{X}_0$ は辺 $\mathrm{AB}$ の中点であることを示せ。

(3) 直線 $\mathrm{DF}$ は $\mathrm{L}$，$\mathrm{M}$，$\mathrm{X}_0$ を通る平面に垂直であることを証明せよ。

(4) $\angle \mathrm{LX}_0\mathrm{M}$ を求めよ。

![立方体と点 L，M，X](figure.svg)

（図：面 $\mathrm{ABCD}$ を上，面 $\mathrm{EFGH}$ を下にした立方体。$4$ 本の辺 $\mathrm{AE}$，$\mathrm{BF}$，$\mathrm{CG}$，$\mathrm{DH}$ は上下の面に垂直である。$\mathrm{L}$ は辺 $\mathrm{AE}$ の中点，$\mathrm{M}$ は辺 $\mathrm{CG}$ の中点，$\mathrm{X}$ は辺 $\mathrm{AB}$ 上の点である。）

## 答え

(1) $s(t) = 4\sqrt{4t^2 + 1} + 4\sqrt{2}(1 - t)$ $(0 \leqq t \leqq 1)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $\angle \mathrm{LX}_0\mathrm{M} = 90^\circ$
