# 九州大学 2007年度入試 理系 第3問

$a$，$b$ を正の数とし，空間内の $3$ 点 $\mathrm{A}(a, -a, b)$，$\mathrm{B}(-a, a, b)$，$\mathrm{C}(a, a, -b)$ を考える。$\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ を通る平面を $\alpha$，原点 $\mathrm{O}$ を中心とし $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ を通る球面を $S$ とおく。このとき，次の問いに答えよ。

(1) 線分 $\mathrm{AB}$ の中点を $\mathrm{D}$ とするとき，$\overrightarrow{\mathrm{DC}} \perp \overrightarrow{\mathrm{AB}}$ および $\overrightarrow{\mathrm{DO}} \perp \overrightarrow{\mathrm{AB}}$ であることを示せ。また $\triangle\mathrm{ABC}$ の面積を求めよ。

(2) ベクトル $\overrightarrow{\mathrm{DC}}$ と $\overrightarrow{\mathrm{DO}}$ のなす角を $\theta$ とするとき $\sin\theta$ を求めよ。また，平面 $\alpha$ に垂直で原点 $\mathrm{O}$ を通る直線と平面 $\alpha$ との交点を $\mathrm{H}$ とするとき，線分 $\mathrm{OH}$ の長さを求めよ。

(3) 点 $\mathrm{P}$ が球面 $S$ 上を動くとき，四面体 $\mathrm{ABCP}$ の体積の最大値を求めよ。ただし，$\mathrm{P}$ は平面 $\alpha$ 上にはないものとする。

## 答え

(1) 垂直であることは証明問題（[Solution.lean](Solution.lean) の `part1`）。$\triangle\mathrm{ABC}$ の面積は $2a\sqrt{a^2 + 2b^2}$

(2) $\sin\theta = \dfrac{a}{\sqrt{a^2 + 2b^2}}$，$\mathrm{OH} = \dfrac{ab}{\sqrt{a^2 + 2b^2}}$

(3) $\dfrac{2a}{3}\left\{ab + \sqrt{(a^2 + 2b^2)(2a^2 + b^2)}\right\}$
