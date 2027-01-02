# 放物線と線分で囲まれる図形の面積（北海道大学 1994年度入試 理I系・理II・III系 第3問）

直線 $x = 0$，$x = a$ $(a > 0)$ 上にそれぞれ点 $\mathrm{M}$ と $\mathrm{N}$ を，線分 $\mathrm{MN}$ が $2$ 次曲線 $C : y = ax - x^2$ と $2$ 点 $\mathrm{P}$，$\mathrm{Q}$ で交わるようにとる。図形 $S_1$，$S_2$，$S_3$ を次のように定める。

$S_1$：$\mathrm{P}$，$\mathrm{M}$，原点 $\mathrm{O}$ を頂点とし，$y$ 軸，曲線 $C$，線分 $\mathrm{MP}$ で囲まれる図形，

$S_2$：弧 $\mathrm{PQ}$ と線分 $\mathrm{PQ}$ で囲まれる図形，

$S_3$：$\mathrm{Q}$，$\mathrm{N}$，$\mathrm{A}(a, 0)$ を頂点とし $x = a$，曲線 $C$，線分 $\mathrm{NQ}$ で囲まれる図形。

いま，$S_2$ の面積が $S_1$ と $S_3$ の面積の和に等しいとする。

(1) 線分 $\mathrm{MN}$ は定点を通ることを示せ。

(2) 線分 $\mathrm{PQ}$ の長さが最小となるとき，$\mathrm{M}$，$\mathrm{N}$ を通る直線の方程式を求めよ。

- [理I系 第3問](../../ScienceI/Problem03/README.md)
- [理II・III系 第3問](../../ScienceIIAndIII/Problem03/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $y = \dfrac{a^2}{6}$
