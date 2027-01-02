# 大阪大学 2001年度入試 後期 理系 第3問

座標平面上において，点 $\mathrm{P}$ と点 $\mathrm{Q}$ は時刻 $0$ から $\pi$ まで，次の条件にしたがって動く。

点 $\mathrm{P}$ は点 $\mathrm{A}(-1, 0)$ を出発し，原点 $\mathrm{O}$ を中心とする半径 $1$ の円周上を時計回りに動く。ただし，時刻 $t$ で $\mathrm{P}$ は $\angle\mathrm{POA} = t \quad (0 \leqq t \leqq \pi)$ をみたす。点 $\mathrm{P}$ を通り $x$ 軸に垂直な直線が直線 $y = -1$ と交わる点を $\mathrm{H}$ とする。

点 $\mathrm{Q}$ は $\mathrm{P}$ の回りを反時計回りに

$$
  \mathrm{PQ} = t \quad (0 \leqq t \leqq \pi) \quad \text{および} \quad \angle\mathrm{HPQ} = t \quad (0 < t \leqq \pi)
$$

をみたすように動く。時刻 $\pi$ における $\mathrm{Q}$ の位置を $\mathrm{B}$ とする。次の問いに答えよ。

(1) 時刻 $t$ における $\mathrm{Q}$ の座標を $(x, y)$ とする。$x$ と $y$ を $t$ で表し，$y$ は $t$ について単調に増加することを示せ。

(2) 時刻 $\dfrac{j\pi}{6}$ と $\dfrac{(j + 1)\pi}{6}$ の間で $\mathrm{Q}$ の $x$ 座標が最大値をとるように整数 $j$ を定めよ。

(3) 点 $\mathrm{A}$ を通り $y$ 軸に平行な直線，点 $\mathrm{B}$ を通り $x$ 軸に平行な直線，および $\mathrm{Q}$ の軌跡で囲まれた部分の面積 $S$ を求めよ。

## 答え

(1) $x = t\sin t - \cos t$，$y = \sin t - t\cos t$。単調に増加することは証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $j = 4$

(3) $S = \dfrac{\pi^3}{6} + \pi$
