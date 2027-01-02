# 名古屋大学 1998年度入試 後期 工学部 第2問

以下の問に答えよ。

(1) 次式を満足する平面上の点 $\mathrm{P}(x, y)$ が存在するためには，実数 $t$ はどのような範囲にあるべきか答えよ。ただし $t > 0$ とする。

$$
  2x + y - 5 \geqq 0, \quad x^2 + y^2 \leqq t^2
$$

(2) 点 $\mathrm{P}$ が前問の式を満足する領域を動くとき，$x + 2y$ を最大および最小にする点 $\mathrm{P}$ の座標を求めよ。

(3) 前問において $x + 2y$ の最大値を $t$ の関数として求め，そのグラフをかけ。

## 答え

(1) $t \geqq \sqrt{5}$

(2) 最大にする点は，$\sqrt{5} \leqq t \leqq \dfrac{5\sqrt{5}}{4}$ のとき $\left(2 - \sqrt{\dfrac{t^2 - 5}{5}}, 1 + 2\sqrt{\dfrac{t^2 - 5}{5}}\right)$，$t \geqq \dfrac{5\sqrt{5}}{4}$ のとき $\left(\dfrac{t}{\sqrt{5}}, \dfrac{2t}{\sqrt{5}}\right)$。最小にする点は $\left(2 + \sqrt{\dfrac{t^2 - 5}{5}}, 1 - 2\sqrt{\dfrac{t^2 - 5}{5}}\right)$

(3) 最大値は，$\sqrt{5} \leqq t \leqq \dfrac{5\sqrt{5}}{4}$ のとき $4 + 3\sqrt{\dfrac{t^2 - 5}{5}}$，$t \geqq \dfrac{5\sqrt{5}}{4}$ のとき $\sqrt{5}t$

グラフは，点 $(\sqrt{5}, 4)$ を端点（グラフに含む）とし，そこから点 $\left(\dfrac{5\sqrt{5}}{4}, \dfrac{25}{4}\right)$ まで上に凸の曲線（双曲線 $\dfrac{t^2}{5} - \dfrac{(y - 4)^2}{9} = 1$ の一部）で増加し，その先は原点を通る傾き $\sqrt{5}$ の直線 $y = \sqrt{5}t$ に沿って増加する。端点 $(\sqrt{5}, 4)$ での接線は $y$ 軸に平行で，点 $\left(\dfrac{5\sqrt{5}}{4}, \dfrac{25}{4}\right)$ では曲線と直線がなめらかにつながる。

![最大値のグラフ](answer-3.svg)
