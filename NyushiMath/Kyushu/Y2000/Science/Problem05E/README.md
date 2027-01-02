# 九州大学 2000年度入試 理系 第5問 [E]

次の問 $\boxed{\text{D}}$，$\boxed{\text{E}}$，$\boxed{\text{F}}$ より $1$ 問を選択して解答しなさい。

平面上の点の極座標を，原点 $\mathrm{O}$ からの距離 $r$（$\geqq 0$）と偏角 $\theta$ を用いて $(r, \theta)$ で表す。

(1) 平面上の $2$ 曲線

$$
  C_1: r = 2\cos(\pi + \theta), \quad C_2: r = 2(\cos\theta + 1) \quad \left(\text{ただし，} \frac{\pi}{2} < \theta < \frac{3\pi}{2}\right)
$$

の概形を描き，この $2$ 曲線 $C_1$，$C_2$ の交点の極座標を求めよ。

(2) 平面上の $3$ 点 $\mathrm{P}_1$，$\mathrm{P}_2$，$\mathrm{E}$ の極座標をそれぞれ $(r_1, \theta_1)$，$(r_2, \theta_2)$，$(1, 0)$ とするとき，三角形 $\mathrm{OEP}_1$ と三角形 $\mathrm{OP}_2\mathrm{Q}$ とが相似となる点 $\mathrm{Q}$ を $\mathrm{P}_1 * \mathrm{P}_2$ で表す。点 $\mathrm{P}_1 * \mathrm{P}_2$ の極座標を求めよ。ただし，点 $\mathrm{Q}$ は $\angle\mathrm{EOP}_1 = \angle\mathrm{P}_2\mathrm{OQ}$ となるように向きも込めて定める。

(3) $3$ 点 $\mathrm{O}$，$\mathrm{P}_1$，$\mathrm{P}_2$ が同一直線上にないとき，四辺形 $\mathrm{OP}_1\mathrm{RP}_2$ が平行四辺形となるような点 $\mathrm{R}$ を $\mathrm{P}_1 \circ \mathrm{P}_2$ で表す。$\mathrm{P}_1$，$\mathrm{P}_2$ の極座標が $(r_1, \theta_1)$，$(r_2, \theta_2)$ で $r_1 = r_2 = r$ のとき，点 $\mathrm{P}_1 \circ \mathrm{P}_2$ の極座標を求めよ。

(4) さらに，平面上の点 $\mathrm{P}$ の極座標を $(r, \theta)$ として，実数 $k$ に対し点 $k\mathrm{P}$ を，$k \geqq 0$ のときは極座標が $(kr, \theta)$ となる点，$k < 0$ のときは $(|k|r, \theta + \pi)$ となる点とする。(1) で求めた $2$ 曲線 $C_1$，$C_2$ の交点を $\mathrm{V}$ として，点 $k(\mathrm{V} \circ (\mathrm{V} * \mathrm{V}))$ が曲線 $C_1$ 上にあるための $k$ の条件を求めよ。

ほかの選択問題は [第5問 [D]](../Problem05D/README.md)，[第5問 [F]](../Problem05F/README.md)。

## 答え

(1) 直交座標を，極を原点，始線を $x$ 軸の正の部分として定める。$C_1$ は中心 $(-1, 0)$，半径 $1$ の円から原点を除いたもの。$C_2$ はカージオイド $r = 2(1 + \cos\theta)$ の $x < 0$ の部分と原点で，$x$ 軸に関して対称である。$\theta$ が $\dfrac{\pi}{2}$ から $\pi$ まで増加すると，$r$ は $2$ から $0$ まで減少し，$C_2$ は点 $(0, 2)$（含まない）から出て左に張り出し，$\theta = \dfrac{2\pi}{3}$ の点で $x$ 座標が最小値 $-\dfrac{1}{2}$ をとった後，原点で $x$ 軸に接する向きに尖って至る。$\pi \leqq \theta < \dfrac{3\pi}{2}$ の部分はこれと $x$ 軸に関して対称で，端点 $(0, -2)$ は含まない。

![2 曲線の概形](answer-1.svg)

交点の極座標は $\left(1, \dfrac{2\pi}{3}\right)$，$\left(1, \dfrac{4\pi}{3}\right)$。

(2) $(r_1r_2, \theta_1 + \theta_2)$

(3) $|\theta_1 - \theta_2| < \pi$ となるように偏角をとると $\left(2r\cos\dfrac{\theta_1 - \theta_2}{2}, \dfrac{\theta_1 + \theta_2}{2}\right)$

(4) $k = 2$
