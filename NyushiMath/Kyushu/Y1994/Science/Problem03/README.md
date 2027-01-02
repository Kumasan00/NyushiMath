# 九州大学 1994年度入試 理系 第3問

$xy$ 座標平面で点 $\mathrm{P}$ は点 $\mathrm{A}(1, 0)$ を始点として，原点 $\mathrm{O}$ を中心とする半径 $1$ の円周上を正の向きに一定の速さで回転する。点 $\mathrm{Q}$ は動径 $\mathrm{OP}$ 上を原点 $\mathrm{O}$ から出発して一定の速さで $\mathrm{P}$ に向かって進み，点 $\mathrm{P}$ が円を $1$ 周して点 $\mathrm{A}$ に戻ってきた時にちょうど点 $\mathrm{P}$ に到達するとする。このときの点 $\mathrm{Q}$ の軌跡を $C$，$\angle \mathrm{POA} = \theta$，そして $C$ と線分 $\mathrm{OQ}$ とで囲まれる領域の面積を $S(\theta)$ とする。次の問に答えよ。

(1) $\mathrm{Q}$ の座標を $\theta$ を用いて表せ。

(2) 上の座標を $\mathrm{Q}(\theta)$ とする。点 $\mathrm{Q}(\pi)$ における $C$ の接線と $y$ 軸との交点の座標を求めよ。

(3) $0 \leqq \theta_1 < \theta_2 \leqq 2\pi$ のとき

$$
  \frac{1}{2}\left(\frac{\theta_1}{2\pi}\right)^2 < \frac{S(\theta_2) - S(\theta_1)}{\theta_2 - \theta_1} < \frac{1}{2}\left(\frac{\theta_2}{2\pi}\right)^2
$$

を示せ。

(4) $\dfrac{dS(\theta)}{d\theta}$ および $S(\theta)$ を求めよ。

## 答え

(1) $\left(\dfrac{\theta}{2\pi}\cos\theta, \dfrac{\theta}{2\pi}\sin\theta\right)$

(2) $\left(0, \dfrac{\pi}{2}\right)$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $\dfrac{dS(\theta)}{d\theta} = \dfrac{\theta^2}{8\pi^2}$，$S(\theta) = \dfrac{\theta^3}{24\pi^2}$
