# 筑波大学 2026年度入試 文理共通 第4問

$i$ を虚数単位とする。複素数平面の原点 $\mathrm{O}$ を中心とする半径 $1$ の円を $C$ とする。

(1) $C$ 上の点 $z_1$，$z_2$，$z_3$ に対し，$z_n = \cos\theta_n + i\sin\theta_n$（$n = 1, 2, 3$）とおく。ただし，$\theta_n$ は実数である。このとき

$$
  \left|\frac{1}{z_1}+\frac{1}{z_2}+\frac{1}{z_3}\right|^2
  = 3+2\{\cos(\theta_1-\theta_2)+\cos(\theta_2-\theta_3)+\cos(\theta_3-\theta_1)\}
$$

が成り立つことを示せ。

(2) 点 $w$ が $C$ 上を動くとき，$\left|\dfrac{1}{w}+\dfrac{1}{w^2}+\dfrac{1}{w^3}\right|$ の最大値と最小値を求め，最大値と最小値を与える $w$ をそれぞれ求めよ。

(3) 点 $z$ が $C$ 上を動くとき，$\left|1+\dfrac{1}{z^5}+\dfrac{1}{z^{10}}\right|$ を最小にする $z$ の個数を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 最大値は $3$（$w = 1$），最小値は $0$（$w = \dfrac{-1\pm\sqrt{3}i}{2}$）。

(3) $10$ 個。
