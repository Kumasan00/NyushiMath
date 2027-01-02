# 東北大学 2024年度入試 理系 第4問

$xyz$ 空間において，点 $\mathrm{P}_1(3, -1, 1)$ を中心とし半径が $\sqrt{5}$ の球面 $S_1$ と，点 $\mathrm{P}_2(5, 0, -1)$ を中心とし半径が $\sqrt{2}$ の球面 $S_2$ を考える。

(1) 線分 $\mathrm{P}_1\mathrm{P}_2$ の長さを求めよ。

(2) $S_1$ と $S_2$ が交わりをもつことを示せ。この交わりは円となる。この円を $C$ とし，その中心を $\mathrm{P}_3$ とする。$C$ の半径および中心 $\mathrm{P}_3$ の座標を求めよ。

(3) (2) の円 $C$ に対し，$C$ を含む平面を $H$ とする。$xy$ 平面と $H$ の両方に平行で，大きさが $1$ のベクトルをすべて求めよ。

(4) 点 $\mathrm{Q}$ が (2) の円 $C$ 上を動くとき，$\mathrm{Q}$ と $xy$ 平面の距離 $d$ の最大値を求めよ。また，$d$ の最大値を与える点 $\mathrm{Q}$ の座標を求めよ。

## 答え

(1) $3$

(2) $C$ の半径は $1$，$\mathrm{P}_3\left(\dfrac{13}{3}, -\dfrac{1}{3}, -\dfrac{1}{3}\right)$（$S_1$ と $S_2$ が交わりをもつことの証明は [Solution.lean](Solution.lean) の `part2`）

(3) $\left(\dfrac{\sqrt{5}}{5}, -\dfrac{2\sqrt{5}}{5}, 0\right)$，$\left(-\dfrac{\sqrt{5}}{5}, \dfrac{2\sqrt{5}}{5}, 0\right)$

(4) $d$ の最大値は $\dfrac{1 + \sqrt{5}}{3}$，それを与える点は $\mathrm{Q}\left(\dfrac{65 - 4\sqrt{5}}{15}, -\dfrac{5 + 2\sqrt{5}}{15}, -\dfrac{1 + \sqrt{5}}{3}\right)$
