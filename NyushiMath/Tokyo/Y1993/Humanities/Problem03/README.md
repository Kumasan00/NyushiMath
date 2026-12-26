# 東京大学 1993年度入試 文科 第3問

$xyz$ 空間内の原点を中心とする半径 $1$ の球面

$$
  S = \{(x, y, z) \mid x^2 + y^2 + z^2 = 1,\ x, y, z \text{ は実数}\}
$$

を考え，$S$ 上の定点 $(0, 0, 1)$ を $\mathrm{A}$ とする。

$\mathrm{A}$ とことなる $S$ 上の点 $\mathrm{P}(x, y, z)$ に対し，直線 $\mathrm{AP}$ と $xy$ 平面の交点を $\mathrm{Q}(u, v, 0)$ とする。

$k$ を正の定数とし，点 $\mathrm{P}$ が

$$
  x^2 + y^2 + z^2 = 1, \quad x \geqq \frac{1}{k}, \quad y \geqq \frac{1}{k}, \quad z \geqq \frac{1}{k}
$$

をみたしながら動くとき，対応する点 $\mathrm{Q}$ の動く範囲を $uv$ 平面上に図示せよ。

## 答え

- $0 < k < \sqrt{3}$ のとき，条件を満たす点 $\mathrm{P}$ は存在せず，$\mathrm{Q}$ の動く範囲は空集合である。
- $k = \sqrt{3}$ のとき，$1$ 点 $\left(\dfrac{\sqrt{3} + 1}{2}, \dfrac{\sqrt{3} + 1}{2}\right)$ だけである。
- $k > \sqrt{3}$ のとき，連立不等式

  $$
    (u - k)^2 + v^2 \leqq k^2 - 1, \quad u^2 + (v - k)^2 \leqq k^2 - 1, \quad u^2 + v^2 \geqq \frac{k + 1}{k - 1}
  $$

  の表す範囲で，境界はすべて含む。これは次の $3$ 点を頂点とし，$3$ つの円弧で囲まれた図形で，直線 $u = v$ に関して対称である。

  $$
    \mathrm{B}\left(\frac{1}{k - 1}, \frac{\sqrt{k^2 - 2}}{k - 1}\right), \quad \mathrm{C}\left(\frac{\sqrt{k^2 - 2}}{k - 1}, \frac{1}{k - 1}\right), \quad \mathrm{D}\left(\frac{k + \sqrt{k^2 - 2}}{2}, \frac{k + \sqrt{k^2 - 2}}{2}\right)
  $$

  弧 $\mathrm{BD}$ は円 $(u - k)^2 + v^2 = k^2 - 1$，弧 $\mathrm{CD}$ は円 $u^2 + (v - k)^2 = k^2 - 1$，弧 $\mathrm{BC}$ は円 $u^2 + v^2 = \dfrac{k + 1}{k - 1}$ の上にある。図は $k = \dfrac{5}{2}$ の場合である。

![点 Q の動く範囲の図](answer.svg)
