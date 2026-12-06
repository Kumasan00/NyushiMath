# 東北大学 2026年度入試 後期 理系 第1問

座標空間において，原点 $\mathrm{O}$ を中心とする半径 $1$ の球面を $S$ とし，$S$ 上に $3$ 点 $\mathrm{A}(1, 0, 0)$，$\mathrm{B}(0, 1, 0)$，$\mathrm{C}(0, 0, 1)$ をとる。球面 $S$ 上の点 $\mathrm{P}$ に対し，内積の和

$$
  w = \overrightarrow{\mathrm{AP}} \cdot \overrightarrow{\mathrm{BP}} + \overrightarrow{\mathrm{BP}} \cdot \overrightarrow{\mathrm{CP}} + \overrightarrow{\mathrm{CP}} \cdot \overrightarrow{\mathrm{AP}}
$$

を考える。以下の問いに答えよ。

(1) 点 $\mathrm{P}$ が球面 $S$ 上を動くとき，$w$ の最大値と最小値，およびそれらを与える点 $\mathrm{P}$ の座標を求めよ。

(2) 球面 $S$ 上の点 $\mathrm{P}$ で $w = 1$ を満たすもの全体は，ある平面上の円になる。この円の中心の座標と半径を求めよ。

(3) 点 $\mathrm{D}(1, 2, 3)$ をとる。点 $\mathrm{P}$ が (2) で求めた円の周上を動くとき，$\left|\overrightarrow{\mathrm{PD}}\right|^2$ の最大値と最小値，およびそれらを与える点 $\mathrm{P}$ の座標を求めよ。

(2)(3) が文系 第1問 (1)(2) と共通。(1) は理系のみの設問。[文系 第1問](../../LateHumanities/Problem01/README.md)・[共通の Lean ファイル](../../Common/SphereDotProducts/Solution.lean)

## 答え

(1) 最大値は $3 + 2\sqrt{3}$，そのとき $\mathrm{P}\left(-\dfrac{1}{\sqrt{3}}, -\dfrac{1}{\sqrt{3}}, -\dfrac{1}{\sqrt{3}}\right)$。最小値は $3 - 2\sqrt{3}$，そのとき $\mathrm{P}\left(\dfrac{1}{\sqrt{3}}, \dfrac{1}{\sqrt{3}}, \dfrac{1}{\sqrt{3}}\right)$

(2) 中心 $\left(\dfrac{1}{3}, \dfrac{1}{3}, \dfrac{1}{3}\right)$，半径 $\sqrt{\dfrac{2}{3}}$

(3) 最大値は $11 + \dfrac{4}{\sqrt{3}}$，そのとき $\mathrm{P}\left(\dfrac{1}{3} + \dfrac{1}{\sqrt{3}}, \dfrac{1}{3}, \dfrac{1}{3} - \dfrac{1}{\sqrt{3}}\right)$。最小値は $11 - \dfrac{4}{\sqrt{3}}$，そのとき $\mathrm{P}\left(\dfrac{1}{3} - \dfrac{1}{\sqrt{3}}, \dfrac{1}{3}, \dfrac{1}{3} + \dfrac{1}{\sqrt{3}}\right)$
