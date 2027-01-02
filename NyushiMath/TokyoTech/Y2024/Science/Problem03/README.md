# 東京工業大学 2024年度入試 理系 第3問

$xy$ 平面上に，点 $\mathrm{A}(a, 0)$，$\mathrm{B}(0, b)$，$\mathrm{C}(-a, 0)$（ただし $0 < a < b$）をとる。点 $\mathrm{A}$，$\mathrm{B}$ を通る直線を $\ell$ とし，点 $\mathrm{C}$ を通り線分 $\mathrm{BC}$ に垂直な直線を $k$ とする。さらに，点 $\mathrm{A}$ を通り $y$ 軸に平行な直線と直線 $k$ との交点を $\mathrm{C}_1$ とし，点 $\mathrm{C}_1$ を通り $x$ 軸に平行な直線と直線 $\ell$ との交点を $\mathrm{A}_1$ とする。以下，$n = 1$，$2$，$3$，$\ldots$ に対して，点 $\mathrm{A}_n$ を通り $y$ 軸に平行な直線と直線 $k$ との交点を $\mathrm{C}_{n+1}$，点 $\mathrm{C}_{n+1}$ を通り $x$ 軸に平行な直線と直線 $\ell$ との交点を $\mathrm{A}_{n+1}$ とする。

(1) 点 $\mathrm{A}_n$，$\mathrm{C}_n$ の座標を求めよ。

(2) $\triangle\mathrm{CBA}_n$ の面積 $S_n$ を求めよ。

(3) $\displaystyle \lim_{n \to \infty} \frac{\mathrm{BA}_n}{\mathrm{BC}}$ を求めよ。

## 答え

(1) $r = \dfrac{a^2}{b^2}$ とおくと，$\mathrm{A}_n\left(\dfrac{a(a^2 + b^2 - 2a^2 r^n)}{b^2 - a^2}, -\dfrac{2a^2 b(1 - r^n)}{b^2 - a^2}\right)$，$\mathrm{C}_n\left(\dfrac{a(a^2 + b^2 - 2a^2 r^{n-1})}{b^2 - a^2}, -\dfrac{2a^2 b(1 - r^n)}{b^2 - a^2}\right)$

(2) $S_n = \dfrac{ab}{b^2 - a^2}\left\{a^2 + b^2 - 2a^2\left(\dfrac{a^2}{b^2}\right)^n\right\}$

(3) $\dfrac{a^2 + b^2}{b^2 - a^2}$
