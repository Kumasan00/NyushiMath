# 北海道大学 1993年度入試 後期 理系 第2問

$xyz$ 空間に平面 $\alpha : x + y + 2z = 0$ がある。点 $\mathrm{P}(x, y, 0)$ と $\alpha$ に関して対称な点を $\mathrm{Q}(x', y', z')$ で表し，$(x, y)$ を $(x', y')$ に移す $xy$ 平面の変換を $f$ とする。

(1) $f$ は $1$ 次変換であることを示し，$f$ を表す行列 $X$ を求めよ。

(2) 点 $\mathrm{A}(\cos\theta, \sin\theta)$ の $f$ による像を $\mathrm{B}$ とする。$\mathrm{O}(0, 0)$ を原点として，$3$ 点 $\mathrm{O}$，$\mathrm{A}$，$\mathrm{B}$ が同一直線上にあるような $\theta$ $(0 \leqq \theta < 2\pi)$ を求め，そのときの $\mathrm{A}$，$\mathrm{B}$ の座標を求めよ。

## 答え

(1) $f$ が $1$ 次変換であることは証明問題（[Solution.lean](Solution.lean) の `part1`）。$X = \begin{pmatrix} \frac{2}{3} & -\frac{1}{3} \\ -\frac{1}{3} & \frac{2}{3} \end{pmatrix}$

(2) 次の $4$ つの場合である。

- $\theta = \dfrac{\pi}{4}$ のとき，$\mathrm{A}\left(\dfrac{\sqrt{2}}{2}, \dfrac{\sqrt{2}}{2}\right)$，$\mathrm{B}\left(\dfrac{\sqrt{2}}{6}, \dfrac{\sqrt{2}}{6}\right)$
- $\theta = \dfrac{3}{4}\pi$ のとき，$\mathrm{A}\left(-\dfrac{\sqrt{2}}{2}, \dfrac{\sqrt{2}}{2}\right)$，$\mathrm{B}\left(-\dfrac{\sqrt{2}}{2}, \dfrac{\sqrt{2}}{2}\right)$
- $\theta = \dfrac{5}{4}\pi$ のとき，$\mathrm{A}\left(-\dfrac{\sqrt{2}}{2}, -\dfrac{\sqrt{2}}{2}\right)$，$\mathrm{B}\left(-\dfrac{\sqrt{2}}{6}, -\dfrac{\sqrt{2}}{6}\right)$
- $\theta = \dfrac{7}{4}\pi$ のとき，$\mathrm{A}\left(\dfrac{\sqrt{2}}{2}, -\dfrac{\sqrt{2}}{2}\right)$，$\mathrm{B}\left(\dfrac{\sqrt{2}}{2}, -\dfrac{\sqrt{2}}{2}\right)$
