# 京都大学 1995年度入試 文系 第4問

点 $(1, 1)$ を通るだ円 $E$：

$$
  E = \left\{ (x, y) \,\middle|\, \frac{x^2}{a^2} + \frac{y^2}{b^2} = 1 \right\} \quad (a, b > 0)
$$

を $1$ 次変換 $f = \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$ で移した集合を $C$ とする。

(1) $|t| < 2$ ならば，直線 $x = t$ は異なる $2$ 点 $\mathrm{A}_1$，$\mathrm{A}_2$ で $C$ と交わることを示せ。

(2) $|t| < 2$，$t^2 \neq b^2$ とする。(1) の $\mathrm{A}_1$，$\mathrm{A}_2$ とそれぞれ同じ $y$ 座標をもつ点 $\mathrm{B}_1$，$\mathrm{B}_2$（$\mathrm{B}_1 \neq \mathrm{A}_1$，$\mathrm{B}_2 \neq \mathrm{A}_2$）が $C$ 上にあることを示し，線分の長さの比 $\dfrac{\mathrm{B}_1\mathrm{B}_2}{\mathrm{A}_1\mathrm{A}_2}$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\mathrm{B}_1$，$\mathrm{B}_2$ が $C$ 上にあることは証明問題（[Solution.lean](Solution.lean) の `part2`）。$\dfrac{\mathrm{B}_1\mathrm{B}_2}{\mathrm{A}_1\mathrm{A}_2} = \sqrt{5}$
