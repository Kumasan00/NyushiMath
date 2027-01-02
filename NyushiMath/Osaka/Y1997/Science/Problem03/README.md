# 大阪大学 1997年度入試 理系 第3問

楕円 $\dfrac{x^2}{a^2} + \dfrac{y^2}{b^2} = 1$（$a > b > 0$）と双曲線 $\dfrac{x^2}{a^2} - \dfrac{y^2}{c^2} = 1$（$c > 0$）を考える。

点 $\mathrm{P}(s, t)$（$s > 0$，$t > 0$）を双曲線上にとり，原点 $\mathrm{O}$ と点 $\mathrm{P}$ を結ぶ線分と楕円の交点を $\mathrm{Q}$ とする。点 $\mathrm{P}$ における双曲線の接線が $x$ 軸と交わる点を $\mathrm{A}$，点 $\mathrm{Q}$ における楕円の接線が $x$ 軸と交わる点を $\mathrm{B}$ とする。

点 $\mathrm{P}$ を直線 $\mathrm{PA}$ と直線 $\mathrm{QB}$ が直交するようにとるとき，以下の問いに答えよ。

(1) 点 $\mathrm{P}$ の座標を求めよ。

(2) 点 $\mathrm{A}$，$\mathrm{B}$ はそれぞれ楕円，双曲線の焦点であることを示せ。

(3) $k$ を $0 < k < 1$ をみたす定数とする。$a$，$b$，$c$ が $a^2 + c^2 = 1$，$a^2 - b^2 = k^2$ をみたしながら変化するとき，直線 $\mathrm{PA}$ と直線 $\mathrm{QB}$ の交点 $\mathrm{R}$ の $y$ 座標が最大となるような $a$，$b$，$c$ を求めよ。

## 答え

(1) $\mathrm{P}\left(\dfrac{a^2}{\sqrt{a^2 - b^2}}, \dfrac{bc}{\sqrt{a^2 - b^2}}\right)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $a = \sqrt{\dfrac{1 + k^2}{2}}$，$b = c = \sqrt{\dfrac{1 - k^2}{2}}$
