# 名古屋大学 2014年度入試 文系 第1問

原点を中心とする半径 $1$ の円を $C$ とし，$x$ 軸上に点 $\mathrm{P}(a, 0)$ をとる。ただし $a > 1$ とする。$\mathrm{P}$ から $C$ へ引いた $2$ 本の接線の接点を結ぶ直線が $x$ 軸と交わる点を $\mathrm{Q}$ とする。

(1) $\mathrm{Q}$ の $x$ 座標を求めよ。

(2) 点 $\mathrm{R}$ が $C$ 上にあるとき，$\dfrac{\mathrm{PR}}{\mathrm{QR}}$ が $\mathrm{R}$ によらず一定であることを示し，その値を $a$ を用いて表せ。

(3) $C$ 上の点 $\mathrm{R}$ が $\angle\mathrm{PRQ} = 90^\circ$ をみたすとする。このような $\mathrm{R}$ の座標と線分 $\mathrm{PR}$ の長さを求めよ。

## 答え

(1) $\dfrac{1}{a}$

(2) $\mathrm{R}$ によらず一定であることは証明問題（[Solution.lean](Solution.lean) の `part2`）。$\dfrac{\mathrm{PR}}{\mathrm{QR}} = a$

(3) $\mathrm{R}\left(\dfrac{2a}{a^2 + 1}, \pm\dfrac{a^2 - 1}{a^2 + 1}\right)$，$\mathrm{PR} = \dfrac{a^2 - 1}{\sqrt{a^2 + 1}}$
