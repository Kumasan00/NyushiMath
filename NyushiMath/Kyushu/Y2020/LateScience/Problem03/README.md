# 九州大学 2020年度入試 後期 理系 第3問

正の定数 $r$ に対して座標空間内の $3$ 点 $\mathrm{O}(0, 0, 0)$，$\mathrm{A}(r, 0, 0)$，$\mathrm{B}(0, r, 0)$ を定める。また，平面 $y = \dfrac{1}{2}r$ 上の点 $\mathrm{C}$ に対して，線分 $\mathrm{AC}$ の中点を $\mathrm{P}$ とする。ただし，点 $\mathrm{C}$ の $z$ 座標は正である。このとき，以下の問いに答えよ。

(1) 点 $\mathrm{Q}$ は線分 $\mathrm{OB}$ 上の点とする。定数 $a$，$c$ に対し，点 $\mathrm{C}$ を位置 $\left(a, \dfrac{1}{2}r, c\right)$ に固定したとき，$|\overrightarrow{\mathrm{PQ}}|$ を最小とする点 $\mathrm{Q}$ の座標を求めよ。また，このときの $|\overrightarrow{\mathrm{PQ}}|$ を求めよ。

(2) (1) で求めた点 $\mathrm{Q}$ に対して，$\overrightarrow{\mathrm{PQ}}$ と $\overrightarrow{\mathrm{OQ}}$ のなす角が $90^\circ$ であることを示せ。

(3) 点 $\mathrm{C}$ は $|\overrightarrow{\mathrm{OA}}| = |\overrightarrow{\mathrm{BC}}|$ を満たしながら動くとする。(1) で求めた点 $\mathrm{Q}$ と $3$ 点 $\mathrm{O}$，$\mathrm{C}$，$\mathrm{P}$ を頂点とする四面体の体積が最大となる点 $\mathrm{C}$ の座標と，そのときの四面体 $\mathrm{OCPQ}$ の体積を求めよ。

## 答え

(1) $\mathrm{Q}\left(0, \dfrac{1}{4}r, 0\right)$，$|\overrightarrow{\mathrm{PQ}}| = \dfrac{1}{2}\sqrt{(a + r)^2 + c^2}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\mathrm{C}\left(0, \dfrac{1}{2}r, \dfrac{\sqrt{3}}{2}r\right)$，体積は $\dfrac{\sqrt{3}}{96}r^3$
