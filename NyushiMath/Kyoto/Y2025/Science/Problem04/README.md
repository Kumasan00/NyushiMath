# 京都大学 2025年度入試 理系 第4問

座標空間の $4$ 点 $\mathrm{O}$，$\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ は同一平面上にないとする。$s$，$t$，$u$ は $0$ でない実数とする。直線 $\mathrm{OA}$ 上の点 $\mathrm{L}$，直線 $\mathrm{OB}$ 上の点 $\mathrm{M}$，直線 $\mathrm{OC}$ 上の点 $\mathrm{N}$ を

$$
  \overrightarrow{\mathrm{OL}} = s\,\overrightarrow{\mathrm{OA}}, \quad
  \overrightarrow{\mathrm{OM}} = t\,\overrightarrow{\mathrm{OB}}, \quad
  \overrightarrow{\mathrm{ON}} = u\,\overrightarrow{\mathrm{OC}}
$$

が成り立つようにとる。

(1) $s$，$t$，$u$ が $\dfrac{1}{s} + \dfrac{2}{t} + \dfrac{3}{u} = 4$ を満たす範囲であらゆる値をとるとき，$3$ 点 $\mathrm{L}$，$\mathrm{M}$，$\mathrm{N}$ の定める平面 $\mathrm{LMN}$ は，$s$，$t$，$u$ の値に無関係な一定の点 $\mathrm{P}$ を通ることを示せ。さらに，そのような点 $\mathrm{P}$ はただ一つに定まることを示せ。

(2) 四面体 $\mathrm{OABC}$ の体積を $V$ とする。(1) における点 $\mathrm{P}$ について，四面体 $\mathrm{PABC}$ の体積を $V$ を用いて表せ。

理系 (1) の前半（平面 $\mathrm{LMN}$ が一定の点を通ること）が文系 第5問と共通。(1) の後半（一意性）と (2) は理系のみの設問。[文系 第5問](../../Humanities/Problem05/README.md)・[共通の Lean ファイル](../../Common/PlaneFixedPoint/Solution.lean)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{V}{2}$
