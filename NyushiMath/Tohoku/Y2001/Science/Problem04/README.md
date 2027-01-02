# 東北大学 2001年度入試 理系 第4問

四面体 $\mathrm{OABC}$ において，$\vec{a} = \overrightarrow{\mathrm{OA}}$，$\vec{b} = \overrightarrow{\mathrm{OB}}$，$\vec{c} = \overrightarrow{\mathrm{OC}}$ とおく。線分 $\mathrm{OA}$，$\mathrm{OB}$，$\mathrm{OC}$，$\mathrm{BC}$，$\mathrm{CA}$，$\mathrm{AB}$ の中点をそれぞれ，$\mathrm{L}$，$\mathrm{M}$，$\mathrm{N}$，$\mathrm{P}$，$\mathrm{Q}$，$\mathrm{R}$ とし，$\vec{p} = \overrightarrow{\mathrm{LP}}$，$\vec{q} = \overrightarrow{\mathrm{MQ}}$，$\vec{r} = \overrightarrow{\mathrm{NR}}$ とおく。

(1) 線分 $\mathrm{LP}$，$\mathrm{MQ}$，$\mathrm{NR}$ は $1$ 点で交わることを示せ。

(2) $\vec{a}$，$\vec{b}$，$\vec{c}$ を $\vec{p}$，$\vec{q}$，$\vec{r}$ を用いて表せ。

(3) 直線 $\mathrm{LP}$，$\mathrm{MQ}$，$\mathrm{NR}$ が互いに直交するとする。$\mathrm{X}$ を $\overrightarrow{\mathrm{AX}} = \overrightarrow{\mathrm{LP}}$ となる空間の点とするとき，四面体 $\mathrm{XABC}$ の体積および四面体 $\mathrm{OABC}$ の体積を $|\vec{p}|$，$|\vec{q}|$，$|\vec{r}|$ を用いて表せ。

(1)(2) が文系 第4問 (1)(2) と共通。(3) の四面体 $\mathrm{XABC}$ の体積は文系 第4問 (3) と共通で，四面体 $\mathrm{OABC}$ の体積は理系のみの設問。[文系 第4問](../../Humanities/Problem04/README.md)・[共通の Lean ファイル](../../Common/TetrahedronMidpoints/Solution.lean)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\vec{a} = \vec{q} + \vec{r}$，$\vec{b} = \vec{r} + \vec{p}$，$\vec{c} = \vec{p} + \vec{q}$

(3) 四面体 $\mathrm{XABC}$ の体積は $\dfrac{1}{6}|\vec{p}||\vec{q}||\vec{r}|$，四面体 $\mathrm{OABC}$ の体積は $\dfrac{1}{3}|\vec{p}||\vec{q}||\vec{r}|$
