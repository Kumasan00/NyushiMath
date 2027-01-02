# 九州大学 1998年度入試 文系 第4問 [D]

次の問 $\boxed{\text{D}}$，$\boxed{\text{E}}$，$\boxed{\text{F}}$ より $1$ 問を選択して解答しなさい。

辺の長さ $1$ の正四面体 $\mathrm{OABC}$ において，$\vec{a} = \overrightarrow{\mathrm{OA}}$，$\vec{b} = \overrightarrow{\mathrm{OB}}$，$\vec{c} = \overrightarrow{\mathrm{OC}}$ とおき，線分 $\mathrm{OA}$ を $m : n$ に内分する点を $\mathrm{P}$，線分 $\mathrm{BC}$ を $m : n$ に内分する点を $\mathrm{Q}$，線分 $\mathrm{CO}$ を $m : n$ に内分する点を $\mathrm{R}$，線分 $\mathrm{AB}$ を $m : n$ に内分する点を $\mathrm{S}$ とする。（ただし，$m, n > 0$ とする。）

(1)

① $\overrightarrow{\mathrm{PQ}}$，$\overrightarrow{\mathrm{RS}}$ を $\vec{a}$，$\vec{b}$，$\vec{c}$ で表せ。

② $\vec{a}$ と $\vec{b}$ の内積を求めよ。

③ $\overrightarrow{\mathrm{PQ}}$ と $\overrightarrow{\mathrm{RS}}$ が垂直かどうかを調べよ。

(2)

① $m = n$ のとき点 $\mathrm{P}$，$\mathrm{Q}$，$\mathrm{R}$，$\mathrm{S}$ は同一平面上にあることを示せ。

② このとき $\mathrm{PQ}$，$\mathrm{RS}$ の交点を $\mathrm{G}$ として，$\overrightarrow{\mathrm{OG}}$ を $\vec{a}$，$\vec{b}$，$\vec{c}$ で表せ。

③ $\mathrm{G}$ は正四面体 $\mathrm{OABC}$ に外接する球の中心であることを示し，その球の半径を求めよ。

(1)①③，(2)②③ が理系 第5問 [D] (1)①②，(2)②③ と共通。(1)② と (2)① は文系のみの設問。[理系 第5問 [D]](../../Science/Problem05D/README.md)・[共通の Lean ファイル](../../Common/RegularTetrahedronDivision/Solution.lean)

ほかの選択問題は [第4問 [E]](../Problem04E/README.md)，[第4問 [F]](../Problem04F/README.md)。

## 答え

(1)

① $\overrightarrow{\mathrm{PQ}} = \dfrac{-m\vec{a} + n\vec{b} + m\vec{c}}{m + n}$，$\overrightarrow{\mathrm{RS}} = \dfrac{n\vec{a} + m\vec{b} - n\vec{c}}{m + n}$

② $\dfrac{1}{2}$

③ 垂直である（$m$，$n$ の値によらない）

(2)

① 証明問題（[Solution.lean](Solution.lean) の `part2_1`）

② $\overrightarrow{\mathrm{OG}} = \dfrac{1}{4}(\vec{a} + \vec{b} + \vec{c})$

③ 外接球の中心であることは証明問題（[Solution.lean](Solution.lean) の `part2_3`）。半径は $\dfrac{\sqrt{6}}{4}$
