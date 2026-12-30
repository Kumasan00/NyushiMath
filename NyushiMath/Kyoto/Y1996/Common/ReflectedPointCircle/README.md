# 円周を2回まわる点（京都大学 1996年度入試 理系・文系 第1問）

$xy$ 平面の原点 $\mathrm{O}$ を中心とし半径 $1$ の円 $C$ 上に定点 $\mathrm{A}$ をとる。同じ円上の点 $\mathrm{X}$ に対し，平面上の点 $\mathrm{Y}$ を

$$
  \overrightarrow{\mathrm{OY}} = \overrightarrow{\mathrm{OA}} - 2(\overrightarrow{\mathrm{OA}} \cdot \overrightarrow{\mathrm{OX}})\overrightarrow{\mathrm{OX}}
$$

で定める。ただし，$\overrightarrow{\mathrm{OA}} \cdot \overrightarrow{\mathrm{OX}}$ は $\overrightarrow{\mathrm{OA}}$ と $\overrightarrow{\mathrm{OX}}$ の内積である。

このとき

(1) $|\overrightarrow{\mathrm{OY}}| = 1$ であることを示せ。

(2) $\overrightarrow{\mathrm{OY}} = -\overrightarrow{\mathrm{OA}}$ となる点 $\mathrm{X}$ をすべて求めよ。

(3) 点 $\mathrm{X}$ が円 $C$ を $1$ 回まわるとき，点 $\mathrm{Y}$ は同じ円を $2$ 回まわることを示せ。

- [理系 第1問](../../Science/Problem01/README.md)
- [文系 第1問](../../Humanities/Problem01/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 点 $\mathrm{A}$ と，原点 $\mathrm{O}$ に関して $\mathrm{A}$ と対称な点（$\overrightarrow{\mathrm{OX}} = \pm\overrightarrow{\mathrm{OA}}$ となる $2$ 点）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
