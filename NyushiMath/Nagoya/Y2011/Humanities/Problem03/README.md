# 名古屋大学 2011年度入試 文系 第3問

$xy$ 平面上に $3$ 点 $\mathrm{O}(0, 0)$，$\mathrm{A}(1, 0)$，$\mathrm{B}(0, 1)$ がある。

(1) $a > 0$ とする。$\mathrm{OP} : \mathrm{AP} = 1 : a$ を満たす点 $\mathrm{P}$ の軌跡を求めよ。

(2) $a > 1 > b > 0$ とする。$\mathrm{OP} : \mathrm{AP} : \mathrm{BP} = 1 : a : b$ を満たす点 $\mathrm{P}$ が存在するための $a$，$b$ に対する条件を求め，$ab$ 平面上に図示せよ。

(1) が理系 第3問 (1) と共通。(2) は $a$，$b$ の範囲が理系と異なる。[理系 第3問](../../Science/Problem03/README.md)・[共通の Lean ファイル](../../Common/DistanceRatioLocus/Solution.lean)

## 答え

(1) $a = 1$ のとき直線 $x = \dfrac{1}{2}$，$a \neq 1$ のとき中心 $\left(-\dfrac{1}{a^2 - 1}, 0\right)$，半径 $\dfrac{a}{|a^2 - 1|}$ の円

(2) 条件は $a > 1 > b > 0$ かつ $a + b \geqq \sqrt{2}$ かつ $a - b \leqq \sqrt{2}$

図示する領域は，$4$ 点 $(1, \sqrt{2} - 1)$，$(\sqrt{2}, 0)$，$(1 + \sqrt{2}, 1)$，$(1, 1)$ を頂点とする四角形の内部と境界の一部である。直線 $a + b = \sqrt{2}$ 上の辺と直線 $a - b = \sqrt{2}$ 上の辺は両端の点を除いて含み，直線 $a = 1$ 上の辺，直線 $b = 1$ 上の辺と $4$ つの頂点は含まない。

![a，b の条件を表す領域](answer-2.svg)
