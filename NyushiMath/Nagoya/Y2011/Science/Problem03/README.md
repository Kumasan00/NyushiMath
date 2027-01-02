# 名古屋大学 2011年度入試 理系 第3問

$xy$ 平面上に $3$ 点 $\mathrm{O}(0, 0)$，$\mathrm{A}(1, 0)$，$\mathrm{B}(0, 1)$ がある。

(1) $a > 0$ とする。$\mathrm{OP} : \mathrm{AP} = 1 : a$ を満たす点 $\mathrm{P}$ の軌跡を求めよ。

(2) $a > 0$，$b > 0$ とする。$\mathrm{OP} : \mathrm{AP} : \mathrm{BP} = 1 : a : b$ を満たす点 $\mathrm{P}$ が存在するための $a$，$b$ に対する条件を求め，$ab$ 平面上に図示せよ。

(1) が文系 第3問 (1) と共通。(2) は $a$，$b$ の範囲が文系と異なる。[文系 第3問](../../Humanities/Problem03/README.md)・[共通の Lean ファイル](../../Common/DistanceRatioLocus/Solution.lean)

## 答え

(1) $a = 1$ のとき直線 $x = \dfrac{1}{2}$，$a \neq 1$ のとき中心 $\left(-\dfrac{1}{a^2 - 1}, 0\right)$，半径 $\dfrac{a}{|a^2 - 1|}$ の円

(2) 条件は $a > 0$，$b > 0$ かつ $a + b \geqq \sqrt{2}$ かつ $|a - b| \leqq \sqrt{2}$

図示する領域は，第 $1$ 象限のうち，線分 $a + b = \sqrt{2}$ の右上側で，平行な $2$ 直線 $b = a + \sqrt{2}$，$b = a - \sqrt{2}$ にはさまれた部分で，右上に限りなくのびる。境界の線分と $2$ つの半直線は，座標軸上の $2$ 点 $(\sqrt{2}, 0)$，$(0, \sqrt{2})$ を除いて含む。

![a，b の条件を表す領域](answer-2.svg)
