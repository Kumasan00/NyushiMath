# 北海道大学 2018年度入試 後期 理系 第2問

$z$ を虚部が正である複素数とし，$\mathrm{O}(0)$，$\mathrm{P}(2)$，$\mathrm{Q}(2z)$ を複素数平面上の $3$ 点とする。$\triangle\mathrm{OPR}$，$\triangle\mathrm{PQS}$，$\triangle\mathrm{QOT}$ は $\triangle\mathrm{OPQ}$ の内部と重ならない正三角形とし，$3$ 点 $\mathrm{U}$，$\mathrm{V}$，$\mathrm{W}$ をそれぞれ $\triangle\mathrm{OPR}$，$\triangle\mathrm{PQS}$，$\triangle\mathrm{QOT}$ の重心とする。

(1) $3$ 点 $\mathrm{U}$，$\mathrm{V}$，$\mathrm{W}$ が表す複素数をそれぞれ $z$ で表せ。

(2) $\triangle\mathrm{UVW}$ は正三角形であることを示せ。

(3) $z$ が $|z - i| = \dfrac{1}{2}$ を満たしながら動くとき，$\triangle\mathrm{UVW}$ の重心 $\mathrm{G}$ の軌跡を複素数平面上に図示せよ。ただし，$i$ は虚数単位を表す。

## 答え

(1) $\mathrm{U}$ は $1 - \dfrac{\sqrt{3}}{3}i$，$\mathrm{V}$ は $\left(1 - \dfrac{\sqrt{3}}{3}i\right)z + 1 + \dfrac{\sqrt{3}}{3}i$，$\mathrm{W}$ は $\left(1 + \dfrac{\sqrt{3}}{3}i\right)z$。

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 点 $\dfrac{2}{3} + \dfrac{2}{3}i$ を中心とする半径 $\dfrac{1}{3}$ の円周の全体。

![重心 G の軌跡](answer-3.svg)
