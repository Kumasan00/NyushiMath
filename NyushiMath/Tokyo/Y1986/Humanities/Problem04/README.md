# 東京大学 1986年度入試 文科 第4問

平面 $S$ の一点 $\mathrm{A}$ と正数 $\alpha \ (\alpha < 180)$ をとる。点の集合として $S$ から $S$ への写像 $\varphi$ が，次の三つの条件 (i)，(ii)，(iii) をみたすとき，$\varphi$ は $\mathrm{A}$ を中心とする正の向きの $\alpha^\circ$ 回転とよばれる。

(i) $\varphi(\mathrm{A}) = \mathrm{A}$

(ii) $S$ の任意の点 $\mathrm{P} \ (\neq \mathrm{A})$ に対し，$\mathrm{AP} = \mathrm{A}\varphi(\mathrm{P})$，$\angle \mathrm{PA}\varphi(\mathrm{P}) = \alpha^\circ$

(iii) 人が三角形 $\mathrm{P}\varphi(\mathrm{P})\mathrm{A}$ の周を一周し，$\mathrm{P}$，$\varphi(\mathrm{P})$，$\mathrm{A}$ の順に頂点を通るとき，三角形の内部は常に人の左側にある。

いま $S$ の上に相異なる二点 $\mathrm{A}$，$\mathrm{B}$ をとり，$\mathrm{A}$ を中心とする正の向きの $60^\circ$ 回転を $f$，$\mathrm{B}$ を中心とする正の向きの $60^\circ$ 回転を $g$ とする。これに対し，$f$ と $g$ の合成写像 $h = g \circ f$ が，$h(\mathrm{P}) = g(f(\mathrm{P}))$ によって定義される。

![A を中心とする正の向きの 60° 回転 f の図](figure.svg)

（図：点 $\mathrm{A}$ から点 $\mathrm{P}$ へ向かう矢印と，それを $\mathrm{A}$ のまわりに反時計回りに $60^\circ$ 回転した，$\mathrm{A}$ から点 $f(\mathrm{P})$ へ向かう矢印。$2$ つの矢印の間の角に $60^\circ$ と，$\mathrm{P}$ の側から $f(\mathrm{P})$ の側への向きが示されている。）

(1) このとき，点 $h(\mathrm{A})$ と $h(\mathrm{B})$ は，$\mathrm{A}$，$\mathrm{B}$ に対して，どのような位置にあるかを求め，図示せよ。

(2) $h$ はある点 $\mathrm{O}$ を中心とする正の向きの回転であることを示し，点 $\mathrm{O}$ および回転角を求めよ。

## 答え

(1) $h(\mathrm{A})$ は，三角形 $\mathrm{A}h(\mathrm{A})\mathrm{B}$ が正三角形で，$\mathrm{A}$，$h(\mathrm{A})$，$\mathrm{B}$ がこの順に正の向き（反時計回り）に並ぶような点である。すなわち，直線 $\mathrm{AB}$ に関して，$\mathrm{A}$ から $\mathrm{B}$ に向かって右側にある。$h(\mathrm{B})$ は $\mathrm{A}$ と一致する。

![点 h(A)，h(B) の位置の図](answer-1.svg)

(2) $h$ が回転であることは証明問題（[Solution.lean](Solution.lean) の `part2`）。点 $\mathrm{O}$ は (1) の正三角形 $\mathrm{A}h(\mathrm{A})\mathrm{B}$ の重心，回転角は $120^\circ$
