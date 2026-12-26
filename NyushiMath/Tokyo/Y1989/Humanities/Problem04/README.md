# 東京大学 1989年度入試 文科 第4問

半径 $r$ の円 $\mathrm{O}$ のまわりに一辺の長さ $a$ の正三角形 $\mathrm{ABC}$ を円 $\mathrm{O}$ と同一平面内で次の二条件を満たしながら可能な限り移動させる。

(i) $\triangle \mathrm{ABC}$ は円 $\mathrm{O}$ の内部と共有点を持たず，円 $\mathrm{O}$ の周とただ一点を共有する。

(ii) ベクトル $\overrightarrow{\mathrm{AB}}$，$\overrightarrow{\mathrm{BC}}$，$\overrightarrow{\mathrm{CA}}$ はそれぞれ一定に保たれる。

このとき，$\triangle \mathrm{ABC}$ の通過し得る範囲を図示して，その面積 $S$ を求めよ。さらに，$\triangle \mathrm{ABC}$ の面積を $T$ とするとき，$r \to 0$ としたときの極限値 $\displaystyle\lim_{r \to 0} \dfrac{S}{T}$ を求めよ。

## 答え

円 $\mathrm{O}$ の中心を $\mathrm{O}$ とし，$\overrightarrow{\mathrm{OP}}$ が $\pm\overrightarrow{\mathrm{AB}}$，$\pm\overrightarrow{\mathrm{BC}}$，$\pm\overrightarrow{\mathrm{CA}}$ のいずれかに等しい $6$ 点 $\mathrm{P}$ を頂点とする，一辺の長さ $a$ の正六角形を $K$ とする。$\triangle \mathrm{ABC}$ の通過し得る範囲は，$K$ の周および内部の点からの距離が $r$ 以下の点全体から，円 $\mathrm{O}$ の内部を除いた部分である。境界はすべて含む。

- 外側の境界は，$K$ の各辺を外側へ $r$ だけ平行移動した長さ $a$ の線分 $6$ 本と，それらをつなぐ，$K$ の各頂点を中心とする半径 $r$，中心角 $60^\circ$ の円弧 $6$ つからなる。
- 内側の境界は，円 $\mathrm{O}$ の周である。

図は辺 $\mathrm{BC}$ が水平な場合で，内側の破線の六角形が $K$ である。

![三角形 ABC の通過し得る範囲の図](answer.svg)

面積は $S = \dfrac{3\sqrt{3}}{2}a^2 + 6ar$，極限値は $\displaystyle\lim_{r \to 0} \dfrac{S}{T} = 6$
