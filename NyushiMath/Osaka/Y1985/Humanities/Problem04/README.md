# 大阪大学 1985年度入試 文系 第4問

$xy$ 平面における原点 $\mathrm{O}$ を中心とする半径 $1$ の円周 $C$ は鏡になっているものとする。$C$ の内部に異なる $2$ 点 $\mathrm{P}_0(x_0, y_0)$，$\mathrm{P}_1(x_1, y_1)$ をとる。右図のように点 $\mathrm{P}_0$ を出て点 $\mathrm{P}_1$ を通り，$C$ 上の点 $\mathrm{A}_1$，$\mathrm{A}_2$，$\mathrm{A}_3$，$\ldots$ で反射をくり返しながら進む光を考える。ただし，この光は $C$ の内部では一定の速さで直進し，$C$ に当たったときは反射の法則によって入射角と反射角が等しいように反射するものとする。たとえば，図の点 $\mathrm{A}_1$ においては $\angle\mathrm{P}_0\mathrm{A}_1\mathrm{O} = \angle\mathrm{O}\mathrm{A}_1\mathrm{A}_2$ となる。このとき，次の問に答えよ。

![円周 C で反射をくり返しながら進む光](figure.svg)

（図：$\mathrm{P}_0$，$\mathrm{P}_1$ の位置は一例。原点 $\mathrm{O}$ を中心とする円周 $C$ の内部の点 $\mathrm{P}_0$ を出た光が，点 $\mathrm{P}_1$ を通って $C$ 上の点 $\mathrm{A}_1$ に当たり，反射して $C$ 上の点 $\mathrm{A}_2$ へ，さらに反射して $C$ 上の点 $\mathrm{A}_3$ へと，線分にそって進む。線分 $\mathrm{OA}_1$ が $\angle\mathrm{P}_0\mathrm{A}_1\mathrm{A}_2$ を $2$ 等分している。）

(1) 点 $\mathrm{P}_0$，$\mathrm{P}_1$ を結ぶ直線と原点 $\mathrm{O}$ との距離 $d$ を，点 $\mathrm{P}_0$，$\mathrm{P}_1$ の座標を用いて表せ。

(2) この光がある時間後にふたたび線分 $\mathrm{P}_0\mathrm{P}_1$ 上を点 $\mathrm{P}_0$ から点 $\mathrm{P}_1$ の向きに進んで行くための必要十分条件は，ある有理数 $q$ が存在して $d = \cos(q\pi)$ を満たすことであることを示せ。

## 答え

(1) $d = \dfrac{|x_0 y_1 - x_1 y_0|}{\sqrt{(x_1 - x_0)^2 + (y_1 - y_0)^2}}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
