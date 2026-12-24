# 横浜国立大学 2026年度入試 後期 文系 第2問

下の図のように，$6$ 頂点 $\mathrm{O}$，$\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$，$\mathrm{E}$ からなり，各辺の長さが $1$ の正八面体がある。点 $\mathrm{P}$ は辺 $\mathrm{BC}$ を $p:(1-p)$ に内分し，点 $\mathrm{Q}$ は辺 $\mathrm{AD}$ を $1:2$ に内分する。ただし，$0<p<1$ とする。点 $\mathrm{O}$，$\mathrm{P}$，$\mathrm{Q}$ を通る平面を $\alpha$ とする。$\overrightarrow{\mathrm{OA}}=\vec{a}$，$\overrightarrow{\mathrm{OB}}=\vec{b}$，$\overrightarrow{\mathrm{OC}}=\vec{c}$ とおく。

![正八面体の頂点配置](figure.svg)

（図：$\mathrm{ABCD}$ はこの順に並ぶ正方形で，$\mathrm{O}$ と $\mathrm{E}$ はそれぞれ $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ のすべてと辺で結ばれている。）

次の問いに答えよ。ただし，正八面体において $\mathrm{OA}$ と $\mathrm{CE}$ など，向かい合う $2$ 辺が平行であることは，必要ならば証明せずに用いてよい。

(1) $\overrightarrow{\mathrm{OD}}$ を，$\vec{a}$，$\vec{b}$，$\vec{c}$ を用いて表せ。

(2) $u$，$v$，$w$ を実数とし，$\overrightarrow{\mathrm{OE}}$ を $u\vec{a}+v\vec{b}+w\vec{c}$ と表すとき，$u$，$v$，$w$ の値を求めよ。

(3) 平面 $\alpha$ が $\mathrm{E}$ を通るときの $p$ の値を求めよ。

以降，$p$ は (3) で求めた値より小さいとする。平面 $\alpha$ と辺 $\mathrm{AE}$，$\mathrm{BE}$ との交点をそれぞれ $\mathrm{R}$，$\mathrm{S}$ とおく。

(4) $\overrightarrow{\mathrm{OS}}$，$\overrightarrow{\mathrm{OR}}$ を，$p$ と $\vec{a}$，$\vec{b}$，$\vec{c}$ を用いて表せ。

(5) $|\overrightarrow{\mathrm{ES}}|-|\overrightarrow{\mathrm{ER}}|$ を，$p$ を用いて表せ。また，$p$ が (3) で求めた値より小さい正の実数を動くとき，$|\overrightarrow{\mathrm{ES}}|-|\overrightarrow{\mathrm{ER}}|$ の最小値を求め，そのときの $p$ の値を求めよ。

(2) は後期 理系 第3問 (1) と共通。

- [後期 理系 第3問の問題文](../../LateScience/Problem03/README.md)
- [共通の Solution.lean](../../Common/OctahedronVectors/Solution.lean)

## 答え

(1) $\overrightarrow{\mathrm{OD}}=\vec{a}-\vec{b}+\vec{c}$。

(2) $(u,v,w)=(1,0,1)$。

(3) $p=\dfrac{2}{3}$。

(4) $\overrightarrow{\mathrm{OS}}=\dfrac{3p}{2}\vec{a}+\left(1-\dfrac{3p}{2}\right)\vec{b}+\dfrac{3p}{2}\vec{c}$，$\overrightarrow{\mathrm{OR}}=\vec{a}+\dfrac{1}{3(1-p)}\vec{c}$。

(5) $\dfrac{1}{3(1-p)}-\dfrac{3p}{2}$。$p=1-\dfrac{\sqrt{2}}{3}$ のとき最小値 $\sqrt{2}-\dfrac{3}{2}$。
