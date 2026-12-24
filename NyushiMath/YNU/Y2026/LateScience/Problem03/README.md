# 横浜国立大学 2026年度入試 後期 理系 第3問

下の図のように，点 $\mathrm{O}$，$\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$，$\mathrm{E}$ を頂点とする，各辺の長さが $1$ の正八面体がある。

![正八面体の頂点配置](figure.svg)

（図：$\mathrm{ABCD}$ はこの順に並ぶ正方形で，$\mathrm{O}$ と $\mathrm{E}$ はそれぞれ $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ のすべてと辺で結ばれている。）

辺 $\mathrm{BC}$ 上に点 $\mathrm{P}$，辺 $\mathrm{OA}$ 上に点 $\mathrm{Q}$ があり，次の条件 (i)，(ii) をみたす。

(i) 点 $\mathrm{P}$ は辺 $\mathrm{BC}$ を $p:(1-p)$ に内分する。ただし，$0<p<1$ とする。

(ii) 点 $\mathrm{Q}$ は辺 $\mathrm{OA}$ を $1:1$ に内分する。

さらに，点 $\mathrm{M}$ を線分 $\mathrm{PQ}$ の中点とする。$\overrightarrow{\mathrm{OA}}$，$\overrightarrow{\mathrm{OB}}$，$\overrightarrow{\mathrm{OC}}$ をそれぞれ $\vec{a}$，$\vec{b}$，$\vec{c}$ とおく。ただし，正八面体において，$\mathrm{OA}$ と $\mathrm{CE}$ など向かい合う $2$ 辺が平行であることは，証明せずに用いてよい。次の問いに答えよ。

(1) $\overrightarrow{\mathrm{OE}}$ を $\alpha\vec{a}+\beta\vec{b}+\gamma\vec{c}$（$\alpha$，$\beta$，$\gamma$ は実数）と表すとき，$\alpha$，$\beta$，$\gamma$ の値を求めよ。

(2) $\overrightarrow{\mathrm{OM}}$ を，$\vec{a}$，$\vec{b}$，$\vec{c}$ と $p$ を用いて表せ。

以下では，点 $\mathrm{O}$ と点 $\mathrm{M}$ を結ぶ直線が三角形 $\mathrm{ABE}$ の周または内部と共有点をもつとし，その共有点を $\mathrm{H}$ とする。

(3) $\overrightarrow{\mathrm{OH}}$ を，$\vec{a}$，$\vec{b}$，$\vec{c}$ と $p$ を用いて表せ。また，$p$ のとりうる値の範囲を求めよ。

(4) $p$ が (3) で求めた範囲を動くとき，点 $\mathrm{H}$ が描く図形を三角形 $\mathrm{ABE}$ 上に図示せよ。また，線分 $\mathrm{BH}$ の長さの最小値を求めよ。

(1) は後期 文系 第2問 (2) と共通。

- [後期 文系 第2問の問題文](../../LateHumanities/Problem02/README.md)
- [共通の Solution.lean](../../Common/OctahedronVectors/Solution.lean)

## 答え

(1) $(\alpha,\beta,\gamma)=(1,0,1)$。

(2) $\overrightarrow{\mathrm{OM}}=\dfrac{1}{4}\vec{a}+\dfrac{1-p}{2}\vec{b}+\dfrac{p}{2}\vec{c}$。

(3) $\overrightarrow{\mathrm{OH}}=\dfrac{\vec{a}+2(1-p)\vec{b}+2p\vec{c}}{3-2p}$，$0<p\leqq\dfrac{1}{2}$。

(4) 辺 $\mathrm{BA}$ を $1:2$ に内分する点と辺 $\mathrm{BE}$ の中点を結ぶ線分から，辺 $\mathrm{BA}$ 上の端点を除いたもの。線分 $\mathrm{BH}$ の長さの最小値は $\dfrac{\sqrt{21}}{14}$。

![点 H が描く図形](answer-4.svg)
