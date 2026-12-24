# 電気通信大学 2025年度入試 後期 情報理工学域 第3問

次の条件をみたす四面体 $\mathrm{ABCD}$ を考える。辺 $\mathrm{AD}$，$\mathrm{BC}$ 上にそれぞれ点 $\mathrm{E}$，$\mathrm{F}$ があって，線分 $\mathrm{EF}$ は辺 $\mathrm{AD}$，$\mathrm{BC}$ の両方と垂直である。

![四面体と辺 AD，BC の共通垂線](figure.svg)

（図：四面体 $\mathrm{ABCD}$ の向かい合う辺 $\mathrm{AD}$，$\mathrm{BC}$ 上にそれぞれ点 $\mathrm{E}$，$\mathrm{F}$ があり，$\mathrm{EF}$ は両辺と直角をなす。）

$\overrightarrow{\mathrm{AD}}=\vec{a}$，$\overrightarrow{\mathrm{BC}}=\vec{b}$，$\overrightarrow{\mathrm{EF}}=\vec{c}$ とおく。以下の問いに答えよ。

(i) 辺 $\mathrm{AD}$，$\mathrm{BC}$ 上にそれぞれ点 $\mathrm{P}$，$\mathrm{Q}$ をとり，$\overrightarrow{\mathrm{EP}}=r\vec{a}$，$\overrightarrow{\mathrm{FQ}}=s\vec{b}$（$r$，$s$ は実数）とする。$\overrightarrow{\mathrm{PQ}}$ を $\vec{a}$，$\vec{b}$，$\vec{c}$，$r$，$s$ を用いて表せ。さらに，線分 $\mathrm{PQ}$ の長さが最小となるのは $\mathrm{P}$，$\mathrm{Q}$ がそれぞれ $\mathrm{E}$，$\mathrm{F}$ に一致するときであることを示せ。

以下では $|\vec{a}|=|\vec{c}|=5$，$|\vec{b}|=6$，$|\vec{a}-\vec{b}|=7$ であるとする。

(ii) 内積 $\vec{a}\cdot\vec{b}$ を求めよ。

(iii) $0<t<1$ のとき，辺 $\mathrm{AB}$ を $t:1-t$ に内分する点を $\mathrm{R}$ とし，辺 $\mathrm{BD}$，$\mathrm{AC}$ 上にそれぞれ点 $\mathrm{S}$，$\mathrm{T}$ を $\mathrm{RS}\parallel\mathrm{AD}$，$\mathrm{RT}\parallel\mathrm{BC}$ となるようにとる。四面体 $\mathrm{ABCD}$ を $3$ 点 $\mathrm{R}$，$\mathrm{S}$，$\mathrm{T}$ を通る平面で切った切り口は平行四辺形となる。その平行四辺形の面積 $u(t)$ を求めよ。

(iv) (iii) の切り口と線分 $\mathrm{EF}$ の交点を $\mathrm{G}$ とする。必要なら三角形 $\mathrm{AEF}$ に注目して，線分 $\mathrm{EG}$ の長さ $\ell(t)$ を求めよ。

(v) 四面体 $\mathrm{ABCD}$ の体積を求めよ。

## 答え

(i) $\overrightarrow{\mathrm{PQ}}=-r\vec{a}+s\vec{b}+\vec{c}$。後半は証明問題（[Solution.lean](Solution.lean) の `part1`）。

(ii) $6$。

(iii) $u(t)=12\sqrt{6}\,t(1-t)$。

(iv) $\ell(t)=5t$。

(v) $10\sqrt{6}$。
