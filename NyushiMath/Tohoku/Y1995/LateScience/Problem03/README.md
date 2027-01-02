# 東北大学 1995年度入試 後期 理系 第3問

図のような $4$ 個の点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ を結んだ図形を考える。動点 $\mathrm{P}$ は点 $\mathrm{A}$ を出発点として $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ 上を移動する。$\mathrm{P}$ が $\mathrm{A}$ または $\mathrm{C}$ にいるときは，残りの $3$ 点にそれぞれ $\dfrac{1}{3}$ の確率で移動し，$\mathrm{P}$ が $\mathrm{B}$ または $\mathrm{D}$ にいるときは，$\mathrm{A}$，$\mathrm{C}$ にそれぞれ $\dfrac{1}{2}$ の確率で移動する。$n$ 回の移動後 $\mathrm{P}$ が $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ にいる確率をそれぞれ $a_n$，$b_n$，$c_n$，$d_n$ とする。

![4 点 A，B，C，D を結んだ図形](figure.svg)

（図：四角形 $\mathrm{ABCD}$ の $4$ 辺 $\mathrm{AB}$，$\mathrm{BC}$，$\mathrm{CD}$，$\mathrm{DA}$ と対角線 $\mathrm{AC}$ が線分で結ばれている。$\mathrm{A}$ は上，$\mathrm{B}$ は左，$\mathrm{C}$ は下，$\mathrm{D}$ は右にあり，$\mathrm{B}$ と $\mathrm{D}$ は結ばれていない。）

(i) $a_{n+1}$，$c_{n+1}$ を $a_n$，$b_n$，$c_n$，$d_n$ を用いて表せ。

(ii) 数列 $\{a_n + c_n\}$，$\{a_n - c_n\}$ のそれぞれの漸化式を導け。

(iii) $a_n$，$c_n$ を求めよ。

## 答え

(i) $a_{n+1} = \dfrac{1}{2}b_n + \dfrac{1}{3}c_n + \dfrac{1}{2}d_n$，$c_{n+1} = \dfrac{1}{3}a_n + \dfrac{1}{2}b_n + \dfrac{1}{2}d_n$

(ii) $a_{n+1} + c_{n+1} = -\dfrac{2}{3}(a_n + c_n) + 1$，$a_{n+1} - c_{n+1} = -\dfrac{1}{3}(a_n - c_n)$

(iii) $a_n = \dfrac{3}{10} + \dfrac{1}{5}\left(-\dfrac{2}{3}\right)^n + \dfrac{1}{2}\left(-\dfrac{1}{3}\right)^n$，$c_n = \dfrac{3}{10} + \dfrac{1}{5}\left(-\dfrac{2}{3}\right)^n - \dfrac{1}{2}\left(-\dfrac{1}{3}\right)^n$
