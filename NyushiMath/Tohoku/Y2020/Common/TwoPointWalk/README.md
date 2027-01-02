# 2点を移動する点の確率（東北大学 2020年度入試 後期 理系・文系 第4問）

数直線上に異なる $2$ 点 $\mathrm{A}$，$\mathrm{B}$ がある。点 $\mathrm{M}$ は $\mathrm{A}$ からスタートするものとして，以下の規則に従って試行を行う。

- $\mathrm{M}$ が $\mathrm{A}$ にいるとき，さいころをふって出た目の数が偶数なら $\mathrm{A}$ にとどまり，そうでなければ $\mathrm{B}$ に移る。
- $\mathrm{M}$ が $\mathrm{B}$ にいるとき，さいころをふって出た目の数が $1$ または $2$ であるなら $\mathrm{B}$ にとどまり，そうでなければ $\mathrm{A}$ に移る。

$n$ は $1$ 以上の整数とし，$n$ 回目の試行の後で $\mathrm{M}$ が $\mathrm{A}$ にいる確率を $p_n$ とし，$n$ 回目の試行の後で $\mathrm{M}$ が $\mathrm{B}$ にいる確率を $q_n$ とする。

(1) $p_{n+1}$ を $p_n$，$q_n$ を用いて表せ。また，$q_{n+1}$ を $p_n$，$q_n$ を用いて表せ。

(2) $p_n$，$q_n$ を求めよ。

- [後期 理系 第4問](../../LateScience/Problem04/README.md)
- [後期 文系 第4問](../../LateHumanities/Problem04/README.md)

## 答え

(1) $p_{n+1} = \dfrac{1}{2}p_n + \dfrac{2}{3}q_n$，$q_{n+1} = \dfrac{1}{2}p_n + \dfrac{1}{3}q_n$

(2) $p_n = \dfrac{4}{7} + \dfrac{3}{7}\left(-\dfrac{1}{6}\right)^n$，$q_n = \dfrac{3}{7} - \dfrac{3}{7}\left(-\dfrac{1}{6}\right)^n$
