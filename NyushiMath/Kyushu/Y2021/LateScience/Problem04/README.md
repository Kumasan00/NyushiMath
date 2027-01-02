# 九州大学 2021年度入試 後期 理系 第4問

正四面体 $\mathrm{ABCD}$ の頂点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ 上の動点 $\mathrm{P}$ が，時刻 $0$ には頂点 $\mathrm{B}$ にいるとする。$0$ 以上の整数 $n$ に対して，時刻 $n + 1$ の $\mathrm{P}$ の位置が，時刻 $n$ の $\mathrm{P}$ の位置から以下のルールに従って決まるとする。

- 時刻 $n$ に $\mathrm{P}$ が頂点 $\mathrm{A}$ にいる場合

  時刻 $n + 1$ に $\mathrm{P}$ はそれぞれ確率 $\dfrac{1}{2}$，$\dfrac{1}{6}$，$\dfrac{1}{6}$，$\dfrac{1}{6}$ で頂点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ にいる。

- 時刻 $n$ に $\mathrm{P}$ が頂点 $\mathrm{B}$ にいる場合

  時刻 $n + 1$ に $\mathrm{P}$ はそれぞれ確率 $\dfrac{1}{3}$，$\dfrac{1}{3}$，$\dfrac{1}{3}$ で頂点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ にいる。

- 時刻 $n$ に $\mathrm{P}$ が頂点 $\mathrm{C}$ にいる場合

  時刻 $n + 1$ に $\mathrm{P}$ はそれぞれ確率 $\dfrac{1}{3}$，$\dfrac{1}{3}$，$\dfrac{1}{3}$ で頂点 $\mathrm{A}$，$\mathrm{C}$，$\mathrm{D}$ にいる。

- 時刻 $n$ に $\mathrm{P}$ が頂点 $\mathrm{D}$ にいる場合

  時刻 $n + 1$ に $\mathrm{P}$ はそれぞれ確率 $\dfrac{1}{3}$，$\dfrac{1}{3}$，$\dfrac{1}{3}$ で頂点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{D}$ にいる。

$0$ 以上の整数 $n$ に対して，時刻 $n$ に $\mathrm{P}$ が頂点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ にいる確率をそれぞれ $a_n$，$b_n$，$c_n$，$d_n$ とする。以下の問いに答えよ。

(1) $a_n$ を求めよ。

(2) $n$ が $3$ の倍数のときの $b_n - c_n$ と $c_n - d_n$ を求めよ。

(3) $n$ が $3$ の倍数のときの $b_n$，$c_n$，$d_n$ を求めよ。

## 答え

(1) $a_n = \dfrac{2}{5}\left\{1 - \left(\dfrac{1}{6}\right)^n\right\}$

(2) $b_n - c_n = \left(-\dfrac{1}{3}\right)^n$，$c_n - d_n = 0$

(3) $b_n = \dfrac{1}{5} + \dfrac{2}{15}\left(\dfrac{1}{6}\right)^n + \dfrac{2}{3}\left(-\dfrac{1}{3}\right)^n$，$c_n = d_n = \dfrac{1}{5} + \dfrac{2}{15}\left(\dfrac{1}{6}\right)^n - \dfrac{1}{3}\left(-\dfrac{1}{3}\right)^n$
