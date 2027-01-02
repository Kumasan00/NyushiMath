# 名古屋大学 1994年度入試 後期 工学部 第4問

頂点 $\mathrm{a}$，$\mathrm{b}$，$\mathrm{c}$，$\mathrm{d}$ の正四面体がある。次の各問に答えよ。

(1) $\mathrm{Q}$ は，ある頂点から他の頂点に移動し，どの観測時刻においてもこれらの頂点のいずれかに存在している。$\mathrm{Q}$ が頂点 $\mathrm{d}$ に存在する確率が $\dfrac{1}{4}$ という仮説をたてた。この仮説の正しさを調べるために，$\mathrm{Q}$ の位置を異なる時刻で $10$ 回観測したところ，そのうち $6$ 回頂点 $\mathrm{d}$ に存在した。この仮説の正しさを有意水準 $5$％で検定せよ。

(2) $\mathrm{R}$ は，頂点 $\mathrm{a}$ から出発し，$1$ 分毎に他の頂点へ等しい確率で進むものとする。$n$ 分後に $\mathrm{R}$ が頂点 $\mathrm{a}$，$\mathrm{b}$，$\mathrm{c}$，$\mathrm{d}$ に達する確率をそれぞれ $P_{\mathrm{a}}(n)$，$P_{\mathrm{b}}(n)$，$P_{\mathrm{c}}(n)$，$P_{\mathrm{d}}(n)$ とする。

(ア) $P_{\mathrm{a}}(5)$ を求めよ。

(イ) 任意の $n$ に対して，$P_{\mathrm{b}}(n) = P_{\mathrm{c}}(n)$ であることを証明せよ。

(ウ) $P_{\mathrm{d}}(n)$ を求めよ。

## 答え

(1) 仮説は棄却される（$\mathrm{Q}$ が頂点 $\mathrm{d}$ に存在する確率は $\dfrac{1}{4}$ ではないといえる）。仮説のもとで $10$ 回中 $6$ 回以上 $\mathrm{d}$ に存在する確率は約 $0.020$ で，両側検定の片側 $0.025$ より小さい。

(2)

(ア) $P_{\mathrm{a}}(5) = \dfrac{20}{81}$

(イ) 証明問題（[Solution.lean](Solution.lean) の `part2_2`）

(ウ) $P_{\mathrm{d}}(n) = \dfrac{1}{4}\left\{1 - \left(-\dfrac{1}{3}\right)^n\right\}$
