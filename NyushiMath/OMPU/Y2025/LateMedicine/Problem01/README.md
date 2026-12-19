# 大阪医科薬科大学 2025年度入試 後期 医学部 第1問

関数 $f(x)$ を $f(x)=\dfrac{1}{2}\left(x+\dfrac{9}{x}\right)$ と定め，$y=f(x)$ のグラフを曲線 $C$ とする。次の問いに答えよ。

(1) 関数 $f(x)$ の増減，極値，グラフの漸近線を調べ，曲線 $C$ の概形をかけ。

(2) 曲線 $C$ 上の点 $\mathrm{A}_1,\mathrm{A}_2,\ldots,\mathrm{A}_n,\ldots$ および直線 $y=\dfrac{1}{2}x$ 上の点 $\mathrm{B}_1,\mathrm{B}_2,\ldots,\mathrm{B}_n,\ldots$ を次のように定める。$\mathrm{A}_1(1,f(1))$ とする。$n=1,2,3,\ldots$ に対して，点 $\mathrm{A}_n$ を通り $y$ 軸に平行な直線と直線 $y=\dfrac{1}{2}x$ との交点を $\mathrm{B}_n$，点 $\mathrm{B}_n$ から曲線 $C$ に接線を引いて接点を $\mathrm{A}_{n+1}$ とする。

(i) $\mathrm{A}_n(a_n,f(a_n))$（$n=1,2,3,\ldots$）とするとき，$a_{n+1}$ を $a_n$ で表せ。また，数列 $\{a_n\}$ の一般項を求めよ。

(ii) $b_n=(\log_2 a_{2n})\cdot(\log_2 a_{2n+2})$ とするとき，無限級数 $\displaystyle\sum_{n=1}^{\infty}\dfrac{1}{b_n}$ の和を求めよ。

## 答え

(1) $(-\infty,-3)$ と $(3,\infty)$ で増加し，$(-3,0)$ と $(0,3)$ で減少する。$x=-3$ で極大値 $-3$，$x=3$ で極小値 $3$ をとる。漸近線は $x=0$ と $y=\dfrac{x}{2}$ であり，$x\to 0+$ で $+\infty$，$x\to 0-$ で $-\infty$ に発散する。曲線は原点に関して対称である。

![曲線 C の概形](answer-1.svg)

(2) (i) $a_{n+1}=\dfrac{a_n}{2}$，$a_n=2^{1-n}$。 (ii) $\dfrac{1}{2}$。
