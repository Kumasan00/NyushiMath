# 東京大学 2020年度入試 理科 第3問

$-1 \leqq t \leqq 1$ を満たす実数 $t$ に対して，

$$
  \begin{aligned}
    x(t) &= (1 + t)\sqrt{1 + t} \\
    y(t) &= 3(1 + t)\sqrt{1 - t}
  \end{aligned}
$$

とする。座標平面上の点 $\mathrm{P}(x(t), y(t))$ を考える。

(1) $-1 < t \leqq 1$ における $t$ の関数 $\dfrac{y(t)}{x(t)}$ は単調に減少することを示せ。

(2) 原点と $\mathrm{P}$ の距離を $f(t)$ とする。$-1 \leqq t \leqq 1$ における $t$ の関数 $f(t)$ の増減を調べ，最大値を求めよ。

(3) $t$ が $-1 \leqq t \leqq 1$ を動くときの $\mathrm{P}$ の軌跡を $C$ とし，$C$ と $x$ 軸で囲まれた領域を $D$ とする。原点を中心として $D$ を時計回りに $90^\circ$ 回転させるとき，$D$ が通過する領域の面積を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $f(t)$ は $-1 \leqq t \leqq \dfrac{1}{2}$ で増加し，$\dfrac{1}{2} \leqq t \leqq 1$ で減少する。$t = \dfrac{1}{2}$ のとき最大値 $\dfrac{3\sqrt{6}}{2}$

(3) $\dfrac{45}{8}\pi$
