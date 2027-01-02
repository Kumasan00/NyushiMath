# 九州大学 2004年度入試 後期 理系 第2問

連立不等式 $0 \leqq x \leqq 6$，$0 \leqq y \leqq 4$ の表す領域を $D$ とし，連立不等式 $0 \leqq x \leqq 6$，$4 < y \leqq 7$ の表す領域を $E$ とする。$0 \leqq t \leqq 6$ として，点 $\mathrm{P}$ が $\mathrm{O}(0, 0)$，$\mathrm{A}(t, 4)$，$\mathrm{B}(6, 7)$ を結ぶ折れ線 $\mathrm{OAB}$ 上を $\mathrm{O}$ から $\mathrm{B}$ まで移動している。ただし，領域 $D$ 内では一定の速さ $u$ で動き，領域 $E$ 内では一定の速さ $v$ で動くものとする $(u > 0, v > 0)$。また，直線 $\mathrm{OA}$ と直線 $x = 0$ がなす角を $\alpha$，直線 $\mathrm{AB}$ と直線 $x = 6$ がなす角を $\beta$ とする $\left(0 \leqq \alpha \leqq \dfrac{\pi}{2}, 0 \leqq \beta \leqq \dfrac{\pi}{2}\right)$。このとき，次の問いに答えよ。

(1) 点 $\mathrm{P}$ が $\mathrm{O}$ から $\mathrm{B}$ まで移動するのに要する時間を $f(t)$ とする。$f(t)$ を $t$ の式で表せ。さらに，$f(t)$ が区間 $0 < t < 6$ において最小値をもつことを証明せよ。

(2) 点 $\mathrm{A}$ が所要時間を最小にする位置にあるとき

$$
  \frac{\sin\alpha}{u} = \frac{\sin\beta}{v}
$$

が成り立つことを示せ。

(3) 点 $\mathrm{A}$ が所要時間を最小にする位置にあり，かつ $\beta = 2\alpha$ が成立するとき，$\dfrac{u}{v}$ の値を求めよ。

## 答え

(1) $f(t) = \dfrac{\sqrt{t^2 + 16}}{u} + \dfrac{\sqrt{(6 - t)^2 + 9}}{v}$。最小値をもつことは証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{\sqrt{5}}{4}$
