# 東北大学 2022年度入試 後期 理系 第6問

関数 $f(x) = \dfrac{\log x}{x^3}$ $(x > 0)$ を考える。$t > 1$ として，$1 \leqq x \leqq t$，$0 \leqq y \leqq f(x)$ で表される図形を $y$ 軸のまわりに $1$ 回転させてできる立体の体積を $V(t)$ とする。

(1) $f(x)$ の最大値を求めよ。

(2) $e < t < t + h$（$e$ は自然対数の底）のとき，不等式

$$
  \pi(2t + h)f(t + h) \leqq \frac{V(t + h) - V(t)}{h} \leqq \pi(2t + h)f(t)
$$

を示せ。

(3) 体積 $V(t)$ を求めよ。

## 答え

(1) $\dfrac{1}{3e}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $V(t) = 2\pi\left(1 - \dfrac{1 + \log t}{t}\right)$
