# 九州大学 2012年度入試 後期 理系 第1問

以下の問いに答えよ。

(1) $0 \leqq x \leqq \dfrac{\pi}{2}$ のとき，$\sin x - x \leqq 0$ が成り立つことを示せ。

(2) $0 \leqq x \leqq \dfrac{\pi}{2}$ のとき，$\sin x - x + ax^3 \geqq 0$ が成り立つような正の数 $a$ を $1$ つ定めよ。

(3) $0 < |x| \leqq \dfrac{\pi}{2}$ のとき，

$$
  \left|\frac{\sin x}{x} - 1\right| \leqq ax^2
$$

が成り立つことを示せ。ただし，$a$ は (2) で定めた値とする。

(4) 曲線 $y = \sin x$ と直線 $y = x$ および $x = \dfrac{\pi}{2}$ で囲まれた図形を $x$ 軸のまわりに $1$ 回転してできる回転体の体積を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $a = \dfrac{1}{6}$（$a \geqq \dfrac{1}{6}$ をみたす値ならどれでもよい）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $\dfrac{\pi^4}{24} - \dfrac{\pi^2}{4}$
