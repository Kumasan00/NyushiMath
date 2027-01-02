# 九州大学 2022年度入試 後期 理系 第3問

数列 $\{a_n\}$ を

$$
  a_n = \frac{1}{2^n}\tan\left(\frac{\pi}{2^{n+3}}\right) \quad (n = 1, 2, 3, \ldots)
$$

と定義する。以下の問いに答えよ。

(1) $0 < x < \dfrac{\pi}{4}$ を満たす実数 $x$ に対して，等式 $\dfrac{1}{\tan x} - \tan x = \dfrac{2}{\tan(2x)}$ を証明せよ。

(2) $\tan\left(\dfrac{\pi}{8}\right)$ の値を求めよ。

(3) 無限級数 $\displaystyle\sum_{n=1}^{\infty} a_n$ の収束，発散について調べ，収束する場合はその和を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\sqrt{2} - 1$

(3) 収束し，その和は $\dfrac{8}{\pi} - 1 - \sqrt{2}$
