# 東京工業大学 2006年度入試 理系 第1問

以下の問に答えよ。

(1) 自然数 $n$ に対し $I(n) = \displaystyle\int_0^{n\pi/2} |\sin x| \, dx$ を求めよ。

(2) 次の不等式を示せ。

$$
  0 \leqq \int_0^{s\pi/2} \cos x \, dx - s \leqq \left(\frac{\pi}{2} - 1\right)s \quad (0 \leqq s \leqq 1)
$$

(3) $a$ を正の数とし，$a$ を超えない最大の整数を $[a]$ で表す。$[a]$ が奇数のとき次の不等式が成り立つことを示せ。

$$
  0 \leqq \int_0^{\pi/2} |\sin at| \, dt - 1 \leqq \left(\frac{\pi}{2} - 1\right)\left(1 - \frac{[a]}{a}\right)
$$

## 答え

(1) $I(n) = n$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
