# 九州大学 2004年度入試 理系 第1問

$n = 0, 1, 2, \ldots$ に対して

$$
  I_n = \frac{(-1)^n}{n!} \int_0^2 x^n e^x \, dx
$$

とおく。ただし，$0! = 1$ とする。

(1) $I_0$ の値を求め，$n = 1, 2, \ldots$ のとき $I_n$ と $I_{n-1}$ の関係式を求めよ。また，これらを用いて $I_3$ の値を求めよ。

(2) $0 \leqq x \leqq 2$ に対して $e^x \leqq e^2$ であることを利用して，次の不等式を示せ。

$$
  \frac{1}{n!} \int_0^2 x^n e^x \, dx \leqq 2e^2 \left(\frac{2}{3}\right)^{n-1} \quad (n = 1, 2, \ldots)
$$

(3) 極限 $\displaystyle\lim_{n \to \infty} \sum_{k=0}^{n} \frac{(-1)^k 2^k}{k!}$ を求めよ。

## 答え

(1) $I_0 = e^2 - 1$，$I_n = I_{n-1} + \dfrac{(-2)^n}{n!}e^2$，$I_3 = -\dfrac{e^2}{3} - 1$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{1}{e^2}$
