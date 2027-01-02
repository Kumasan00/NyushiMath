# 大阪大学 1994年度入試 後期 理学部 第1問

$p$ を与えられた自然数とし，数列 $\{a_n\}$ を以下のように定める。

(イ) $a_1 = \dfrac{1}{p(p + 1)} - \dfrac{1}{2}$

(ロ) $a_n$ が有理数のとき，$a_{n+1} = \dfrac{\sqrt{2}}{2}a_n$

(ハ) $a_n$ が無理数のとき，$a_{n+1} = \sqrt{2}\, a_n + \dfrac{16}{n(n + 2)(n + 4)}$

次の問いに答えよ。ただし，$\sqrt{2}$ が無理数であることは証明なしで用いてよい。

(1) $b_m = a_{2m-1}$ とするとき，$m = 1, 2, \ldots, p$ に対し

$$
  b_m = \frac{1}{p(p + 1)} - \frac{1}{m(m + 1)}
$$

であることを示せ。

(2) $\displaystyle\sum_{n=1}^{\infty} a_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\displaystyle\sum_{n=1}^{\infty} a_n = -\frac{(2 + \sqrt{2})(p - 1)}{2(p + 1)}$
