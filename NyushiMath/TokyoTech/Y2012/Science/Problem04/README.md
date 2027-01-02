# 東京工業大学 2012年度入試 理系 第4問

$n$ を正の整数とする。数列 $\{a_k\}$ を

$$
  a_1 = \frac{1}{n(n + 1)}, \quad a_{k+1} = -\frac{1}{k + n + 1} + \frac{n}{k}\sum_{i=1}^{k} a_i \quad (k = 1, 2, 3, \ldots)
$$

によって定める。

(1) $a_2$ および $a_3$ を求めよ。

(2) 一般項 $a_k$ を求めよ。

(3) $b_n = \displaystyle\sum_{k=1}^{n} \sqrt{a_k}$ とおくとき，$\displaystyle\lim_{n \to \infty} b_n = \log 2$ を示せ。

## 答え

(1) $a_2 = \dfrac{1}{(n + 1)(n + 2)}$，$a_3 = \dfrac{1}{(n + 2)(n + 3)}$

(2) $a_k = \dfrac{1}{(n + k - 1)(n + k)}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
