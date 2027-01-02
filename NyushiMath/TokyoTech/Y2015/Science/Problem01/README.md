# 東京工業大学 2015年度入試 理系 第1問

数列 $\{a_n\}$ を

$$
  a_1 = 5, \quad a_{n+1} = \frac{4a_n - 9}{a_n - 2} \quad (n = 1, 2, 3, \ldots)
$$

で定める。また数列 $\{b_n\}$ を

$$
  b_n = \frac{a_1 + 2a_2 + \cdots + na_n}{1 + 2 + \cdots + n} \quad (n = 1, 2, 3, \ldots)
$$

と定める。

(1) 数列 $\{a_n\}$ の一般項を求めよ。

(2) すべての $n$ に対して，不等式 $b_n \leqq 3 + \dfrac{4}{n + 1}$ が成り立つことを示せ。

(3) 極限値 $\displaystyle\lim_{n \to \infty} b_n$ を求めよ。

## 答え

(1) $a_n = \dfrac{6n - 1}{2n - 1}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $3$
