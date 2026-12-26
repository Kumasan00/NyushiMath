# 東京大学 2006年度入試 理科 第5問

$a_1 = \dfrac{1}{2}$ とし，数列 $\{a_n\}$ を漸化式

$$
  a_{n+1} = \frac{a_n}{(1 + a_n)^2} \quad (n = 1, 2, 3, \ldots)
$$

によって定める。このとき，以下の問いに答えよ。

(1) 各 $n = 1, 2, 3, \ldots$ に対し $b_n = \dfrac{1}{a_n}$ とおく。

$n > 1$ のとき，$b_n > 2n$ となることを示せ。

(2) $\displaystyle\lim_{n \to \infty} \dfrac{1}{n}(a_1 + a_2 + \cdots + a_n)$ を求めよ。

(3) $\displaystyle\lim_{n \to \infty} na_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $0$

(3) $\dfrac{1}{2}$
