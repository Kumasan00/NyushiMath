# 東北大学 2021年度入試 後期 理系 第5問

以下の問いに答えよ。必要ならば $\displaystyle\lim_{n \to \infty} \frac{\log n}{n} = 0$ を用いてよい。

(1) $2$ 以上の整数 $n$ に対して不等式 $\dfrac{1}{2} + \dfrac{1}{3} + \cdots + \dfrac{1}{n} < \log n$ を示せ。

(2) 正の整数 $n$ に対し

$$
  a_n = \frac{1 + 2 + \cdots + n}{n^2}
$$

により数列 $\{a_n\}$ を定める。このとき，等式

$$
  \lim_{n \to \infty} \frac{a_1 + a_2 + \cdots + a_n}{n} = \frac{1}{2}
$$

を示せ。

(3) さらに正の整数 $n$ に対し

$$
  b_n = \frac{na_1 + (n - 1)a_2 + \cdots + 2a_{n-1} + a_n}{n^2}
$$

により数列 $\{b_n\}$ を定めるとき，極限値 $\displaystyle\lim_{n \to \infty} b_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{1}{4}$
