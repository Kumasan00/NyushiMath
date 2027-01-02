# 東北大学 2018年度入試 後期 理系 第6問

数列 $a_1, a_2, \ldots, a_n, \ldots$ を

$$
  a_n = 2^n\int_1^{\sqrt{e}} x(\log x)^n \, dx
$$

で定める。ただし $e$ は自然対数の底であり，無理数であることが知られている。

(1) 不等式 $\dfrac{1}{2(n + 1)} \leqq a_n \leqq \dfrac{e}{2(n + 1)}$ を示せ。

(2) 各 $n$ に対して $a_n = p_n e + q_n$ となるように有理数 $p_n$，$q_n$ をとる。$n \geqq 2$ のとき，$p_n$ を $p_{n-1}$ で，$q_n$ を $q_{n-1}$ でそれぞれ表せ。

(3) $\displaystyle\lim_{n \to \infty} \frac{(-1)^n p_n}{n!}$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $p_n = \dfrac{1}{2} - np_{n-1}$，$q_n = -nq_{n-1}$

(3) $\dfrac{1}{2e}$
