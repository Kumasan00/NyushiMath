# 名古屋大学 2018年度入試 理系 第1問

自然数 $n$ に対し，定積分 $\displaystyle I_n = \int_0^1 \frac{x^n}{x^2 + 1} \, dx$ を考える。このとき，次の問に答えよ。

(1) $I_n + I_{n+2} = \dfrac{1}{n + 1}$ を示せ。

(2) $0 \leqq I_{n+1} \leqq I_n \leqq \dfrac{1}{n + 1}$ を示せ。

(3) $\displaystyle\lim_{n \to \infty} nI_n$ を求めよ。

(4) $\displaystyle S_n = \sum_{k=1}^{n} \frac{(-1)^{k-1}}{2k}$ とする。このとき (1)，(2) を用いて $\displaystyle\lim_{n \to \infty} S_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{1}{2}$

(4) $\dfrac{1}{2}\log 2$
