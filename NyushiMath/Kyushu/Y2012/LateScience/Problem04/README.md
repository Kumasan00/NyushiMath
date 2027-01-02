# 九州大学 2012年度入試 後期 理系 第4問

数列 $\{a_n\}$ を次式で定義する。

$$
  a_n = \int_c^1 nx^{n-1}\left(\log\left(\frac{1}{x}\right)\right)^n \, dx \quad (n = 1, 2, 3, \ldots)
$$

ただし，$c$ は $0 < c < 1$ を満たす定数とする。このとき，以下の問いに答えよ。

(1) 数列 $\{a_n\}$ の初項 $a_1$ および第 $2$ 項 $a_2$ を求めよ。

(2) $0 < x \leqq 1$ のとき，$0 \leqq x\log\left(\dfrac{1}{x}\right) < \dfrac{1}{2}$ が成り立つことを示せ。

(3) $a_n < \dfrac{n}{2^n}\log\left(\dfrac{1}{c}\right)$ $(n = 1, 2, 3, \ldots)$ が成り立つことを示せ。

(4) $\displaystyle\lim_{n \to \infty} a_n = 0$ を示せ。

## 答え

(1) $a_1 = c\log c - c + 1$，$a_2 = -c^2(\log c)^2 + c^2\log c - \dfrac{1}{2}c^2 + \dfrac{1}{2}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) 証明問題（[Solution.lean](Solution.lean) の `part4`）
