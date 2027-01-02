# 九州大学 1991年度入試 理系 第4問

数列 $\{a_n\}$ を $a_1 = 2$，$a_{n+1} = \dfrac{1}{2}\left(a_n + \dfrac{1}{a_n}\right)$，$n \geqq 1$ で定めるとき，次の問に答えよ。

(1) すべての $n$ に対して $a_n > 1$ および $a_{n+1} < a_n$ が成り立つことを示せ。

(2) $a_3$ の値を求めよ。また $n \geqq 3$ のとき $a_{n+1} - 1 \geqq \dfrac{20}{41}(a_n - 1)^2$ が成り立つことを示せ。

(3) $p_n = 2^{n-3}$ とし，$b_n = \dfrac{41}{20}\left(\dfrac{1}{82}\right)^{p_n}$ とおく。$n \geqq 3$ のとき，$a_n - 1 \geqq b_n$ を示せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $a_3 = \dfrac{41}{40}$。不等式は証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
