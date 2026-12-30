# 京都大学 1994年度入試 後期 理系 第6問

$n$ を自然数とし，$\displaystyle I_n = \int_1^e (\log x)^n \, dx$ とおく。

(1) $I_{n+1}$ を $I_n$ を用いて表せ。

(2) すべての $n$ に対して，

$$
  \frac{e - 1}{n + 1} \leqq I_n \leqq \frac{(n + 1)e + 1}{(n + 1)(n + 2)}
$$

が成り立つことを示せ。

## 答え

(1) $I_{n+1} = e - (n + 1)I_n$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
