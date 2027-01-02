# 大阪大学 1991年度入試 後期 理学部 第1問

条件 $a \geqq b$ をみたす正の整数 $a$，$b$ から数列 $\{r_n\}$ を，$r_1 = a$，$r_2 = b$，$n \geqq 3$ に対して

$$
  r_n = \begin{cases}
    r_{n-2} \text{ を } r_{n-1} \text{ で割った余り} & (r_{n-1} > 0 \text{ のとき}) \\
    0 & (r_{n-1} = 0 \text{ のとき})
  \end{cases}
$$

によって定める。また，数列 $\{f_n\}$ を $f_1 = 0$，$f_2 = 1$，$f_n = f_{n-1} + f_{n-2}$（$n \geqq 3$ のとき）によって定める。このとき，以下のことがらを示せ。

(1) $r_N > 0$，$r_{N+1} = 0$ となる整数 $N$ が存在する。

以下，$N$ はこの整数をあらわす。

(2) $r_{N+2-k} \geqq f_k$（$k = 1, 2, \ldots, N + 1$）

(3) $f_{n+1} \geqq \left(\dfrac{3}{2}\right)^{n-2}$（$n = 1, 2, \ldots$）

(4) $N \leqq 2 + \log_{\frac{3}{2}} a$

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) 証明問題（[Solution.lean](Solution.lean) の `part4`）
