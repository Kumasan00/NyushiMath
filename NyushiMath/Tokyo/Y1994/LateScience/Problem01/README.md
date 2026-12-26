# 東京大学 1994年度入試 後期 理科 第1問

正の整数 $m$ と $k = 1, 2, \ldots, m$ に対して $0 \leqq a_k \leqq k$ をみたす整数 $a_1$，$\ldots$，$a_m$ があたえられたときに

$$
  [a_m, a_{m-1}, \ldots, a_1]_m = a_m \cdot m! + a_{m-1} \cdot (m - 1)! + \cdots + a_1 \cdot 1!
$$

とおく。ただし $a_m \neq 0$ とする。

(1) $[m, m - 1, \ldots, 1]_m = [1, 0, \ldots, 0]_{m+1} - 1$ を証明せよ。

(2) すべての正の整数は $[a_m, a_{m-1}, \ldots, a_1]_m$ の形にただ一通りに表示できることを証明せよ。

(3) $n$ が $5$ 以上の整数のとき $\dfrac{n!}{5}$ を $[a_m, a_{m-1}, \ldots, a_1]_m$ の形に表示せよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $n$ を $5$ で割った商を $q$ とする。いずれも $m = n - 1$ で，書いていない $a_k$ はすべて $0$ である。

- $n = 5q$ のとき $\dfrac{n!}{5} = [q, 0, \ldots, 0]_{n-1}$
- $n = 5q + 1$ のとき $\dfrac{n!}{5} = [q, q, 0, \ldots, 0]_{n-1}$
- $n = 5q + 2$ のとき $\dfrac{n!}{5} = [q, 2q, 2q, 0, \ldots, 0]_{n-1}$
- $n = 5q + 3$ のとき $\dfrac{n!}{5} = [q, 3q + 1, q, q, 0, \ldots, 0]_{n-1}$
- $n = 5q + 4$ のとき $\dfrac{n!}{5} = [q, 4q + 2, 2q, 4q, 4q, 0, \ldots, 0]_{n-1}$
