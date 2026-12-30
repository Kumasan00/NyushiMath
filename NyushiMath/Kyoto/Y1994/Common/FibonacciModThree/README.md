# フィボナッチ型数列を3で割った余り（京都大学 1994年度入試 理系・文系 第2問）

$n$ は $0$ または正の整数とする。$a_n$ を，$a_0 = 1$，$a_1 = 2$，$a_{n+2} = a_{n+1} + a_n$ によって定める。$a_n$ を $3$ で割った余りを $b_n$ とし，$c_n = b_0 + \cdots + b_n$ とおく。

(1) $b_0$，$\ldots$，$b_9$ を求めよ。

(2) $c_{n+8} = c_n + c_7$ であることを示せ。

(3) $n + 1 \leqq c_n \leqq \dfrac{3}{2}(n + 1)$ が成り立つことを示せ。

- [理系 第2問](../../Science/Problem02/README.md)
- [文系 第2問](../../Humanities/Problem02/README.md)

## 答え

(1) $b_0 = 1$，$b_1 = 2$，$b_2 = 0$，$b_3 = 2$，$b_4 = 2$，$b_5 = 1$，$b_6 = 0$，$b_7 = 1$，$b_8 = 1$，$b_9 = 2$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
