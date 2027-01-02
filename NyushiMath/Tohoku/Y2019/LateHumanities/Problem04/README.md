# 東北大学 2019年度入試 後期 文系 第4問

$k$，$n$ を正の整数とする。整数 $a_1, a_2, \ldots, a_k$ と整数 $b_1, b_2, \ldots, b_k$ を並べた次のような表を考える。

![上段に a_1 から a_k，下段に b_1 から b_k を並べた表](table.svg)

以下の条件 (i)，(ii)，(iii) を同時に満たすようなすべての表の個数を $A_{n,k}$ とする。

(i) $1 \leqq a_1 \leqq a_2 \leqq \cdots \leqq a_k \leqq n$

(ii) $1 \leqq b_1 \leqq b_2 \leqq \cdots \leqq b_k \leqq n$

(iii) $a_i < b_i$ と $a_j > b_j$ を満たすような $i$，$j$ が存在する。

以下の問いに答えよ。

(1) $A_{n,2}$ を求めよ。

(2) $A_{n,k}$ が偶数であることを示せ。

(3) $A_{3,3}$ を求めよ。

## 答え

(1) $A_{n,2} = \dfrac{1}{12}(n + 1)n(n - 1)(n - 2)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $10$
