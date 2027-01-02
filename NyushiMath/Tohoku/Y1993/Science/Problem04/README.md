# 東北大学 1993年度入試 理系 第4問

$r$，$n$ を自然数，$k$ を $0 \leqq k \leqq n$ を満たす整数とする。集合 $T = \{i \mid i \text{ は整数}, 1 \leqq i \leqq r + n\}$ から $r + k$ 個の数を取り出すとき，その中に集合 $S = \{i \mid i \text{ は整数}, 1 \leqq i \leqq r\}$ の元がすべて含まれる確率を $a_n$ とおく。

(1) $a_n$ を $r$，$n$，$k$ の式として表せ。

(2) $r \geqq 2$ のとき，$\displaystyle\sum_{n=1}^{\infty} a_n$ を求めよ。

## 答え

(1) $a_n = \dfrac{n!\,(r + k)!}{k!\,(r + n)!}$

(2) $\dfrac{(r + k)!}{(r - 1)\,r!\,k!}$（$n < k$ の項も (1) の式で定めたときの和。すべての項が条件 $k \leqq n$ を満たすのは $k = 0, 1$ のときで，和はそれぞれ $\dfrac{1}{r - 1}$，$\dfrac{r + 1}{r - 1}$。$k \geqq 2$ のとき $n \geqq k$ の項だけの和は $\dfrac{r + k}{r - 1}$）
