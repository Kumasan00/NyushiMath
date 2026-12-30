# 京都大学 1997年度入試 後期 理系 第2問

自然数 $n$ と $n$ 項数列 $a_k$ $(1 \leqq k \leqq n)$ が与えられていて，次の条件 (イ)，(ロ) を満たしている。

(イ) $a_k$ $(1 \leqq k \leqq n)$ はすべて正整数で，すべて $1$ と $2n$ の間にある，$1 \leqq a_k \leqq 2n$。

(ロ) $\displaystyle s_j = \sum_{k=1}^{j} a_k$ とおくとき，$s_j$ $(1 \leqq j \leqq n)$ はすべて平方数である。（整数の $2$ 乗である数を平方数という。）

このとき

(1) $s_n = n^2$ であることを示せ。

(2) $a_k$ $(1 \leqq k \leqq n)$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $a_k = 2k - 1$ $(1 \leqq k \leqq n)$
