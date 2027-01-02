# 名古屋大学 1993年度入試 理系 第4問 (b)

次の (a)，(b) のうちいずれか一方を選んで解答せよ。

$M = \{1, 2, \ldots, n\}$ を $1$ から $n$ までの自然数の集合，$f$ を $M$ から $M$ への写像とし，

$$
  f_1 = f, \quad f_2 = f \circ f_1 = f \circ f, \quad f_3 = f \circ f_2 = f \circ f \circ f, \quad \ldots,
$$

$$
  f_k = f \circ f_{k-1} = f \circ f \circ \cdots \circ f \ (k \text{ 個の合成}), \quad \ldots
$$

とする。次の (1)，(2) を証明せよ。

(1) $1, 2, \ldots, n, n + 1$ の中から異なる $2$ つの $p$，$q$ を選び，$f_p(1) = f_q(1)$ とすることができる。

(2) $f_1(1), f_2(1), \ldots, f_n(1)$ がすべて互いに異なるならば，$f_n(1) = 1$ である。

もう一方の選択問題は [第4問 (a)](../Problem04A/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
