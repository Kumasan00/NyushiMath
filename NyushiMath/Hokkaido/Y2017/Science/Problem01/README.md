# 北海道大学 2017年度入試 理系 第1問

自然数の $2$ 乗となる数を平方数という。

(1) 自然数 $a$，$n$，$k$ に対して，$n(n + 1) + a = (n + k)^2$ が成り立つとき，

$$
  a \geqq k^2 + 2k - 1
$$

が成り立つことを示せ。

(2) $n(n + 1) + 14$ が平方数となるような自然数 $n$ をすべて求めよ。

(1) が文系 第1問 (1) と共通。(2) は $14$ のところが文系では $7$ である。[文系 第1問](../../Humanities/Problem01/README.md)・[共通の Lean ファイル](../../Common/SquareLowerBound/Solution.lean)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $n = 1$，$13$
