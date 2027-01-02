# 名古屋大学 1996年度入試 理系 第4問 (b)

第 $4$ 問は選択問題である。つぎの $\boxed{4}$(b) または別紙の $\boxed{4}$(a) のいずれか一方を選んで解答せよ。

$$
  f_0(x) = 1, \quad f_1(x) = 1 - x, \quad \ldots, \quad f_n(x) = 1 - x + \frac{x^2}{2!} - \frac{x^3}{3!} + \cdots + \frac{(-1)^n x^n}{n!}, \quad \ldots
$$

とおく。このとき，次を示せ。

(1) $n \geqq 1$ のとき，$f_n'(x) = -f_{n-1}(x)$ である。

(2) $x \geqq 0$ とするとき，$n$ が偶数なら $f_n(x) \geqq e^{-x}$，奇数なら $f_n(x) \leqq e^{-x}$ が成立する。

(3) $n$ が奇数のとき，$f_n(x) = 0$ は $x \geqq 0$ の範囲でただ $1$ つの解をもつ。

もう一方の選択問題は [第4問 (a)](../Problem04A/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
