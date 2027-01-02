# 東北大学 2002年度入試 理系 第6問

$f_1(x)$ は実数全体で定義された何回でも微分可能な関数とする。$f_2(x)$，$f_3(x)$，$\ldots$ を次のように順次定義する。$n = 2, 3, \ldots$ に対し

$$
  F_{n-1}(x) = \int_0^x f_{n-1}(t) \, dt
$$

とおいて

$$
  f_n(x) = \int_0^x f_{n-1}(t)F_{n-1}(t) \, dt
$$

とする。このとき，以下の問いに答えよ。

(1) $n \geqq 2$ のとき，すべての $x$ に対して $f_n(x) \geqq 0$ であることを示せ。

(2) $n \geqq 3$ のとき，すべての $x \geqq 0$ に対して $f_n'(x) \geqq 0$ であることを示せ。

(3) $f_4'(1) = 0$ のとき，すべての $0 \leqq x \leqq 1$ に対して $f_1(x) = 0$ であることを示せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
