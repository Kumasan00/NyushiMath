# 一橋大学 1991年度入試 文系 第4問

関数 $f_1(x)$，$f_2(x)$，$f_3(x)$，$\ldots$ を次のように定める。

$$
  f_1(x) = x + 2, \quad f_{n+1}(x) = 3\int_0^x f_n(t)\, dt - (x - 1)f_n(x) \quad (n = 1, 2, 3, \ldots)
$$

(1) $f_n(x) = a_n x^2 + b_n x + 2$ と表せることを示せ。

(2) $a_n$，$b_n$ を $n$ で表せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $a_n = \dfrac{(n - 1)(2n - 3)}{2}$，$b_n = 4n - 3$
