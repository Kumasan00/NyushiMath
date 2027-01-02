# 東北大学 1997年度入試 文系 第4問 [B]

次の [4A]，[4B] は選択問題である。どちらか一問を選択し，解答せよ。

(1) $2$ 次方程式 $x^2 + ax + b = 0$ が相異なる $2$ つの解 $\alpha$，$\beta$ をもつとき，定数 $p$，$q$ に対し，

$$
  x_0 = p + q, \quad x_n = p\alpha^n + q\beta^n \quad (n = 1, 2, 3, \ldots)
$$

とおく。このとき次の等式が成り立つことを示せ。

$$
  x_{n+2} + ax_{n+1} + bx_n = 0 \quad (n = 0, 1, 2, \ldots)
$$

(2) $x_0 = 2$，$x_1 = 3$，$x_{n+2} = x_{n+1} + x_n$（$n = 0, 1, 2, \ldots$）で与えられる数列の一般項は

$$
  x_n = \frac{2 + \sqrt{5}}{\sqrt{5}} \left(\frac{1 + \sqrt{5}}{2}\right)^n + \frac{-2 + \sqrt{5}}{\sqrt{5}} \left(\frac{1 - \sqrt{5}}{2}\right)^n
$$

で与えられることを示せ。

もう一方の選択問題は [第4問 [A]](../Problem04A/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
