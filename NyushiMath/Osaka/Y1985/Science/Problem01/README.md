# 大阪大学 1985年度入試 理系 第1問

$n$ は $0$ 以上の整数とする。

(1) $a_1 + 2a_2 = n$ を満たす $0$ 以上の整数 $a_1$，$a_2$ の組の個数 $X(n)$ を求めよ。

(2) $a_1 + 2a_2 + 3a_3 = n$ を満たす $0$ 以上の整数 $a_1$，$a_2$，$a_3$ の組の個数を $Y(n)$ で表すとき，次の等式

$$
  Y(3n) + Y(3n + 1) + Y(3n + 2) = \sum_{\ell=0}^{3n+2} X(\ell)
$$

が成り立つことを示し，この式の右辺の値を計算せよ。

## 答え

(1)

$$
  X(n) =
  \begin{cases}
    \dfrac{n + 2}{2} & (n \text{ が偶数}) \\[1ex]
    \dfrac{n + 1}{2} & (n \text{ が奇数})
  \end{cases}
$$

(2) 等式は証明問題（[Solution.lean](Solution.lean) の `part2`）。右辺の値は

$$
  \sum_{\ell=0}^{3n+2} X(\ell) =
  \begin{cases}
    \dfrac{(3n + 4)^2}{4} & (n \text{ が偶数}) \\[1ex]
    \dfrac{3(n + 1)(3n + 5)}{4} & (n \text{ が奇数})
  \end{cases}
$$
