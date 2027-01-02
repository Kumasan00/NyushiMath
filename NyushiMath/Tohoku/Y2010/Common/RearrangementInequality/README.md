# 差の平方の和に関する並べ替えの不等式（東北大学 2010年度入試 後期 理系・文系 第1問）

$n$ を $2$ 以上の自然数とする。$x_1$，$\ldots$，$x_n$，$y_1$，$\ldots$，$y_n$ は $x_1 > x_2 > \cdots > x_n$，$y_1 > y_2 > \cdots > y_n$ を満たす実数とする。$z_1$，$\ldots$，$z_n$ は $y_1$，$\ldots$，$y_n$ を任意に並べ替えたものとするとき，

$$
  \sum_{i=1}^{n} (x_i - y_i)^2 \leqq \sum_{i=1}^{n} (x_i - z_i)^2
$$

が成り立つことを示せ。また，等号が成り立つのはどのようなときか答えよ。

- [後期 理系 第1問](../../LateScience/Problem01/README.md)
- [後期 文系 第1問](../../LateHumanities/Problem01/README.md)

## 答え

等号が成り立つのは，すべての $i = 1, 2, \ldots, n$ について $z_i = y_i$ のとき（不等式が成り立つことの証明は [Solution.lean](Solution.lean) の `main`）
