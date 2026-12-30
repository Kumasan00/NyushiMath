# 京都大学 1990年度入試 後期 理学部 第1問

$f(x)$ はすべての実数 $x$ で定義された関数で $f''(x) > 0$ をみたすとする。実数 $a$ を $1$ つ固定して，新しい関数 $g(x)$ を

$$
  g(x) =
  \begin{cases}
    \dfrac{f(x) - f(a)}{x - a} & (x \neq a) \\[2ex]
    f'(a) & (x = a)
  \end{cases}
$$

と定義する。このとき $g(x)$ は増加関数であることを示せ。

## 答え

証明問題（[Solution.lean](Solution.lean) の `main`）
