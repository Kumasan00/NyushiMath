# 東北大学 2003年度入試 後期 理系 第1問

(1) 正の整数 $n$ に対して，$f(x) = (e^x - e^{-x})^n$ とする。$f'(0)$ を求めよ。

(2) 次を示せ。ただし，${}_n\mathrm{C}_k = \dfrac{n!}{k!(n - k)!}$ とする。

$$
  \sum_{k=0}^{n} {}_n\mathrm{C}_k(-1)^k(n - 2k) =
  \begin{cases}
    2 & (n = 1 \text{ のとき}) \\
    0 & (n \geqq 2 \text{ のとき})
  \end{cases}
$$

## 答え

(1) $n = 1$ のとき $f'(0) = 2$，$n \geqq 2$ のとき $f'(0) = 0$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
