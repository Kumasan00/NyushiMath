# 一橋大学 2002年度入試 後期 文系 第3問

(1) $2$ 以上の整数 $n$ に対し

$$
  \frac{1}{1 \cdot 2 \cdot 3} + \frac{1}{2 \cdot 3 \cdot 4} + \frac{1}{3 \cdot 4 \cdot 5} + \cdots + \frac{1}{(n - 1) \cdot n \cdot (n + 1)}
$$

を求めよ。

(2) 任意の正の整数 $n$ に対し

$$
  \frac{1}{1^3} + \frac{1}{2^3} + \frac{1}{3^3} + \cdots + \frac{1}{n^3} < \frac{5}{4}
$$

が成り立つことを示せ。

## 答え

(1) $\dfrac{1}{4} - \dfrac{1}{2n(n + 1)}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
