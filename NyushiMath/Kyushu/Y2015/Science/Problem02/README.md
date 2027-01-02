# 九州大学 2015年度入試 理系 第2問

以下の問いに答えよ。

(1) 関数 $y = \dfrac{1}{x(\log x)^2}$ は $x > 1$ において単調に減少することを示せ。

(2) 不定積分 $\displaystyle\int \dfrac{1}{x(\log x)^2} \, dx$ を求めよ。

(3) $n$ を $3$ 以上の整数とするとき，不等式

$$
  \sum_{k=3}^{n} \frac{1}{k(\log k)^2} < \frac{1}{\log 2}
$$

が成り立つことを示せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $-\dfrac{1}{\log x} + C$（$C$ は積分定数）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
