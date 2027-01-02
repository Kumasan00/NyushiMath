# 東北大学 2022年度入試 理系 第3問

正の整数 $n$ に対して，

$$
  S_n = \sum_{k=1}^{n} \left(\sqrt{1 + \frac{k}{n^2}} - 1\right)
$$

とする。

(1) 正の実数 $x$ に対して，次の不等式が成り立つことを示せ。

$$
  \frac{x}{2 + x} \leqq \sqrt{1 + x} - 1 \leqq \frac{x}{2}
$$

(2) 極限値 $\displaystyle\lim_{n \to \infty} S_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{1}{4}$
