# 大阪大学 2013年度入試 理学部数学科 専門数学 第2問

円周率を $\pi$ とする。正の整数 $n$ に対し

$$
  a_n = \int_0^{2-\sqrt{3}} \frac{1 - x^{4n}}{1 + x^2}\, dx
$$

$$
  b_n = \int_0^{2-\sqrt{3}} \frac{1 + x^{4n+2}}{1 + x^2}\, dx
$$

とおく。

(1) $\displaystyle\lim_{n \to \infty} a_n = \lim_{n \to \infty} b_n = \dfrac{\pi}{12}$ を証明せよ。

(2) $3.141 < \pi < 3.142$ を証明せよ。ただし

$$
  1.7320508 < \sqrt{3} < 1.7320509
$$

である。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
