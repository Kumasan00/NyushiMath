# 大阪大学 2015年度入試 理学部数学科 専門数学 第2問

数列 $\{a_n\}$ を $a_n = \dfrac{n!}{\sqrt{n}\,n^n e^{-n}}$ で定める。このとき $\displaystyle\lim_{n \to \infty} a_n = \sqrt{2\pi}$ であることを，以下の手順で示せ。

(1) 数列 $\{b_n\}$ を $b_n = \dfrac{2^{2n}(n!)^2}{\sqrt{n}\,(2n)!}$ で定める。$0 < x < \dfrac{\pi}{2}$ のとき

$$
  \sin^{2n+1} x < \sin^{2n} x < \sin^{2n-1} x \quad (n = 1, 2, 3, \ldots)
$$

であることを用いて，$\displaystyle\lim_{n \to \infty} b_n = \sqrt{\pi}$ であることを示せ。

(2) すべての自然数 $n$ に対して

$$
  0 < \log\frac{a_n}{a_{n+1}} < \frac{100}{n(n + 1)}
$$

が成り立つことを示せ。

(3) $\displaystyle\lim_{n \to \infty} \dfrac{a_n}{a_{2n}} = 1$ であることを示せ。

(4) $\displaystyle\lim_{n \to \infty} a_n = \sqrt{2\pi}$ であることを示せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) 証明問題（[Solution.lean](Solution.lean) の `part4`）
