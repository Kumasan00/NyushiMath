# 東京大学 2023年度入試 理科 第1問

(1) 正の整数 $k$ に対し，

$$
  A_k = \int_{\sqrt{k\pi}}^{\sqrt{(k+1)\pi}} |\sin(x^2)|\, dx
$$

とおく。次の不等式が成り立つことを示せ。

$$
  \frac{1}{\sqrt{(k + 1)\pi}} \leqq A_k \leqq \frac{1}{\sqrt{k\pi}}
$$

(2) 正の整数 $n$ に対し，

$$
  B_n = \frac{1}{\sqrt{n}}\int_{\sqrt{n\pi}}^{\sqrt{2n\pi}} |\sin(x^2)|\, dx
$$

とおく。極限 $\displaystyle\lim_{n \to \infty} B_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{2(\sqrt{2} - 1)}{\sqrt{\pi}}$
