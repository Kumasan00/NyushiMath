# 九州大学 2003年度入試 理系 第5問 [F]

次の問 $\boxed{\text{D}}$，$\boxed{\text{E}}$，$\boxed{\text{F}}$ から $1$ 問を選択して解答しなさい。

$n$ を $2$ 以上の自然数とする。数列 $\{S_k\}$ が $S_k = 1 + \dfrac{1}{2} + \dfrac{1}{3} + \cdots + \dfrac{1}{k}$ で与えられている。

(1) 不等式

$$
  \log(n + 1) < S_n < 1 + \log n
$$

が成り立つことを示せ。

(2) 一般に数列 $\{c_k\}$ に対して，$\varDelta c_k = c_{k+1} - c_k$ $(k = 1, 2, \ldots)$ とおく。数列 $\{a_k\}$ と $\{b_k\}$ に対して，

$$
  \sum_{k=1}^{n-1} a_k \varDelta b_k = a_n b_n - a_1 b_1 - \sum_{k=1}^{n-1} b_{k+1} \varDelta a_k
$$

が成り立つことを示せ。また，$\displaystyle\sum_{k=1}^{n-1} kS_k = \left(S_n - \frac{1}{2}\right)p(n)$ となる $n$ の整式 $p(n)$ を求めよ。

(3) 不等式

$$
  \left|\frac{2}{n(n - 1)}\sum_{k=1}^{n-1} kS_k - \log n\right| < \frac{1}{2}
$$

が成り立つことを示せ。

ほかの選択問題は [第5問 [D]](../Problem05D/README.md)，[第5問 [E]](../Problem05E/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 前半は証明問題（[Solution.lean](Solution.lean) の `part2`）。$p(n) = \dfrac{n(n - 1)}{2}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
