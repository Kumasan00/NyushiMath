# 北海道大学 1992年度入試 理I系 第5問

(1) 正の実数 $p$，$q$ に対して，$\displaystyle\int_0^1 x^p(1 - x)^q \, dx \leqq \dfrac{1}{q + 1}$ を示せ。

(2) 第 $n$ 項 $a_n$ が次式で与えられるとき，無限級数の和 $\displaystyle\sum_{n=1}^{\infty} a_n$ を求めよ。ただし，$s$ は $1$ より大きい実数とする。

$$
  a_n = \frac{1}{n^{s+1}}\int_0^n x^s\left(1 - \frac{x}{n}\right)^n \, dx
$$

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{1}{s(s + 1)}$
