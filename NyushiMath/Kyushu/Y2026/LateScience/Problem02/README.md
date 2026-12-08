# 九州大学 2026年度入試 後期 理系 第2問

以下の問いに答えよ。

(1) $x \geqq 0$ における任意の $x$ に対して，次の不等式が成立することを示せ。

$$
  \sin x \geqq x - \frac{x^3}{6}
$$

(2) 自然数 $n$ に対して，実数 $a_n$ を $0 < x < \dfrac{\pi}{2}$ における $x$ についての方程式

$$
  \sin x = \frac{1}{n}
$$

の解とする。$\displaystyle\lim_{n \to \infty} n a_n$ を求めよ。必要ならば，$\displaystyle\lim_{n \to \infty} a_n = 0$ を証明なしで用いてよい。

(3) $x \geqq 0$ における任意の $x$ に対して，次の不等式が成立することを示せ。

$$
  \sin x \leqq x - \frac{x^3}{6} + \frac{x^5}{120}
$$

(4) 自然数 $n$ に対して，実数 $b_n$ を $x > 0$ における $x$ についての方程式

$$
  x - \sin x = \frac{1}{n}
$$

の解とする。$\displaystyle\lim_{n \to \infty} n b_n^3$ を求めよ。必要ならば，$\displaystyle\lim_{n \to \infty} b_n = 0$ を証明なしで用いてよい。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $1$（$a_n$ は $n \geqq 2$ で定義される）。

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $6$
