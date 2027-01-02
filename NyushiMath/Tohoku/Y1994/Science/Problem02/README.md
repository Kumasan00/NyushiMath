# 東北大学 1994年度入試 理系 第2問

$n$ を $1$ 以上の整数とする。区間 $0 \leqq x \leqq 1$ で連続な関数 $f(x)$ が，整数 $k = 0, 1, \ldots, n - 1$ に対して，次を満たしているものとする。

$$
  \int_{0}^{1} x^k f(x) \, dx = 0
$$

(i) $t$ が実数全体を動くときの

$$
  g(t) = \int_{0}^{1} |x - t|^n \, dx
$$

の最小値と，それを与える $t$ の値を求めよ。

(ii) すべての実数 $t$ に対して，次の等式が成り立つことを示せ。

$$
  \int_{0}^{1} (x - t)^n f(x) \, dx = \int_{0}^{1} x^n f(x) \, dx
$$

(iii) 関数 $|f(x)|$ の $0 \leqq x \leqq 1$ における最大値を $M$ とするとき，

$$
  \left|\int_{0}^{1} x^n f(x) \, dx\right| \leqq \frac{M}{2^n(n + 1)}
$$

を示せ。

## 答え

(i) $t = \dfrac{1}{2}$ のとき最小値 $\dfrac{1}{2^n(n + 1)}$

(ii) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(iii) 証明問題（[Solution.lean](Solution.lean) の `part3`）
