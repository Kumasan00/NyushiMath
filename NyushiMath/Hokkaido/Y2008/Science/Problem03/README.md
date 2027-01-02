# 北海道大学 2008年度入試 理系 第3問

関数 $f(x)$ を

$$
  f(x) = \frac{3x^2}{2x^2 + 1}
$$

とする。

(1) $0 < x < 1$ ならば，$0 < f(x) < 1$ となることを示せ。

(2) $f(x) - x = 0$ となる $x$ をすべて求めよ。

(3) $0 < \alpha < 1$ とし，数列 $\{a_n\}$ を

$$
  a_1 = \alpha, \quad a_{n+1} = f(a_n) \quad (n = 1, 2, \ldots)
$$

とする。$\alpha$ の値に応じて，$\displaystyle\lim_{n \to \infty} a_n$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $x = 0$，$\dfrac{1}{2}$，$1$

(3) $0 < \alpha < \dfrac{1}{2}$ のとき $0$，$\alpha = \dfrac{1}{2}$ のとき $\dfrac{1}{2}$，$\dfrac{1}{2} < \alpha < 1$ のとき $1$。
