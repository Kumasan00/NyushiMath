# 横浜国立大学 2026年度入試 後期 理系 第5問

$\alpha$ を正の実数とする。次の問いに答えよ。

(1) 任意の実数 $x\geqq 0$ に対して，次の不等式をそれぞれ示せ。

(i) $\dfrac{1}{\alpha}-\dfrac{x}{\alpha^2}\leqq\dfrac{1}{\alpha+x}\leqq\dfrac{1}{\alpha}$

(ii) $\dfrac{x}{\alpha}-\dfrac{x^2}{2\alpha^2}\leqq\log(\alpha+x)-\log\alpha\leqq\dfrac{x}{\alpha}$

(2) 極限値

$$
  \lim_{n\to\infty}\int_0^1\log(\alpha+x^n) \, dx
$$

を，$\alpha$ を用いて表せ。

$n=1,2,3,\ldots$ に対して，定積分 $I_n$ を次のように定める。

$$
  I_n=\int_0^1\frac{1}{\alpha+x^n} \, dx
$$

(3) 極限値 $\displaystyle\lim_{n\to\infty}I_n$ を，$\alpha$ を用いて表せ。

(4) (3) で求めた極限値を $\beta$ とする。このとき，次の極限値を，$\alpha$ を用いて表せ。

$$
  \lim_{n\to\infty}n(\beta-I_n)
$$

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1_1`，`part1_2`）

(2) $\log\alpha$。

(3) $\dfrac{1}{\alpha}$。

(4) $\dfrac{1}{\alpha}\log\dfrac{\alpha+1}{\alpha}$。
