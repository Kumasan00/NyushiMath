# 九州大学 2000年度入試 理系 第3問

$n$ を自然数として，

$$
  f(x) = \sum_{k=1}^{n} \frac{x^k}{k}
$$

とおく。

(1) $x < 1$ において，

$$
  f(x) = -\log(1 - x) - \int_0^x \frac{t^n}{1 - t} \, dt
$$

が成り立つことを示せ。ここで，$\log$ は自然対数を表す。

(2) $|x| \leqq \dfrac{1}{3}$ とするとき，次の不等式が成り立つことを示せ。

(i) $x \geqq 0$ において，$\displaystyle\int_0^x \frac{t^n}{1 - t} \, dt \leqq \frac{3x^{n+1}}{2(n + 1)}$

(ii) $x < 0$ において，$\displaystyle\left|\int_0^x \frac{t^n}{1 - t} \, dt\right| \leqq \frac{|x|^{n+1}}{n + 1}$

(iii) $\left|f(x) - f(-x) - \log\dfrac{1 + x}{1 - x}\right| \leqq \dfrac{5|x|^{n+1}}{2(n + 1)}$

(3) この不等式を用いて，$\log 2$ の近似値を誤差が $\dfrac{1}{100}$ 以下となるような分数で求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) (i) 証明問題（[Solution.lean](Solution.lean) の `part2_1`）

(ii) 証明問題（[Solution.lean](Solution.lean) の `part2_2`）

(iii) 証明問題（[Solution.lean](Solution.lean) の `part2_3`）

(3) $\dfrac{56}{81}$（(2) (iii) で $x = \dfrac{1}{3}$，$n = 3$ とした値。誤差が $\dfrac{1}{100}$ 以下の分数であればよい。）
