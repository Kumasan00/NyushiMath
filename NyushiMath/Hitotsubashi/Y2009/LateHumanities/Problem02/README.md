# 一橋大学 2009年度入試 後期 文系 第2問

$a$，$b$ を $0 < a < b$ となる実数とし，$f(x) = \dfrac{1}{3}x^3 - \dfrac{1}{2}(a + b)x^2 + abx$ とおく。

(1) $f(a) < f\left(\dfrac{3}{2}(a + b)\right)$ を示せ。

(2) 区間 $a \leqq x \leqq \dfrac{3}{2}(a + b)$ における $|f(x)|$ の最小値・最大値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 最小値は

$$
  \begin{cases}
    0 & \left(0 < a \leqq \dfrac{b}{3}\right) \\[2ex]
    \dfrac{1}{6}b^2(3a - b) & \left(\dfrac{b}{3} < a < b\right)
  \end{cases}
$$

最大値は

$$
  \begin{cases}
    \dfrac{1}{6}b^2(b - 3a) & \left(0 < a \leqq \dfrac{\sqrt{5} - 2}{3}b\right) \\[2ex]
    \dfrac{3}{2}ab(a + b) & \left(\dfrac{\sqrt{5} - 2}{3}b < a < b\right)
  \end{cases}
$$
