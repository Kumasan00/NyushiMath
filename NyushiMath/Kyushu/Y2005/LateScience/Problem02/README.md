# 九州大学 2005年度入試 後期 理系 第2問

$f(x) = x + \dfrac{1}{2}x^2 - \dfrac{1}{24}x^3 - (1 + x)\log(1 + x)$ $(0 \leqq x \leqq 5)$ とする。

(1) $0 \leqq x \leqq 5$ の範囲で，$f'(x) \geqq 0$ となることを示せ。ただし，$\log 2 = 0.69$，$\log 3 = 1.10$，$\log 5 = 1.61$，$\log 7 = 1.95$ という近似値を用いてよい。

(2) $0 \leqq x \leqq 5$ の範囲で二つの曲線

$$
  y = x + \frac{1}{2}x^2 - \frac{1}{24}x^3, \quad y = (1 + x)\log(1 + x)
$$

によって囲まれた部分の面積を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{3415}{96} - 18\log 6$
