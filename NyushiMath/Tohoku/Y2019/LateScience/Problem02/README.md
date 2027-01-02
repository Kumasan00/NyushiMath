# 東北大学 2019年度入試 後期 理系 第2問

$n$ を正の整数とする。

(1) 次の等式が成り立つことを示せ。

$$
  \left\{1 + 2\sum_{k=1}^{n} \cos(kx)\right\}\sin\frac{x}{2} = \sin\left(\left(n + \frac{1}{2}\right)x\right)
$$

(2) 次の方程式の解 $x$ をすべて求めよ。

$$
  \sum_{k=1}^{n} \cos(kx) = 0
$$

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $x = \dfrac{2m\pi}{n}$（$m$ は $n$ の倍数でない整数），$x = \dfrac{(2m + 1)\pi}{n + 1}$（$m$ は整数）
