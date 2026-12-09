# 東京慈恵会医科大学 2025年度入試 医学部 第2問

次の問いに答えよ。ただし，対数は自然対数とする。

(1) $3$ 以上の自然数 $n$ について，次の不等式が成り立つことを示せ。

$$
  \frac{1}{2\log(n+1)}\leqq\int_0^1\frac{x}{\log(x+n)} \, dx\leqq\frac{1}{2\log n}
$$

(2) 不定積分 $\displaystyle\int\dfrac{1}{x(\log x)^2} \, dx$ を求めよ。

(3) $m\geqq n$ をみたす $3$ 以上の自然数 $m$，$n$ について，次の不等式が成り立つことを示せ。

$$
  \frac{1}{\log n}-\frac{1}{\log(m+1)}
  \leqq\sum_{k=n}^m\frac{2}{k\log k}\int_0^1\frac{x}{\log(x+k)} \, dx
  \leqq\frac{1}{\log(n-1)}-\frac{1}{\log m}
$$

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $-\dfrac{1}{\log x}+C$（$C$ は積分定数）。

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
