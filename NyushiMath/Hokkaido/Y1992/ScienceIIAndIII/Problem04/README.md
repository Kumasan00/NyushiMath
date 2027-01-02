# 北海道大学 1992年度入試 理II・III系 第4問

無限級数

$$
  \sum_{n=1}^{\infty} \frac{2^{n-1}(e^{(n+1)x} - e^{(n-1)x})}{(1 + e^{2x})^n}
$$

は任意の実数 $x$ で収束することを示し，その和を $f(x)$ とするとき，$\displaystyle\int_1^2 f(x) \, dx$ を求めよ。ただし，$e$ は自然対数の底とする。

## 答え

収束することは証明問題（[Solution.lean](Solution.lean) の `main`）。$\displaystyle\int_1^2 f(x) \, dx = 2\log(e + 1) - 1$
