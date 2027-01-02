# 北海道大学 2010年度入試 理系 第4問

$0 \leqq x \leqq 1$ に対して

$$
  f(x) = \int_0^1 e^{-|t - x|} t(1 - t) \, dt
$$

と定める。ただし，$e = 2.718\ldots$ は自然対数の底である。

(1) 不定積分 $I_1 = \displaystyle\int te^t \, dt$，$I_2 = \displaystyle\int t^2 e^t \, dt$ を求めよ。

(2) $f(x)$ を $x$ の指数関数と多項式を用いて表せ。

(3) $f(x)$ は $x = \dfrac{1}{2}$ で極大となることを示せ。

## 答え

(1) $I_1 = (t - 1)e^t + C$，$I_2 = (t^2 - 2t + 2)e^t + C$（$C$ は積分定数）

(2) $f(x) = 3e^{-x} + 3e^{x-1} - 2x^2 + 2x - 4$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
